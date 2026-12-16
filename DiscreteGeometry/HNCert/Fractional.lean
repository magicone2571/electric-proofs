import HNCert.Coloring

/-!
Kernel-verified fractional chromatic number (primal fractional coloring + dual WMIS branch-and-bound)
and edge-criticality checker in pure Lean 4 (zero `sorry`, zero `native_decide`, standard axioms only).
-/

namespace HNCert

-- =========================================================================
-- 1. Edge-criticality checker (every single edge deletion is (k-1)-colorable)
-- =========================================================================

def checkEdgeCriticality (n kMinus1 : Nat) (edges : List (Nat × Nat)) (witnesses : List (Array Nat)) : Bool :=
  (witnesses.length == edges.length) &&
  (List.range edges.length).all fun idx =>
    checkColoring n kMinus1 (edges.eraseIdx idx) (witnesses[idx]!)

theorem checkEdgeCriticality_sound {n kMinus1 : Nat} {edges : List (Nat × Nat)}
    {witnesses : List (Array Nat)}
    (h : checkEdgeCriticality n kMinus1 edges witnesses = true) :
    ∀ idx, idx < edges.length → Colorable n kMinus1 (edges.eraseIdx idx) := by
  simp only [checkEdgeCriticality, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  intro idx hidx
  exact checkColoring_sound (h.2 idx hidx)

-- =========================================================================
-- 2. Primal Fractional Coloring & Dual WMIS Branch-and-Bound
-- =========================================================================

def ValidIndepSet (n : Nat) (edges : List (Nat × Nat)) (S : List Nat) : Prop :=
  (∀ u ∈ S, u < n) ∧
  (∀ p ∈ edges, ¬ (p.1 ∈ S ∧ p.2 ∈ S))

def ValidFracColoring (n D : Nat) (edges : List (Nat × Nat)) (classes : List (List Nat × Nat)) : Prop :=
  (∀ cl ∈ classes, ValidIndepSet n edges cl.1) ∧
  (∀ v, v < n → (classes.foldl (fun acc cl => if cl.1.contains v then acc + cl.2 else acc) 0) ≥ D)

def fracTotalWeight (classes : List (List Nat × Nat)) : Nat :=
  classes.foldl (fun acc cl => acc + cl.2) 0

def checkIndepSet (n : Nat) (edges : List (Nat × Nat)) (S : List Nat) : Bool :=
  S.all (fun u => decide (u < n)) &&
  edges.all (fun p => !(S.contains p.1 && S.contains p.2))

theorem checkIndepSet_sound {n : Nat} {edges : List (Nat × Nat)} {S : List Nat}
    (h : checkIndepSet n edges S = true) : ValidIndepSet n edges S := by
  simp only [checkIndepSet, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff] at h
  refine ⟨h.1, fun p hp ⟨h1, h2⟩ => ?_⟩
  rcases h.2 p hp with hc | hc
  · exact absurd (List.elem_eq_true_of_mem h1) (Bool.eq_false_iff.mp hc)
  · exact absurd (List.elem_eq_true_of_mem h2) (Bool.eq_false_iff.mp hc)

def checkFracColoring (n D targetNum : Nat) (edges : List (Nat × Nat))
    (classes : List (List Nat × Nat)) : Bool :=
  classes.all (fun cl => checkIndepSet n edges cl.1) &&
  (List.range n).all (fun v =>
    decide ((classes.foldl (fun acc cl => if cl.1.contains v then acc + cl.2 else acc) 0) ≥ D)) &&
  (fracTotalWeight classes == targetNum)

theorem checkFracColoring_sound {n D targetNum : Nat} {edges : List (Nat × Nat)}
    {classes : List (List Nat × Nat)}
    (h : checkFracColoring n D targetNum edges classes = true) :
    ValidFracColoring n D edges classes ∧ fracTotalWeight classes = targetNum := by
  simp only [checkFracColoring, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨⟨fun cl hcl => checkIndepSet_sound (h.1.1 cl hcl), h.1.2⟩, h.2⟩

-- Pure functional dual WMIS branch-and-bound over vertex indices idx .. n-1

def adjOkWith (_n : Nat) (edges : List (Nat × Nat)) (u : Nat) (chosen : List Nat) : Bool :=
  edges.all fun p =>
    !((p.1 == u && chosen.contains p.2) || (p.2 == u && chosen.contains p.1))

theorem adjOkWith_sound {n : Nat} {edges : List (Nat × Nat)} {u : Nat} {chosen S : List Nat}
    (hsub : ∀ x ∈ chosen, x ∈ S) (hind : ValidIndepSet n edges S) (hu : u ∈ S) :
    adjOkWith n edges u chosen = true := by
  simp only [adjOkWith, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  intro p hp
  constructor
  · by_cases h1 : p.1 = u
    · right; apply Bool.eq_false_iff.mpr; intro hc
      exact hind.2 p hp ⟨h1 ▸ hu, hsub p.2 (List.mem_of_elem_eq_true hc)⟩
    · left; exact h1
  · by_cases h2 : p.2 = u
    · right; apply Bool.eq_false_iff.mpr; intro hc
      exact hind.2 p hp ⟨hsub p.1 (List.mem_of_elem_eq_true hc), h2 ▸ hu⟩
    · left; exact h2

def remCompatibleWeight (n : Nat) (edges : List (Nat × Nat)) (weights : Array Nat)
    (chosen : List Nat) (idx : Nat) : Nat :=
  (List.range (n - idx)).foldl (fun acc off =>
    let j := idx + off
    if adjOkWith n edges j chosen then acc + weights[j]! else acc
  ) 0

def listWeight (weights : Array Nat) (S : List Nat) : Nat :=
  S.foldl (fun acc v => acc + weights[v]!) 0

private theorem foldl_add_init {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    xs.foldl (fun acc x => acc + f x) a = a + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x)]
    omega

private theorem foldl_ge_step (xs : List α) (f : α → Nat) (g : α → Nat) (a b : Nat)
    (hle : a ≤ b) (hfg : ∀ x ∈ xs, f x ≤ g x) :
    xs.foldl (fun acc x => acc + f x) a ≤ xs.foldl (fun acc x => acc + g x) b := by
  induction xs generalizing a b with
  | nil => exact hle
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (a + f x) (b + g x) (Nat.add_le_add hle (hfg x (List.Mem.head _)))
      (fun y hy => hfg y (List.Mem.tail _ hy))

private theorem listWeight_cons (weights : Array Nat) (x : Nat) (xs : List Nat) :
    listWeight weights (x :: xs) = weights[x]! + listWeight weights xs := by
  simp only [listWeight, List.foldl_cons, Nat.zero_add]
  exact foldl_add_init xs (fun v => weights[v]!) (weights[x]!)

private theorem listWeight_split {n : Nat} {edges : List (Nat × Nat)} {weights : Array Nat}
    {S : List Nat} (hind : ValidIndepSet n edges S)
    (hdup : S.Nodup) (idx : Nat) :
    listWeight weights (S.filter (· < idx)) +
    listWeight weights (S.filter (· ≥ idx)) ≤
    listWeight weights S := by
  induction S with
  | nil => simp [listWeight]
  | cons x xs ih =>
    have hnd : xs.Nodup := (List.nodup_cons.mp hdup).2
    have hind' : ValidIndepSet n edges xs :=
      ⟨fun u hu => hind.1 u (List.Mem.tail _ hu),
       fun p hp ⟨h1, h2⟩ => hind.2 p hp ⟨List.Mem.tail _ h1, List.Mem.tail _ h2⟩⟩
    have ih' := ih hind' hnd
    rw [listWeight_cons]
    by_cases hx : x < idx
    · have h1 : (x :: xs).filter (· < idx) = x :: xs.filter (· < idx) := by simp [hx]
      have h2 : (x :: xs).filter (· ≥ idx) = xs.filter (· ≥ idx) := by
        simp [Nat.not_le.mpr hx]
      rw [h1, h2, listWeight_cons]
      omega
    · have hge : x ≥ idx := Nat.le_of_not_lt hx
      have h1 : (x :: xs).filter (· < idx) = xs.filter (· < idx) := by simp [hx]
      have h2 : (x :: xs).filter (· ≥ idx) = x :: xs.filter (· ≥ idx) := by simp [hge]
      rw [h1, h2, listWeight_cons]
      omega

theorem listWeight_le_remCompatible {n : Nat} {edges : List (Nat × Nat)} {weights : Array Nat}
    {chosen S : List Nat} (hind : ValidIndepSet n edges S)
    (hsub : ∀ x ∈ chosen, x ∈ S) (idx : Nat) :
    ∀ (T : List Nat), T.Nodup → (∀ v ∈ T, v ∈ S ∧ idx ≤ v ∧ v < n) →
      listWeight weights T ≤ remCompatibleWeight n edges weights chosen idx := by
  intro T hnd hT
  have hle_range : ∀ (off0 len : Nat) (U : List Nat),
      U.Nodup → (∀ v ∈ U, v ∈ S ∧ idx + off0 ≤ v ∧ v < idx + off0 + len) →
      listWeight weights U ≤
      List.foldl (fun acc j =>
        if adjOkWith n edges j chosen then acc + weights[j]! else acc) 0
        ((List.range len).map (idx + off0 + ·)) := by
    intro off0 len U hUnd hU
    induction len generalizing off0 U with
    | zero =>
      have : U = [] := by
        cases U with
        | nil => rfl
        | cons u _ =>
          have := hU u (List.Mem.head _)
          omega
      subst this
      simp [listWeight]
    | succ l ih =>
      rw [List.range_succ, List.map_append, List.foldl_append]
      simp only [List.map_singleton, List.foldl_cons, List.foldl_nil]
      have ih_less := ih off0 (U.filter (· != (idx + off0 + l))) (hUnd.sublist List.filter_sublist) (fun v hv => by
        simp only [List.mem_filter, bne_iff_ne] at hv
        have hb := hU v hv.1
        refine ⟨hb.1, hb.2.1, ?_⟩
        omega)
      by_cases hmem : (idx + off0 + l) ∈ U
      · have hjS := (hU (idx + off0 + l) hmem).1
        have hok : adjOkWith n edges (idx + off0 + l) chosen = true := adjOkWith_sound hsub hind hjS
        simp only [hok, ↓reduceIte]
        have hsplit : listWeight weights U ≤
            weights[idx + off0 + l]! + listWeight weights (U.filter (· != (idx + off0 + l))) := by
          clear ih_less hU hok hjS ih
          induction U with
          | nil => cases hmem
          | cons u us ihu =>
            rw [listWeight_cons]
            rcases List.mem_cons.mp hmem with heq | hm
            · have hne : u ∉ us := (List.nodup_cons.mp hUnd).1
              have hfilt : (u :: us).filter (· != (idx + off0 + l)) = us := by
                have hhd : (u != (idx + off0 + l)) = false := by subst heq; simp
                rw [List.filter_cons, hhd]
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact List.filter_eq_self.mpr fun z hz => by
                  subst heq; simp [ne_of_mem_of_not_mem hz hne]
              rw [hfilt, ← heq]
              exact Nat.le_refl _
            · have hne : u ≠ idx + off0 + l := by
                intro heq; subst heq; exact (List.nodup_cons.mp hUnd).1 hm
              have hfilt : (u :: us).filter (· != (idx + off0 + l)) = u :: us.filter (· != (idx + off0 + l)) := by
                simp [hne]
              rw [hfilt, listWeight_cons]
              have ih_u := ihu (List.nodup_cons.mp hUnd).2 hm
              omega
        omega
      · have hfilt : U.filter (· != (idx + off0 + l)) = U :=
          List.filter_eq_self.mpr fun z hz => by
            simp only [bne_iff_ne]
            intro heq; subst heq; exact hmem hz
        rw [hfilt] at ih_less
        split <;> omega
  have hmap : remCompatibleWeight n edges weights chosen idx =
      ((List.range (n - idx)).map (idx + 0 + ·)).foldl (fun acc j =>
        if adjOkWith n edges j chosen then acc + weights[j]! else acc) 0 := by
    simp only [remCompatibleWeight, Nat.add_zero]
    clear hT hnd
    suffices ∀ (xs : List Nat) (a : Nat),
        xs.foldl (fun acc off => if adjOkWith n edges (idx + off) chosen then acc + weights[idx + off]! else acc) a =
        (xs.map (idx + ·)).foldl (fun acc j => if adjOkWith n edges j chosen then acc + weights[j]! else acc) a from
      this (List.range (n - idx)) 0
    intro xs a
    induction xs generalizing a with
    | nil => simp
    | cons x xs ihx => simp only [List.foldl_cons, List.map_cons]; exact ihx _
  rw [hmap]
  exact hle_range 0 (n - idx) T hnd (fun v hv => by
    have hb := hT v hv
    refine ⟨hb.1, by omega, by omega⟩)

def bnbWmisAux (n : Nat) (edges : List (Nat × Nat)) (weights : Array Nat) (limit : Nat) :
    Nat → Nat → Nat → List Nat → Bool
  | 0, _, curW, _ => decide (curW ≤ limit)
  | rem + 1, idx, curW, chosen =>
    if curW > limit then false
    else if curW + remCompatibleWeight n edges weights chosen idx ≤ limit then true
    else
      let okExcl := bnbWmisAux n edges weights limit rem (idx + 1) curW chosen
      if !okExcl then false
      else if adjOkWith n edges idx chosen then
        bnbWmisAux n edges weights limit rem (idx + 1) (curW + weights[idx]!) (idx :: chosen)
      else true

private theorem listWeight_filter_succ (weights : Array Nat) (idx : Nat) :
    ∀ (S : List Nat), S.Nodup → idx ∈ S →
      listWeight weights (S.filter (· < idx + 1)) =
      weights[idx]! + listWeight weights (S.filter (· < idx)) := by
  intro S hnd hmem
  induction S with
  | nil => cases hmem
  | cons x xs ihs =>
    rcases List.mem_cons.mp hmem with hxeq | hm
    · have hne : x ∉ xs := (List.nodup_cons.mp hnd).1
      have h1 : (x :: xs).filter (· < idx + 1) = x :: xs.filter (· < idx + 1) := by
        have hxlt : x < idx + 1 := by omega
        simp [hxlt]
      have h2 : xs.filter (· < idx + 1) = xs.filter (· < idx) := by
        apply List.filter_congr
        intro z hz
        have hzne : z ≠ idx := fun heq => hne (hxeq ▸ heq ▸ hz)
        by_cases hlt : z < idx
        · have hlt2 : z < idx + 1 := by omega
          simp [hlt, hlt2]
        · have hnot2 : ¬ (z < idx + 1) := by omega
          simp [hlt, hnot2]
      have h3 : (x :: xs).filter (· < idx) = xs.filter (· < idx) := by
        have hnx : ¬ (x < idx) := by omega
        simp [hnx]
      rw [h1, h2, h3, listWeight_cons, hxeq]
    · have ihxs := ihs (List.nodup_cons.mp hnd).2 hm
      by_cases hx1 : x < idx
      · have hlt2 : x < idx + 1 := by omega
        simp [hx1, hlt2, listWeight_cons, ihxs]; omega
      · have hne : x ≠ idx := by intro heq; subst heq; exact (List.nodup_cons.mp hnd).1 hm
        have hnot2 : ¬ (x < idx + 1) := by omega
        simp [hx1, hnot2, ihxs]

theorem bnbWmisAux_sound {n : Nat} {edges : List (Nat × Nat)} {weights : Array Nat} {limit : Nat} :
    ∀ (rem idx curW : Nat) (chosen : List Nat),
      idx + rem = n →
      bnbWmisAux n edges weights limit rem idx curW chosen = true →
      ∀ (S : List Nat), ValidIndepSet n edges S → S.Nodup →
        (∀ x ∈ chosen, x ∈ S ∧ x < idx) →
        curW = listWeight weights (S.filter (· < idx)) →
        listWeight weights S ≤ limit := by
  intro rem
  induction rem with
  | zero =>
    intro idx curW chosen hlen hchk S hind hnd hch hcw
    simp only [bnbWmisAux, decide_eq_true_eq] at hchk
    have hall_lt : S.filter (· < idx) = S :=
      List.filter_eq_self.mpr fun x hx => by
        simp only [decide_eq_true_eq]
        have := hind.1 x hx
        omega
    rw [← hall_lt, ← hcw]
    exact hchk
  | succ r ih =>
    intro idx curW chosen hlen hchk S hind hnd hch hcw
    simp only [bnbWmisAux] at hchk
    by_cases hgt : curW > limit
    · simp [hgt] at hchk
    · simp only [hgt, ↓reduceIte] at hchk
      by_cases hpr : curW + remCompatibleWeight n edges weights chosen idx ≤ limit
      · have hsplit := listWeight_split (weights := weights) hind hnd idx
        have hrem := listWeight_le_remCompatible (weights := weights) hind (fun x hx => (hch x hx).1) idx
          (S.filter (fun v => decide (idx ≤ v))) (hnd.sublist List.filter_sublist) (fun v hv => by
            simp only [List.mem_filter, decide_eq_true_eq] at hv
            exact ⟨hv.1, hv.2, hind.1 v hv.1⟩)
        have heq_sum : listWeight weights S =
            listWeight weights (S.filter (· < idx)) + listWeight weights (S.filter (fun v => decide (idx ≤ v))) := by
          clear hsplit hrem hpr hchk hgt hch hcw ih
          induction S with
          | nil => simp [listWeight]
          | cons x xs ihs =>
            rw [listWeight_cons]
            have ihxs := ihs ⟨fun u hu => hind.1 u (List.Mem.tail _ hu),
              fun p hp ⟨h1, h2⟩ => hind.2 p hp ⟨List.Mem.tail _ h1, List.Mem.tail _ h2⟩⟩
              (List.nodup_cons.mp hnd).2
            by_cases hx : x < idx
            · have hf1 : (x :: xs).filter (· < idx) = x :: xs.filter (· < idx) := by simp [hx]
              have hf2 : (x :: xs).filter (fun v => decide (idx ≤ v)) = xs.filter (fun v => decide (idx ≤ v)) := by
                simp [Nat.not_le.mpr hx]
              rw [hf1, hf2, listWeight_cons]
              omega
            · have hge : idx ≤ x := Nat.le_of_not_lt hx
              have hf1 : (x :: xs).filter (· < idx) = xs.filter (· < idx) := by simp [hx]
              have hf2 : (x :: xs).filter (fun v => decide (idx ≤ v)) = x :: xs.filter (fun v => decide (idx ≤ v)) := by
                simp [hge]
              rw [hf1, hf2, listWeight_cons]
              omega
        omega
      · simp only [hpr, ↓reduceIte] at hchk
        have h_excl : bnbWmisAux n edges weights limit r (idx + 1) curW chosen = true := by
          cases h1 : bnbWmisAux n edges weights limit r (idx + 1) curW chosen <;> simp_all
        simp only [h_excl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hmem : idx ∈ S
        · have hok : adjOkWith n edges idx chosen = true :=
            adjOkWith_sound (fun x hx => (hch x hx).1) hind hmem
          simp only [hok, ↓reduceIte] at hchk
          have hfilt_eq := listWeight_filter_succ weights idx S hnd hmem
          refine ih (idx + 1) (curW + weights[idx]!) (idx :: chosen) (by omega) hchk S hind hnd ?_ ?_
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hm
            · exact ⟨hmem, by omega⟩
            · have hc := hch x hm; exact ⟨hc.1, by omega⟩
          · rw [hfilt_eq, hcw]; omega
        · have hfilt_eq : S.filter (· < idx + 1) = S.filter (· < idx) := by
            apply List.filter_congr
            intro z hz
            have hzne : z ≠ idx := fun heq => hmem (heq ▸ hz)
            by_cases hlt : z < idx
            · have hlt2 : z < idx + 1 := by omega
              simp [hlt, hlt2]
            · have hnot2 : ¬ (z < idx + 1) := by omega
              simp [hlt, hnot2]
          refine ih (idx + 1) curW chosen (by omega) h_excl S hind hnd ?_ ?_
          · intro x hx
            have hc := hch x hx; exact ⟨hc.1, by omega⟩
          · rw [hfilt_eq]; exact hcw

def checkDualWmis (n : Nat) (edges : List (Nat × Nat)) (weights : Array Nat) (limit : Nat) : Bool :=
  (weights.size == n) && bnbWmisAux n edges weights limit n 0 0 []

theorem checkDualWmis_sound {n : Nat} {edges : List (Nat × Nat)} {weights : Array Nat} {limit : Nat}
    (h : checkDualWmis n edges weights limit = true) :
    ∀ S : List Nat, ValidIndepSet n edges S → S.Nodup → listWeight weights S ≤ limit := by
  simp only [checkDualWmis, Bool.and_eq_true, beq_iff_eq] at h
  intro S hind hnd
  refine bnbWmisAux_sound n 0 0 [] (by omega) h.2 S hind hnd (fun _ hx => by cases hx) ?_
  have hnil : S.filter (· < 0) = [] := List.filter_eq_nil_iff.mpr fun _ _ => by simp
  rw [hnil]
  rfl

-- Dual LP inequality: if every vertex is covered to >= D by classes and every indep set has weight <= limit
-- under dual weights, then (sum_v weights[v]) * D <= limit * fracTotalWeight(classes).

private theorem foldl_sum_mul_const (classes : List (List Nat × Nat)) (c : Nat) :
    classes.foldl (fun acc cl => acc + c * cl.2) 0 =
    c * fracTotalWeight classes := by
  suffices ∀ (a : Nat),
      classes.foldl (fun acc cl => acc + c * cl.2) a =
      a + c * classes.foldl (fun acc cl => acc + cl.2) 0 from by
    simpa [fracTotalWeight] using this 0
  intro a
  induction classes generalizing a with
  | nil => simp
  | cons cl rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + c * cl.2), foldl_add_init rest (fun x => x.2) cl.2, Nat.mul_add]
    omega

private theorem foldl_cov_le_sum (n : Nat) (edges : List (Nat × Nat))
    (weights : Array Nat) (limit : Nat)
    (hbound : ∀ S : List Nat, ValidIndepSet n edges S → S.Nodup → listWeight weights S ≤ limit)
    (classes : List (List Nat × Nat)) (hvalid : ∀ cl ∈ classes, ValidIndepSet n edges cl.1) :
    (List.range n).foldl (fun acc v =>
      acc + weights[v]! * (classes.foldl (fun ac cl => if cl.1.contains v then ac + cl.2 else ac) 0)) 0 ≤
    limit * fracTotalWeight classes := by
  -- Swap sums via induction on classes
  suffices ∀ (baseCov : Nat → Nat),
      (List.range n).foldl (fun acc v =>
        acc + weights[v]! * (classes.foldl (fun ac cl => if cl.1.contains v then ac + cl.2 else ac) (baseCov v))) 0 =
      (List.range n).foldl (fun acc v => acc + weights[v]! * baseCov v) 0 +
      classes.foldl (fun acc cl =>
        acc + ((List.range n).foldl (fun a v => if cl.1.contains v then a + weights[v]! else a) 0) * cl.2) 0 by
    have hswap := this (fun _ => 0)
    simp only [Nat.mul_zero, Nat.add_zero] at hswap
    have hzero : (List.range n).foldl (fun acc (_ : Nat) => acc) 0 = 0 := by
      clear hswap hbound hvalid
      induction (List.range n) with
      | nil => rfl
      | cons _ xs ih' => simpa using ih'
    rw [hzero, Nat.zero_add] at hswap
    rw [hswap, ← foldl_sum_mul_const classes limit]
    apply foldl_ge_step classes _ _ 0 0 (Nat.le_refl 0)
    intro cl hcl
    apply Nat.mul_le_mul_right
    -- Show (List.range n).foldl (if cl.1.contains v then weights[v]! else 0) <= limit
    let filt := (List.range n).filter (fun v => cl.1.contains v)
    have hfilt_nd : filt.Nodup := List.nodup_range.sublist List.filter_sublist
    have hfilt_ind : ValidIndepSet n edges filt := by
      have hci := hvalid cl hcl
      refine ⟨fun u hu => ?_, fun p hp ⟨h1, h2⟩ => ?_⟩
      · simp only [filt, List.mem_filter, List.mem_range] at hu
        exact hu.1
      · simp only [filt, List.mem_filter, List.mem_range, List.contains_iff_mem] at h1 h2
        exact hci.2 p hp ⟨h1.2, h2.2⟩
    have hfilt_eq : (List.range n).foldl (fun a v => if cl.1.contains v then a + weights[v]! else a) 0 =
        listWeight weights filt := by
      simp only [listWeight, filt]
      suffices ∀ (xs : List Nat) (a : Nat),
          xs.foldl (fun ac v => if cl.1.contains v then ac + weights[v]! else ac) a =
          (xs.filter (fun v => cl.1.contains v)).foldl (fun ac v => ac + weights[v]!) a from
        this (List.range n) 0
      intro xs a
      induction xs generalizing a with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.foldl_cons, List.filter_cons]
        by_cases hcx : cl.1.contains x = true
        · simp only [hcx, ↓reduceIte]; exact ihx _
        · simp only [hcx, Bool.false_eq_true, ↓reduceIte]; exact ihx _
    rw [hfilt_eq]
    exact hbound filt hfilt_ind hfilt_nd
  intro baseCov
  clear hvalid hbound
  induction classes generalizing baseCov with
  | nil =>
    simp only [List.foldl_nil, Nat.add_zero]
  | cons cl rest ih =>
    have hcongr : (List.range n).foldl (fun acc v =>
        acc + weights[v]! * (cl :: rest).foldl (fun ac c => if c.1.contains v then ac + c.2 else ac) (baseCov v)) 0 =
        (List.range n).foldl (fun acc v =>
          acc + weights[v]! * rest.foldl (fun ac c => if c.1.contains v then ac + c.2 else ac)
            (if cl.1.contains v then baseCov v + cl.2 else baseCov v)) 0 := rfl
    rw [hcongr]
    have ih1 := ih (fun v => if cl.1.contains v then baseCov v + cl.2 else baseCov v)
    rw [ih1]
    -- Show foldl_sum with step (cl.1.contains v) separates cleanly
    have hsep : (List.range n).foldl (fun acc v =>
        acc + weights[v]! * (if cl.1.contains v then baseCov v + cl.2 else baseCov v)) 0 =
        (List.range n).foldl (fun acc v => acc + weights[v]! * baseCov v) 0 +
        ((List.range n).foldl (fun a v => if cl.1.contains v then a + weights[v]! else a) 0) * cl.2 := by
      clear ih ih1 hcongr
      suffices ∀ (xs : List Nat) (a0 a1 a2 : Nat), a0 = a1 + a2 * cl.2 →
          xs.foldl (fun acc v => acc + weights[v]! * (if cl.1.contains v then baseCov v + cl.2 else baseCov v)) a0 =
          xs.foldl (fun acc v => acc + weights[v]! * baseCov v) a1 +
          (xs.foldl (fun a v => if cl.1.contains v then a + weights[v]! else a) a2) * cl.2 from
        this (List.range n) 0 0 0 (by simp)
      intro xs a0 a1 a2 heq
      induction xs generalizing a0 a1 a2 with
      | nil => exact heq
      | cons x xs ihx =>
        simp only [List.foldl_cons]
        by_cases hc : cl.1.contains x = true
        · simp only [hc, ↓reduceIte]
          apply ihx
          rw [Nat.mul_add, Nat.add_mul]
          omega
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          apply ihx
          omega
    rw [hsep]
    have houter : (cl :: rest).foldl (fun acc c =>
        acc + ((List.range n).foldl (fun a v => if c.1.contains v then a + weights[v]! else a) 0) * c.2) 0 =
        ((List.range n).foldl (fun a v => if cl.1.contains v then a + weights[v]! else a) 0) * cl.2 +
        rest.foldl (fun acc c =>
          acc + ((List.range n).foldl (fun a v => if c.1.contains v then a + weights[v]! else a) 0) * c.2) 0 := by
      simpa [List.foldl_cons, Nat.zero_add] using foldl_add_init rest (fun cl' =>
        ((List.range n).foldl (fun a v => if cl'.1.contains v then a + weights[v]! else a) 0) * cl'.2)
        (((List.range n).foldl (fun a v => if cl.1.contains v then a + weights[v]! else a) 0) * cl.2)
    rw [houter]
    omega

theorem dual_chif_lower_bound {n D : Nat} {edges : List (Nat × Nat)} {weights : Array Nat} {limit : Nat}
    (hbound : ∀ S : List Nat, ValidIndepSet n edges S → S.Nodup → listWeight weights S ≤ limit)
    {classes : List (List Nat × Nat)} (hfc : ValidFracColoring n D edges classes) :
    ((List.range n).foldl (fun acc v => acc + weights[v]!) 0) * D ≤ limit * fracTotalWeight classes := by
  have h1 : ((List.range n).foldl (fun acc v => acc + weights[v]!) 0) * D ≤
      (List.range n).foldl (fun acc v =>
        acc + weights[v]! * (classes.foldl (fun ac cl => if cl.1.contains v then ac + cl.2 else ac) 0)) 0 := by
    suffices ∀ (xs : List Nat), (∀ v ∈ xs, v < n) →
        ∀ (a b : Nat), a * D ≤ b →
        (xs.foldl (fun acc v => acc + weights[v]!) a) * D ≤
        xs.foldl (fun acc v =>
          acc + weights[v]! * (classes.foldl (fun ac cl => if cl.1.contains v then ac + cl.2 else ac) 0)) b from
      this (List.range n) (fun _ hv => List.mem_range.mp hv) 0 0 (by simp)
    intro xs hxs a b hab
    induction xs generalizing a b with
    | nil => exact hab
    | cons x xs ihx =>
      simp only [List.foldl_cons]
      apply ihx (fun v hv => hxs v (List.Mem.tail _ hv))
      have hcov := hfc.2 x (hxs x (List.Mem.head _))
      have hmul : weights[x]! * D ≤
          weights[x]! * (classes.foldl (fun ac cl => if cl.1.contains x then ac + cl.2 else ac) 0) :=
        Nat.mul_le_mul_left _ hcov
      rw [Nat.add_mul]
      omega
  exact Nat.le_trans h1 (foldl_cov_le_sum n edges weights limit hbound classes hfc.1)

end HNCert