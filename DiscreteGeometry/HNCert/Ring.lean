/-!
Exact algebraic coordinate & distinctness verification in pure Lean 4 (no Mathlib, no `native_decide`, no `sorry`).
Supports:
- Multi-quadratic extensions Q(sqrt(d_1), ..., sqrt(d_r)) over Z (scaled by common denominator D > 0).
- Polynomial quotient rings Q[t]/(P(t)) and cyclotomic Q(zeta_m) over Z/Q.
- Linear-time vertex distinctness via permutation + strict lexicographic chain witness.
-/

namespace HNCert

/-- Strict lexicographic comparison on integer lists of equal length. -/
def listIntLt : List Int → List Int → Bool
  | [], [] => false
  | x :: xs, y :: ys => if x < y then true else if x == y then listIntLt xs ys else false
  | _, _ => false

/-- Strict lexicographic comparison on points (lists of coordinate coefficient lists). -/
def pointLt : List (List Int) → List (List Int) → Bool
  | [], [] => false
  | x :: xs, y :: ys =>
    if listIntLt x y then true
    else if x == y then pointLt xs ys
    else false
  | _, _ => false

theorem listIntLt_irrefl (xs : List Int) : listIntLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [listIntLt, ih]

theorem listIntLt_trans {a b c : List Int} (hab : listIntLt a b = true) (hbc : listIntLt b c = true) :
    listIntLt a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [listIntLt] at hab
    | cons _ _ => simp [listIntLt] at hab
  | cons x xs ih =>
    cases b with
    | nil => simp [listIntLt] at hab
    | cons y ys =>
      cases c with
      | nil => simp [listIntLt] at hbc
      | cons z zs =>
        simp only [listIntLt] at hab hbc ⊢
        by_cases hxy : x < y
        · simp only [hxy, ↓reduceIte] at hab
          by_cases hyz : y < z
          · have hxz : x < z := Int.lt_trans hxy hyz
            simp [hxz]
          · simp only [hyz, ↓reduceIte] at hbc
            by_cases hyzeq : (y == z) = true
            · have hyz' : y = z := eq_of_beq hyzeq
              rw [← hyz']
              simp [hxy]
            · simp [hyzeq] at hbc
        · simp only [hxy, ↓reduceIte] at hab
          by_cases hxyeq : (x == y) = true
          · simp only [hxyeq, ↓reduceIte] at hab
            have hxy' : x = y := eq_of_beq hxyeq
            rw [hxy']
            by_cases hyz : y < z
            · simp [hyz]
            · simp only [hyz, ↓reduceIte] at hbc
              by_cases hyzeq : (y == z) = true
              · simp only [hyzeq, ↓reduceIte] at hbc
                have hyz' : y = z := eq_of_beq hyzeq
                rw [← hyz']
                simp only [Int.lt_irrefl, ↓reduceIte, beq_self_eq_true]
                exact ih hab hbc
              · simp [hyzeq] at hbc
          · simp [hxyeq] at hab

theorem listIntLt_ne {a b : List Int} (h : listIntLt a b = true) : a ≠ b := by
  intro heq
  subst heq
  rw [listIntLt_irrefl] at h
  exact Bool.false_ne_true h

theorem pointLt_irrefl (xs : List (List Int)) : pointLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [pointLt, listIntLt_irrefl, ih]

theorem pointLt_trans {a b c : List (List Int)} (hab : pointLt a b = true) (hbc : pointLt b c = true) :
    pointLt a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b <;> simp [pointLt] at hab
  | cons x xs ih =>
    cases b with
    | nil => simp [pointLt] at hab
    | cons y ys =>
      cases c with
      | nil => simp [pointLt] at hbc
      | cons z zs =>
        simp only [pointLt] at hab hbc ⊢
        by_cases hxy : listIntLt x y = true
        · simp only [hxy, ↓reduceIte] at hab
          by_cases hyz : listIntLt y z = true
          · simp [listIntLt_trans hxy hyz]
          · simp only [hyz, ↓reduceIte] at hbc
            by_cases hyzeq : (y == z) = true
            · have hyz' : y = z := eq_of_beq hyzeq
              rw [← hyz']
              simp [hxy]
            · simp [hyzeq] at hbc
        · simp only [hxy, ↓reduceIte] at hab
          by_cases hxyeq : (x == y) = true
          · simp only [hxyeq, ↓reduceIte] at hab
            have hxy' : x = y := eq_of_beq hxyeq
            rw [hxy']
            by_cases hyz : listIntLt y z = true
            · simp [hyz]
            · simp only [hyz, ↓reduceIte] at hbc
              by_cases hyzeq : (y == z) = true
              · simp only [hyzeq, ↓reduceIte] at hbc
                have hyz' : y = z := eq_of_beq hyzeq
                rw [← hyz']
                simp only [listIntLt_irrefl, ↓reduceIte, beq_self_eq_true]
                exact ih hab hbc
              · simp [hyzeq] at hbc
          · simp [hxyeq] at hab

theorem pointLt_ne {a b : List (List Int)} (h : pointLt a b = true) : a ≠ b := by
  intro heq
  subst heq
  rw [pointLt_irrefl] at h
  exact Bool.false_ne_true h

/-- Check strictly increasing chain under `pointLt`. -/
def isChainPointLt : List (List (List Int)) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => pointLt a b && isChainPointLt (b :: rest)

theorem isChainPointLt_lt {l : List (List (List Int))} (h : isChainPointLt l = true) :
    ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → pointLt l[i] l[j] = true := by
  induction l with
  | nil => intro i _ hi; contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro i j hi hj hij
      simp at hi hj
      omega
    | cons y ys =>
      intro i j hi hj hij
      simp only [isChainPointLt, Bool.and_eq_true] at h
      obtain ⟨hxy, hrest⟩ := h
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => exact hxy
          | succ j'' =>
            have hyz := ih hrest 0 (j'' + 1) (by simp) (by simpa using hj) (by omega)
            exact pointLt_trans hxy hyz
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih hrest i' j' (by simpa using hi) (by simpa using hj) (by omega)

/-- Check that `perm` and `inv` are mutual bijections on `[0, n)` and `perm` sorts `verts` strictly. -/
def checkDistinctWitness (verts : Array (List (List Int))) (perm inv : Array Nat) : Bool :=
  let n := verts.size
  if perm.size == n && inv.size == n then
    let invOk := (List.range n).all fun i =>
      let p := inv[i]!
      decide (p < n) && (perm[p]! == i)
    let sorted := perm.toList.map fun idx => verts[idx]!
    invOk && isChainPointLt sorted
  else false

theorem checkDistinctWitness_sound
    {verts : Array (List (List Int))} {perm inv : Array Nat}
    (h : checkDistinctWitness verts perm inv = true) :
    ∀ i j, i < verts.size → j < verts.size → i ≠ j → verts[i]! ≠ verts[j]! := by
  simp only [checkDistinctWitness] at h
  split at h
  · rename_i hsz
    simp only [Bool.and_eq_true, beq_iff_eq] at hsz
    obtain ⟨hpermSz, _⟩ := hsz
    simp only [Bool.and_eq_true] at h
    obtain ⟨hinvOk, hchain⟩ := h
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hinvOk
    intro i j hi hj hij
    have hiInv := hinvOk i hi
    have hjInv := hinvOk j hj
    let pi := inv[i]!
    let pj := inv[j]!
    have hpi_lt : pi < verts.size := hiInv.1
    have hpj_lt : pj < verts.size := hjInv.1
    have hpi_eq : perm[pi]! = i := hiInv.2
    have hpj_eq : perm[pj]! = j := hjInv.2
    have hp_ne : pi ≠ pj := by
      intro hpeq
      have h1 : perm[pi]! = perm[pj]! := congrArg (fun k => perm[k]!) hpeq
      rw [hpi_eq, hpj_eq] at h1
      exact hij h1
    let sorted := perm.toList.map fun idx => verts[idx]!
    have hlen : sorted.length = verts.size := by
      simp [sorted, hpermSz]
    have get_sorted (k : Nat) (hk : k < verts.size) :
        sorted[k]'(by rw [hlen]; exact hk) = verts[perm[k]!]! := by
      have hkp : k < perm.size := hpermSz ▸ hk
      simp [sorted, Array.getElem_toList, getElem!_pos, hkp]
    have hlt_sorted : ∀ a b (ha : a < verts.size) (hb : b < verts.size), a ≠ b →
        sorted[a]'(by rw [hlen]; exact ha) ≠ sorted[b]'(by rw [hlen]; exact hb) := by
      intro a b ha hb hab
      cases Nat.lt_or_gt_of_ne hab with
      | inl hlt =>
        exact pointLt_ne (isChainPointLt_lt hchain a b (by rw [hlen]; exact ha) (by rw [hlen]; exact hb) hlt)
      | inr hgt =>
        exact Ne.symm (pointLt_ne (isChainPointLt_lt hchain b a (by rw [hlen]; exact hb) (by rw [hlen]; exact ha) hgt))
    have hne := hlt_sorted pi pj hpi_lt hpj_lt hp_ne
    rw [get_sorted pi hpi_lt, get_sorted pj hpj_lt, hpi_eq, hpj_eq] at hne
    exact hne
  · exact absurd h Bool.false_ne_true

-- =========================================================================
-- Multi-quadratic ring Q(sqrt(d_1), ..., sqrt(d_r)) (scaled by D > 0 over Z)
-- =========================================================================

def mqAdd (a b : List Int) : List Int :=
  List.zipWith (· + ·) a b

def mqSub (a b : List Int) : List Int :=
  List.zipWith (· - ·) a b

/-- Compute basis-product coefficient: e_i * e_j = coeff * e_{i xor j}. -/
def mqMaskFactor (rads : List Int) (i j : Nat) : Int :=
  let common : Nat := i &&& j
  (List.range rads.length).foldl (fun (acc : Int) (bit : Nat) =>
    if ((common >>> bit) &&& (1 : Nat)) == (1 : Nat) then
      let r : Int := rads.getD bit 0
      acc * r
    else acc) (1 : Int)

def mqMul (rads : List Int) (a b : List Int) : List Int :=
  let m := a.length
  let init := List.replicate m (0 : Int)
  (List.range m).foldl (fun (acc : List Int) (i : Nat) =>
    let ai : Int := a.getD i 0
    if ai == (0 : Int) then acc
    else
      (List.range m).foldl (fun (acc2 : List Int) (j : Nat) =>
        let bj : Int := b.getD j 0
        if bj == (0 : Int) then acc2
        else
          let k := i ^^^ j
          let f := mqMaskFactor rads i j
          acc2.set k (acc2.getD k 0 + ai * bj * f)
      ) acc
  ) init

def mqConst (m : Nat) (c : Int) : List Int :=
  c :: List.replicate (m - 1) 0

def mqNormSq (rads : List Int) (u v : List (List Int)) : List Int :=
  let m := match u with | x :: _ => x.length | [] => 1
  let zero := List.replicate m (0 : Int)
  (List.zip u v).foldl (fun acc (uc, vc) =>
    let d := mqSub uc vc
    mqAdd acc (mqMul rads d d)
  ) zero

def checkMQEdges (rads : List Int) (denomSq : Int) (verts : Array (List (List Int))) (edges : List (Nat × Nat)) : Bool :=
  let m := 1 <<< rads.length
  let target := mqConst m denomSq
  edges.all fun (u, v) =>
    u < verts.size && v < verts.size && mqNormSq rads verts[u]! verts[v]! == target

def checkMQNonEdges (rads : List Int) (denomSq : Int) (verts : Array (List (List Int))) (edges : List (Nat × Nat)) : Bool :=
  let m := 1 <<< rads.length
  let target := mqConst m denomSq
  let n := verts.size
  let edgeSet := edges.map (fun (u, v) => if u <= v then (u, v) else (v, u))
  (List.range n).all fun u =>
    (List.range n).all fun v =>
      if u < v && !edgeSet.contains (u, v) then
        mqNormSq rads verts[u]! verts[v]! != target
      else true

-- =========================================================================
-- Cyclotomic / Polynomial Quotient Ring Z[t]/(P(t))
-- =========================================================================

def polyAdd : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polySub : List Int → List Int → List Int
  | [], b => b.map (- ·)
  | a, [] => a
  | x :: xs, y :: ys => (x - y) :: polySub xs ys

def polyScale (c : Int) (a : List Int) : List Int :=
  a.map (c * ·)

def polyMulRaw (a b : List Int) : List Int :=
  a.foldr (fun x acc => polyAdd (polyScale x b) (0 :: acc)) []

def polyTrim (a : List Int) : List Int :=
  (a.reverse.dropWhile (· == 0)).reverse

def polyModMonicAux (modPoly : List Int) (d : Nat) : Nat → List Int → List Int
  | 0, p => polyTrim p
  | fuel + 1, p =>
    let p := polyTrim p
    if p.length <= d then p
    else
      let lead := p.getLast!
      let shift := p.length - 1 - d
      let subTerm := (List.replicate shift (0 : Int)) ++ polyScale lead modPoly
      polyModMonicAux modPoly d fuel (polySub p subTerm)

def polyModMonic (modPoly : List Int) (p : List Int) : List Int :=
  let d := modPoly.length - 1
  polyModMonicAux modPoly d (p.length + 1) p

def polyPad (len : Nat) (p : List Int) : List Int :=
  (p ++ List.replicate len 0).take len

def cycloConj (m : Nat) (phi : List Int) (a : List Int) : List Int :=
  let d := phi.length - 1
  let raw := (List.range a.length).foldl (fun acc k =>
    let ck := a[k]!
    if ck == 0 then acc
    else
      let kp := (m - (k % m)) % m
      let term := (List.replicate kp (0 : Int)) ++ [ck]
      polyAdd acc term
  ) []
  polyPad d (polyModMonic phi raw)

def checkCycloEdges (m : Nat) (phi : List Int) (denomSq : Int) (verts : Array (List (List Int))) (edges : List (Nat × Nat)) : Bool :=
  let d := phi.length - 1
  let target := polyPad d [denomSq]
  edges.all fun (u, v) =>
    if u < verts.size && v < verts.size then
      let uc := verts[u]![0]!
      let vc := verts[v]![0]!
      let diff := polySub uc vc
      let diffConj := cycloConj m phi diff
      let normSq := polyPad d (polyModMonic phi (polyMulRaw diff diffConj))
      normSq == target
    else false

def checkCycloNonEdges (m : Nat) (phi : List Int) (denomSq : Int) (verts : Array (List (List Int))) (edges : List (Nat × Nat)) : Bool :=
  let d := phi.length - 1
  let target := polyPad d [denomSq]
  let n := verts.size
  let edgeSet := edges.map (fun (u, v) => if u <= v then (u, v) else (v, u))
  (List.range n).all fun u =>
    (List.range n).all fun v =>
      if u < v && !edgeSet.contains (u, v) then
        let uc := verts[u]![0]!
        let vc := verts[v]![0]!
        let diff := polySub uc vc
        let diffConj := cycloConj m phi diff
        let normSq := polyPad d (polyModMonic phi (polyMulRaw diff diffConj))
        normSq != target
      else true

/-- Pseudo-remainder modulo `modPoly` (arbitrary nonzero leading coeff `lead`).
    Since Q[t]/(modPoly) is a field/ring of char 0, `p == 0` in Q[t]/(modPoly) iff pseudo-rem is 0. -/
def polyPseudoModAux (modPoly : List Int) (d : Nat) (lead : Int) : Nat → List Int → List Int
  | 0, p => polyTrim p
  | fuel + 1, p =>
    let p := polyTrim p
    if p.length <= d then p
    else
      let lc := p.getLast!
      let shift := p.length - 1 - d
      let subTerm := (List.replicate shift (0 : Int)) ++ polyScale lc modPoly
      polyPseudoModAux modPoly d lead fuel (polySub (polyScale lead p) subTerm)

def polyPseudoMod (modPoly : List Int) (p : List Int) : List Int :=
  let d := modPoly.length - 1
  let lead := modPoly.getLast!
  polyPseudoModAux modPoly d lead (p.length + 1) p

def checkNFEdges (modPoly : List Int) (denomSq : Int) (verts : Array (List (List Int))) (edges : List (Nat × Nat)) : Bool :=
  edges.all fun (u, v) =>
    if u < verts.size && v < verts.size then
      let sumSq := (List.zip verts[u]! verts[v]!).foldl (fun acc (uc, vc) =>
        let diff := polySub uc vc
        polyAdd acc (polyMulRaw diff diff)
      ) []
      let target := polySub sumSq [denomSq]
      (polyPseudoMod modPoly target).isEmpty
    else false

def checkRationalEdges (denomSq : Int) (verts : Array (List (List Int))) (edges : List (Nat × Nat)) : Bool :=
  edges.all fun (u, v) =>
    if u < verts.size && v < verts.size then
      let sumSq := (List.zip verts[u]! verts[v]!).foldl (fun acc (uc, vc) =>
        let d := uc.getD 0 0 - vc.getD 0 0
        acc + d * d
      ) (0 : Int)
      sumSq == denomSq
    else false

def polyEq (a b : List Int) : Bool :=
  match a with
  | [] => b.all (· == (0 : Int))
  | x :: xs =>
    match b with
    | [] => x == (0 : Int) && xs.all (· == (0 : Int))
    | y :: ys => x == y && polyEq xs ys

def cycloConjRaw (m : Nat) (a : List Int) : List Int :=
  (List.range a.length).foldl (fun acc k =>
    let ck := a.getD k 0
    if ck == (0 : Int) then acc
    else
      let kp := (m - (k % m)) % m
      polyAdd acc ((List.replicate kp (0 : Int)) ++ [ck])
  ) []

def checkCycloEdgesW (m : Nat) (phi : List Int) (denomSq : Int)
    (verts : Array (List (List Int))) (edges : List (Nat × Nat))
    (items : List ((Nat × Nat) × List Int)) : Bool :=
  (items.map Prod.fst == edges) &&
  items.all fun ((u, v), q) =>
    if u < verts.size && v < verts.size then
      let uc := verts[u]![0]!
      let vc := verts[v]![0]!
      let diff := polySub uc vc
      let prod := polyMulRaw diff (cycloConjRaw m diff)
      polyEq prod (polyAdd [denomSq] (polyMulRaw q phi))
    else false

def nonEdgePairs (n : Nat) (edges : List (Nat × Nat)) : List (Nat × Nat) :=
  let edgeSet := edges.map (fun (u, v) => if u <= v then (u, v) else (v, u))
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v => u < v && !edgeSet.contains (u, v)).map fun v => (u, v)

def checkCycloNonEdgesW (m : Nat) (phi : List Int) (denomSq : Int)
    (verts : Array (List (List Int))) (edges : List (Nat × Nat))
    (items : List ((Nat × Nat) × List Int × List Int)) : Bool :=
  let d := phi.length - 1
  (items.map Prod.fst == nonEdgePairs verts.size edges) &&
  items.all fun ((u, v), q, r) =>
    if u < verts.size && v < verts.size then
      let uc := verts[u]![0]!
      let vc := verts[v]![0]!
      let diff := polySub uc vc
      let prod := polyMulRaw diff (cycloConjRaw m diff)
      r.length <= d && r.any (· != (0 : Int)) &&
      polyEq prod (polyAdd [denomSq] (polyAdd (polyMulRaw q phi) r))
    else false

def checkNFEdgesW (modPoly : List Int) (denomSq : Int)
    (verts : Array (List (List Int))) (edges : List (Nat × Nat))
    (items : List ((Nat × Nat) × Int × List Int)) : Bool :=
  (items.map Prod.fst == edges) &&
  items.all fun ((u, v), dq, q) =>
    if u < verts.size && v < verts.size && dq > 0 then
      let sumSq := (List.zip verts[u]! verts[v]!).foldl (fun acc (uc, vc) =>
        let diff := polySub uc vc
        polyAdd acc (polyMulRaw diff diff)
      ) []
      let target := polySub sumSq [denomSq]
      polyEq (polyScale dq target) (polyMulRaw q modPoly)
    else false


def checkNFNonEdgesW (modPoly : List Int) (denomSq : Int)
    (verts : Array (List (List Int))) (edges : List (Nat × Nat))
    (items : List ((Nat × Nat) × Int × List Int × List Int)) : Bool :=
  let d := modPoly.length - 1
  (items.map Prod.fst == nonEdgePairs verts.size edges) &&
  items.all fun ((u, v), dq, q, r) =>
    if u < verts.size && v < verts.size && dq > 0 then
      let sumSq := (List.zip verts[u]! verts[v]!).foldl (fun acc (uc, vc) =>
        let diff := polySub uc vc
        polyAdd acc (polyMulRaw diff diff)
      ) []
      let target := polySub sumSq [denomSq]
      r.length <= d && r.any (· != (0 : Int)) &&
      polyEq (polyScale dq target) (polyAdd (polyMulRaw q modPoly) r)
    else false

-- 1. Fast Q(sqrt(d)) pairwise checker (edges + non-edges in one structural list sweep)

def mqNormSq1Loop (d : Int) : List (List Int) → List (List Int) → Int → Int → (Int × Int)
  | [u0, u1] :: us, [v0, v1] :: vs, s0, s1 =>
    let d0 := u0 - v0
    let d1 := u1 - v1
    mqNormSq1Loop d us vs (s0 + d0 * d0 + d * d1 * d1) (s1 + 2 * d0 * d1)
  | _, _, s0, s1 => (s0, s1)

def mqNormSq1Eq (d denomSq : Int) (u v : List (List Int)) : Bool :=
  let (s0, s1) := mqNormSq1Loop d u v 0 0
  s0 == denomSq && s1 == 0

def pairGe (u v : Nat) (p : Nat × Nat) : Bool :=
  p.1 > u || (p.1 == u && p.2 >= v)

def isStrictlySortedEdges (n : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | _, _, [] => true
  | u, v, (a, b) :: rest =>
    decide (a < b && b < n) && pairGe u v (a, b) && isStrictlySortedEdges n a (b + 1) rest

def checkMQRow1 (d denomSq : Int) (uIdx : Nat) (uPt : List (List Int)) :
    Nat → List (List (List Int)) → List (Nat × Nat) → Option (List (Nat × Nat))
  | _, [], es => some es
  | vIdx, vPt :: vs, es =>
    let eq := mqNormSq1Eq d denomSq uPt vPt
    match es with
    | (eu, ev) :: es' =>
      if eu == uIdx && ev == vIdx then
        if eq then checkMQRow1 d denomSq uIdx uPt (vIdx + 1) vs es' else none
      else
        if !eq then checkMQRow1 d denomSq uIdx uPt (vIdx + 1) vs es else none
    | [] =>
      if !eq then checkMQRow1 d denomSq uIdx uPt (vIdx + 1) vs [] else none

def checkMQRows1 (d denomSq : Int) :
    Nat → List (List (List Int)) → List (Nat × Nat) → Bool
  | _, [], es => es.isEmpty
  | uIdx, uPt :: us, es =>
    match checkMQRow1 d denomSq uIdx uPt (uIdx + 1) us es with
    | none => false
    | some es' => checkMQRows1 d denomSq (uIdx + 1) us es'

def checkMQPairwise1 (d denomSq : Int) (verts : List (List (List Int))) (edges : List (Nat × Nat)) : Bool :=
  isStrictlySortedEdges verts.length 0 1 edges && checkMQRows1 d denomSq 0 verts edges

theorem pairGe_mono {u v a b : Nat} (hle : u < a ∨ (u = a ∧ v ≤ b)) {p : Nat × Nat}
    (hp : pairGe a b p = true) : pairGe u v p = true := by
  simp only [pairGe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp ⊢
  rcases hle with hlt | ⟨rfl, hv⟩
  · rcases hp with h1 | ⟨h1, _⟩
    · left; omega
    · left; omega
  · rcases hp with h1 | ⟨h1, h2⟩
    · left; omega
    · right; exact ⟨h1, by omega⟩

theorem isSorted_all_ge {n u v : Nat} {es : List (Nat × Nat)}
    (hs : isStrictlySortedEdges n u v es = true) :
    ∀ p ∈ es, p.1 < p.2 ∧ p.2 < n ∧ pairGe u v p = true := by
  induction es generalizing u v with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [isStrictlySortedEdges, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨hab, hbn⟩, hge⟩, htl⟩ := hs
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨hab, hbn, hge⟩
    · have ih_res := ih htl p hmem
      refine ⟨ih_res.1, ih_res.2.1, pairGe_mono ?_ ih_res.2.2⟩
      simp only [pairGe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hge
      rcases hge with h1 | ⟨h1, h2⟩
      · left; exact h1
      · right; exact ⟨h1.symm, by omega⟩

private theorem checkMQRow1_sound (d denomSq : Int) (uIdx : Nat) (uPt : List (List Int))
    (n : Nat) :
    ∀ (vIdx : Nat) (vs : List (List (List Int))) (es es' : List (Nat × Nat)),
      vIdx + vs.length = n →
      isStrictlySortedEdges n uIdx vIdx es = true →
      checkMQRow1 d denomSq uIdx uPt vIdx vs es = some es' →
      isStrictlySortedEdges n uIdx n es' = true ∧
      (∀ (k : Nat) (hk : k < vs.length),
        let j := vIdx + k
        ((uIdx, j) ∈ es → mqNormSq1Eq d denomSq uPt vs[k] = true) ∧
        ((uIdx, j) ∉ es → mqNormSq1Eq d denomSq uPt vs[k] = false)) ∧
      (∀ p ∈ es', p ∈ es) ∧
      (∀ p ∈ es, p.1 > uIdx → p ∈ es') := by
  intro vIdx vs es es' hlen hs hrow
  induction vs generalizing vIdx es with
  | nil =>
    simp only [checkMQRow1] at hrow
    injection hrow with heq
    subst heq
    simp only [List.length_nil, Nat.add_zero] at hlen
    subst hlen
    refine ⟨hs, fun k hk => absurd hk (by simp), fun p hp => hp, fun p hp _ => hp⟩
  | cons vPt vs ih =>
    simp only [List.length_cons] at hlen
    cases es with
    | nil =>
      simp only [checkMQRow1] at hrow
      split at hrow
      · rename_i hneq
        have hfalse : mqNormSq1Eq d denomSq uPt vPt = false := by
          revert hneq; cases mqNormSq1Eq d denomSq uPt vPt <;> simp
        have ih_r := ih (vIdx + 1) [] (by omega) rfl hrow
        refine ⟨ih_r.1, ?_, fun p hp => ih_r.2.2.1 p hp, fun p hp => by cases hp⟩
        intro k hk
        cases k with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          refine ⟨fun h => by simp at h, fun _ => hfalse⟩
        | succ k' =>
          have ihk := ih_r.2.1 k' (by simp at hk; omega)
          have hadd : vIdx + (k' + 1) = (vIdx + 1) + k' := by omega
          simpa [hadd] using ihk
      · contradiction
    | cons hd tl =>
      rcases hd with ⟨eu, ev⟩
      simp only [checkMQRow1] at hrow
      simp only [isStrictlySortedEdges, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨heu_ev, hev_n⟩, hge⟩, htl⟩ := hs
      by_cases hmatch : (eu == uIdx && ev == vIdx) = true
      · simp only [hmatch, ↓reduceIte] at hrow
        have heu : eu = uIdx := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hmatch).1
        have hev : ev = vIdx := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hmatch).2
        subst eu ev
        split at hrow
        · rename_i heq
          have ih_r := ih (vIdx + 1) tl (by omega) htl hrow
          refine ⟨ih_r.1, ?_, fun p hp => List.Mem.tail _ (ih_r.2.2.1 p hp), fun p hp hgt => ?_⟩
          · intro k hk
            cases k with
            | zero =>
              simp only [Nat.add_zero, List.getElem_cons_zero]
              exact ⟨fun _ => heq, fun h => absurd (List.Mem.head _) h⟩
            | succ k' =>
              have ihk := ih_r.2.1 k' (by simp at hk; omega)
              have hadd : vIdx + (k' + 1) = (vIdx + 1) + k' := by omega
              rw [hadd]
              have hne : (uIdx, vIdx + 1 + k') ≠ (uIdx, vIdx) := by intro h; injection h with _ h2; omega
              simpa [List.mem_cons, hne] using ihk
          · rcases List.mem_cons.mp hp with rfl | hmem
            · simp at hgt
            · exact ih_r.2.2.2 p hmem hgt
        · contradiction
      · have hmf : (eu == uIdx && ev == vIdx) = false := Bool.eq_false_iff.mpr hmatch
        simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hrow
        split at hrow
        · rename_i hneq
          have hfalse : mqNormSq1Eq d denomSq uPt vPt = false := by
            revert hneq; cases mqNormSq1Eq d denomSq uPt vPt <;> simp
          have hge' : pairGe uIdx (vIdx + 1) (eu, ev) = true := by
            simp only [pairGe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hge ⊢
            rcases hge with h1 | ⟨h1, h2⟩
            · left; exact h1
            · right; refine ⟨h1, ?_⟩
              by_cases hveq : ev = vIdx
              · exfalso; apply hmatch; simp [h1, hveq]
              · omega
          have hsorted_full : isStrictlySortedEdges n uIdx (vIdx + 1) ((eu, ev) :: tl) = true := by
            simp [isStrictlySortedEdges, heu_ev, hev_n, hge', htl]
          have ih_r := ih (vIdx + 1) ((eu, ev) :: tl) (by omega) hsorted_full hrow
          refine ⟨ih_r.1, ?_, fun p hp => ih_r.2.2.1 p hp, fun p hp hgt => ih_r.2.2.2 p hp hgt⟩
          intro k hk
          cases k with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            have hnotin_es : (uIdx, vIdx) ∉ ((eu, ev) :: tl) := by
              intro hmem
              have hgt := (isSorted_all_ge hsorted_full (uIdx, vIdx) hmem).2.2
              simp only [pairGe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hgt
              rcases hgt with hlt | ⟨_, hle⟩ <;> omega
            exact ⟨fun h => absurd h hnotin_es, fun _ => hfalse⟩
          | succ k' =>
            have ihk := ih_r.2.1 k' (by simp at hk; omega)
            have hadd : vIdx + (k' + 1) = (vIdx + 1) + k' := by omega
            simpa [hadd] using ihk
        · contradiction

theorem checkMQPairwise1_sound {d denomSq : Int} {verts : List (List (List Int))} {edges : List (Nat × Nat)}
    (h : checkMQPairwise1 d denomSq verts edges = true) :
    (∀ p ∈ edges, p.1 < p.2 ∧ p.2 < verts.length ∧ mqNormSq1Eq d denomSq verts[p.1]! verts[p.2]! = true) ∧
    (∀ i j, i < j → j < verts.length → (i, j) ∉ edges → mqNormSq1Eq d denomSq verts[i]! verts[j]! = false) := by
  simp only [checkMQPairwise1, Bool.and_eq_true] at h
  obtain ⟨hs, hrows⟩ := h
  have hmem_all := isSorted_all_ge hs
  suffices H : ∀ (u0 : Nat) (us : List (List (List Int))) (es : List (Nat × Nat)),
      u0 + us.length = verts.length →
      (∀ k (hk : k < us.length), us[k] = verts[u0 + k]!) →
      isStrictlySortedEdges verts.length u0 (u0 + 1) es = true →
      checkMQRows1 d denomSq u0 us es = true →
      (∀ (k l : Nat), k < l → l < us.length →
        ((u0 + k, u0 + l) ∈ es → mqNormSq1Eq d denomSq verts[u0 + k]! verts[u0 + l]! = true) ∧
        ((u0 + k, u0 + l) ∉ es → mqNormSq1Eq d denomSq verts[u0 + k]! verts[u0 + l]! = false)) by
    have hfin := H 0 verts edges (by simp) (fun k hk => by simp [getElem!_pos, hk]) hs hrows
    simp only [Nat.zero_add] at hfin
    constructor
    · intro p hp
      rcases p with ⟨i, j⟩
      have hbd := hmem_all (i, j) hp
      have hpair := hfin i j hbd.1 hbd.2.1
      exact ⟨hbd.1, hbd.2.1, hpair.1 hp⟩
    · intro i j hij hj hnotin
      exact (hfin i j hij hj).2 hnotin
  intro u0 us es hlen hidx hsu hchk
  induction us generalizing u0 es with
  | nil => intro k l hkl hl; cases hl
  | cons uPt us ih =>
    simp only [List.length_cons] at hlen
    simp only [checkMQRows1] at hchk
    cases hrow : checkMQRow1 d denomSq u0 uPt (u0 + 1) us es with
    | none => rw [hrow] at hchk; contradiction
    | some es' =>
      rw [hrow] at hchk
      have hr := checkMQRow1_sound d denomSq u0 uPt verts.length (u0 + 1) us es es' (by omega) hsu hrow
      have hsu' : isStrictlySortedEdges verts.length (u0 + 1) (u0 + 2) es' = true := by
        clear hchk ih hrow hidx
        induction es' with
        | nil => rfl
        | cons hd tl ihs =>
          rcases hd with ⟨a, b⟩
          have hs1 := hr.1
          simp only [isStrictlySortedEdges, Bool.and_eq_true, decide_eq_true_eq] at hs1 ⊢
          obtain ⟨⟨⟨hab, hbn⟩, hge⟩, htl⟩ := hs1
          refine ⟨⟨⟨hab, hbn⟩, ?_⟩, htl⟩
          simp only [pairGe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hge ⊢
          rcases hge with h1 | ⟨rfl, h2⟩
          · by_cases ha1 : a = u0 + 1
            · right; exact ⟨ha1, by omega⟩
            · left; omega
          · omega
      have hidx' : ∀ k (hk : k < us.length), us[k] = verts[(u0 + 1) + k]! := by
        intro k hk
        have heq := hidx (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at heq
        rwa [show u0 + (k + 1) = (u0 + 1) + k by omega] at heq
      have ih_r := ih (u0 + 1) es' (by omega) hidx' hsu' hchk
      intro k l hkl hl
      cases k with
      | zero =>
        cases l with
        | zero => omega
        | succ l' =>
          have hlk : l' < us.length := by simp at hl; omega
          have hrow_kl := hr.2.1 l' hlk
          have hadd : u0 + (l' + 1) = (u0 + 1) + l' := by omega
          have hu : uPt = verts[u0 + 0]! := hidx 0 (by simp)
          have hv : us[l'] = verts[u0 + (l' + 1)]! := by
            have := hidx' l' hlk
            rwa [← hadd] at this
          rw [← hu, ← hv]
          simp only [Nat.add_zero]
          rw [← hadd] at hrow_kl
          exact hrow_kl
      | succ k' =>
        cases l with
        | zero => omega
        | succ l' =>
          have hkk : k' < l' := by omega
          have hll : l' < us.length := by simp at hl; omega
          have hadd1 : u0 + (k' + 1) = (u0 + 1) + k' := by omega
          have hadd2 : u0 + (l' + 1) = (u0 + 1) + l' := by omega
          have ih_kl := ih_r k' l' hkk hll
          rw [hadd1, hadd2]
          have hnotin_diff : ((u0 + 1 + k', u0 + 1 + l') ∈ es) ↔ ((u0 + 1 + k', u0 + 1 + l') ∈ es') := by
            constructor
            · intro hmem
              exact hr.2.2.2 _ hmem (by simp; omega)
            · exact hr.2.2.1 _
          exact ⟨fun hm => ih_kl.1 (hnotin_diff.mp hm), fun hn => ih_kl.2 (fun hm => hn (hnotin_diff.mpr hm))⟩

-- 2. Verified K4-free checker via forward-adjacency list witness

def flattenAdj (u : Nat) : List (List Nat) → List (Nat × Nat)
  | [] => []
  | vs :: rest => (vs.map (u, ·)) ++ flattenAdj (u + 1) rest

theorem flattenAdj_mem (u0 : Nat) (adj : List (List Nat)) (a b : Nat) :
    (a, b) ∈ flattenAdj u0 adj ↔ ∃ (k : Nat) (hk : k < adj.length), a = u0 + k ∧ b ∈ adj[k] := by
  induction adj generalizing u0 with
  | nil => simp [flattenAdj]
  | cons vs rest ih =>
    simp only [flattenAdj, List.mem_append, List.mem_map]
    constructor
    · intro h
      rcases h with ⟨v, hv, heq⟩ | hr
      · injection heq with ha hb
        subst ha hb
        exact ⟨0, by simp, rfl, by simpa using hv⟩
      · obtain ⟨k, hk, ha, hb⟩ := (ih (u0 + 1)).mp hr
        exact ⟨k + 1, by simp; omega, by omega, by simpa using hb⟩
    · intro ⟨k, hk, ha, hb⟩
      cases k with
      | zero =>
        left
        refine ⟨b, by simpa using hb, Prod.ext ha.symm rfl⟩
      | succ k' =>
        right
        apply (ih (u0 + 1)).mpr
        exact ⟨k', by simp at hk; omega, by omega, by simpa using hb⟩

def checkK4Free (n : Nat) (edges : List (Nat × Nat)) (adj : Array (List Nat)) : Bool :=
  (adj.size == n) &&
  (flattenAdj 0 adj.toList == edges) &&
  (List.range n).all fun a =>
    let adjA := adj[a]!
    adjA.all fun b =>
      b < n && adjA.all fun c =>
        if b < c && adj[b]!.contains c then
          let adjB := adj[b]!
          let adjC := adj[c]!
          adjC.all fun d => !(adjA.contains d && adjB.contains d)
        else true

theorem checkK4Free_sound {n : Nat} {edges : List (Nat × Nat)} {adj : Array (List Nat)}
    (h : checkK4Free n edges adj = true) :
    ∀ a b c d, a < b → b < c → c < d → a < n →
      (a, b) ∈ edges → (a, c) ∈ edges → (a, d) ∈ edges →
      (b, c) ∈ edges → (b, d) ∈ edges → (c, d) ∈ edges → False := by
  simp only [checkK4Free, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hsz, hflat⟩, hall⟩ := h
  intro a b c d hab hbc hcd ha habE hacE hadE hbcE hbdE hcdE
  have mem_adj : ∀ u v, (u, v) ∈ edges → ∃ (hu : u < n), v ∈ adj[u]! := by
    intro u v huv
    rw [← hflat] at huv
    obtain ⟨k, hk, rfl, hv⟩ := (flattenAdj_mem 0 adj.toList u v).mp huv
    simp only [Nat.zero_add]
    have hkn : k < n := by rw [← hsz]; simpa using hk
    refine ⟨hkn, ?_⟩
    have hkarr : k < adj.size := hsz ▸ hkn
    simpa [Array.getElem_toList, getElem!_pos, hkarr] using hv
  obtain ⟨han, hbA⟩ := mem_adj a b habE
  obtain ⟨_, hcA⟩ := mem_adj a c hacE
  obtain ⟨_, hdA⟩ := mem_adj a d hadE
  obtain ⟨hbn, hcB⟩ := mem_adj b c hbcE
  obtain ⟨_, hdB⟩ := mem_adj b d hbdE
  obtain ⟨hcn, hdC⟩ := mem_adj c d hcdE
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hall
  have h1 := ((hall a han b hbA).2 c hcA)
  have hcond : b < c ∧ adj[b]!.contains c = true := ⟨hbc, List.contains_iff_mem.mpr hcB⟩
  simp only [hcond, and_self, ite_true, List.all_eq_true] at h1
  have hbad := h1 d hdC
  have haD : adj[a]!.contains d = true := List.contains_iff_mem.mpr hdA
  have hbD : adj[b]!.contains d = true := List.contains_iff_mem.mpr hdB
  simp only [haD, hbD, Bool.and_true, Bool.not_true] at hbad
  exact Bool.false_ne_true hbad

-- 3. Generic pairwise checker & 2-generator Q(sqrt(d1), sqrt(d2)) specialization

def mqNormSq2Loop (d1 d2 : Int) : List (List Int) → List (List Int) → Int → Int → Int → Int → (Int × Int × Int × Int)
  | [u0, u1, u2, u3] :: us, [v0, v1, v2, v3] :: vs, s0, s1, s2, s3 =>
    let a := u0 - v0
    let b := u1 - v1
    let c := u2 - v2
    let d := u3 - v3
    mqNormSq2Loop d1 d2 us vs
      (s0 + a * a + d1 * b * b + d2 * c * c + d1 * d2 * d * d)
      (s1 + 2 * (a * b + d2 * c * d))
      (s2 + 2 * (a * c + d1 * b * d))
      (s3 + 2 * (a * d + b * c))
  | _, _, s0, s1, s2, s3 => (s0, s1, s2, s3)

def mqNormSq2Eq (d1 d2 denomSq : Int) (u v : List (List Int)) : Bool :=
  let (s0, s1, s2, s3) := mqNormSq2Loop d1 d2 u v 0 0 0 0
  s0 == denomSq && s1 == 0 && s2 == 0 && s3 == 0

def checkPairRowPred (pred : List (List Int) → List (List Int) → Bool) (uIdx : Nat) (uPt : List (List Int)) :
    Nat → List (List (List Int)) → List (Nat × Nat) → Option (List (Nat × Nat))
  | _, [], es => some es
  | vIdx, vPt :: vs, es =>
    let eq := pred uPt vPt
    match es with
    | (eu, ev) :: es' =>
      if eu == uIdx && ev == vIdx then
        if eq then checkPairRowPred pred uIdx uPt (vIdx + 1) vs es' else none
      else
        if !eq then checkPairRowPred pred uIdx uPt (vIdx + 1) vs es else none
    | [] =>
      if !eq then checkPairRowPred pred uIdx uPt (vIdx + 1) vs [] else none

def checkPairRowsPred (pred : List (List Int) → List (List Int) → Bool) :
    Nat → List (List (List Int)) → List (Nat × Nat) → Bool
  | _, [], es => es.isEmpty
  | uIdx, uPt :: us, es =>
    match checkPairRowPred pred uIdx uPt (uIdx + 1) us es with
    | none => false
    | some es' => checkPairRowsPred pred (uIdx + 1) us es'

def checkPairwisePred (pred : List (List Int) → List (List Int) → Bool)
    (verts : List (List (List Int))) (edges : List (Nat × Nat)) : Bool :=
  isStrictlySortedEdges verts.length 0 1 edges && checkPairRowsPred pred 0 verts edges

private theorem checkPairRowPred_sound (pred : List (List Int) → List (List Int) → Bool)
    (uIdx : Nat) (uPt : List (List Int)) (n : Nat) :
    ∀ (vIdx : Nat) (vs : List (List (List Int))) (es es' : List (Nat × Nat)),
      vIdx + vs.length = n →
      isStrictlySortedEdges n uIdx vIdx es = true →
      checkPairRowPred pred uIdx uPt vIdx vs es = some es' →
      isStrictlySortedEdges n uIdx n es' = true ∧
      (∀ (k : Nat) (hk : k < vs.length),
        let j := vIdx + k
        ((uIdx, j) ∈ es → pred uPt vs[k] = true) ∧
        ((uIdx, j) ∉ es → pred uPt vs[k] = false)) ∧
      (∀ p ∈ es', p ∈ es) ∧
      (∀ p ∈ es, p.1 > uIdx → p ∈ es') := by
  intro vIdx vs es es' hlen hs hrow
  induction vs generalizing vIdx es with
  | nil =>
    simp only [checkPairRowPred] at hrow
    injection hrow with heq
    subst heq
    simp only [List.length_nil, Nat.add_zero] at hlen
    subst hlen
    refine ⟨hs, fun k hk => absurd hk (by simp), fun p hp => hp, fun p hp _ => hp⟩
  | cons vPt vs ih =>
    simp only [List.length_cons] at hlen
    cases es with
    | nil =>
      simp only [checkPairRowPred] at hrow
      split at hrow
      · rename_i hneq
        have hfalse : pred uPt vPt = false := by
          revert hneq; cases pred uPt vPt <;> simp
        have ih_r := ih (vIdx + 1) [] (by omega) rfl hrow
        refine ⟨ih_r.1, ?_, fun p hp => ih_r.2.2.1 p hp, fun p hp => by cases hp⟩
        intro k hk
        cases k with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          refine ⟨fun h => by simp at h, fun _ => hfalse⟩
        | succ k' =>
          have ihk := ih_r.2.1 k' (by simp at hk; omega)
          have hadd : vIdx + (k' + 1) = (vIdx + 1) + k' := by omega
          simpa [hadd] using ihk
      · contradiction
    | cons hd tl =>
      rcases hd with ⟨eu, ev⟩
      simp only [checkPairRowPred] at hrow
      simp only [isStrictlySortedEdges, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨heu_ev, hev_n⟩, hge⟩, htl⟩ := hs
      by_cases hmatch : (eu == uIdx && ev == vIdx) = true
      · simp only [hmatch, ↓reduceIte] at hrow
        have heu : eu = uIdx := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hmatch).1
        have hev : ev = vIdx := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hmatch).2
        subst eu ev
        split at hrow
        · rename_i heq
          have ih_r := ih (vIdx + 1) tl (by omega) htl hrow
          refine ⟨ih_r.1, ?_, fun p hp => List.Mem.tail _ (ih_r.2.2.1 p hp), fun p hp hgt => ?_⟩
          · intro k hk
            cases k with
            | zero =>
              simp only [Nat.add_zero, List.getElem_cons_zero]
              exact ⟨fun _ => heq, fun h => absurd (List.Mem.head _) h⟩
            | succ k' =>
              have ihk := ih_r.2.1 k' (by simp at hk; omega)
              have hadd : vIdx + (k' + 1) = (vIdx + 1) + k' := by omega
              rw [hadd]
              have hne : (uIdx, vIdx + 1 + k') ≠ (uIdx, vIdx) := by intro h; injection h with _ h2; omega
              simpa [List.mem_cons, hne] using ihk
          · rcases List.mem_cons.mp hp with rfl | hmem
            · simp at hgt
            · exact ih_r.2.2.2 p hmem hgt
        · contradiction
      · have hmf : (eu == uIdx && ev == vIdx) = false := Bool.eq_false_iff.mpr hmatch
        simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hrow
        split at hrow
        · rename_i hneq
          have hfalse : pred uPt vPt = false := by
            revert hneq; cases pred uPt vPt <;> simp
          have hge' : pairGe uIdx (vIdx + 1) (eu, ev) = true := by
            simp only [pairGe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hge ⊢
            rcases hge with h1 | ⟨h1, h2⟩
            · left; exact h1
            · right; refine ⟨h1, ?_⟩
              by_cases hveq : ev = vIdx
              · exfalso; apply hmatch; simp [h1, hveq]
              · omega
          have hsorted_full : isStrictlySortedEdges n uIdx (vIdx + 1) ((eu, ev) :: tl) = true := by
            simp [isStrictlySortedEdges, heu_ev, hev_n, hge', htl]
          have ih_r := ih (vIdx + 1) ((eu, ev) :: tl) (by omega) hsorted_full hrow
          refine ⟨ih_r.1, ?_, fun p hp => ih_r.2.2.1 p hp, fun p hp hgt => ih_r.2.2.2 p hp hgt⟩
          intro k hk
          cases k with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            have hnotin_es : (uIdx, vIdx) ∉ ((eu, ev) :: tl) := by
              intro hmem
              have hgt := (isSorted_all_ge hsorted_full (uIdx, vIdx) hmem).2.2
              simp only [pairGe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hgt
              rcases hgt with hlt | ⟨_, hle⟩ <;> omega
            exact ⟨fun h => absurd h hnotin_es, fun _ => hfalse⟩
          | succ k' =>
            have ihk := ih_r.2.1 k' (by simp at hk; omega)
            have hadd : vIdx + (k' + 1) = (vIdx + 1) + k' := by omega
            simpa [hadd] using ihk
        · contradiction

theorem checkPairwisePred_sound {pred : List (List Int) → List (List Int) → Bool}
    {verts : List (List (List Int))} {edges : List (Nat × Nat)}
    (h : checkPairwisePred pred verts edges = true) :
    (∀ p ∈ edges, p.1 < p.2 ∧ p.2 < verts.length ∧ pred verts[p.1]! verts[p.2]! = true) ∧
    (∀ i j, i < j → j < verts.length → (i, j) ∉ edges → pred verts[i]! verts[j]! = false) := by
  simp only [checkPairwisePred, Bool.and_eq_true] at h
  obtain ⟨hs, hrows⟩ := h
  have hmem_all := isSorted_all_ge hs
  suffices H : ∀ (u0 : Nat) (us : List (List (List Int))) (es : List (Nat × Nat)),
      u0 + us.length = verts.length →
      (∀ k (hk : k < us.length), us[k] = verts[u0 + k]!) →
      isStrictlySortedEdges verts.length u0 (u0 + 1) es = true →
      checkPairRowsPred pred u0 us es = true →
      (∀ (k l : Nat), k < l → l < us.length →
        ((u0 + k, u0 + l) ∈ es → pred verts[u0 + k]! verts[u0 + l]! = true) ∧
        ((u0 + k, u0 + l) ∉ es → pred verts[u0 + k]! verts[u0 + l]! = false)) by
    have hfin := H 0 verts edges (by simp) (fun k hk => by simp [getElem!_pos, hk]) hs hrows
    simp only [Nat.zero_add] at hfin
    constructor
    · intro p hp
      rcases p with ⟨i, j⟩
      have hbd := hmem_all (i, j) hp
      have hpair := hfin i j hbd.1 hbd.2.1
      exact ⟨hbd.1, hbd.2.1, hpair.1 hp⟩
    · intro i j hij hj hnotin
      exact (hfin i j hij hj).2 hnotin
  intro u0 us es hlen hidx hsu hchk
  induction us generalizing u0 es with
  | nil => intro k l hkl hl; cases hl
  | cons uPt us ih =>
    simp only [List.length_cons] at hlen
    simp only [checkPairRowsPred] at hchk
    cases hrow : checkPairRowPred pred u0 uPt (u0 + 1) us es with
    | none => rw [hrow] at hchk; contradiction
    | some es' =>
      rw [hrow] at hchk
      have hr := checkPairRowPred_sound pred u0 uPt verts.length (u0 + 1) us es es' (by omega) hsu hrow
      have hsu' : isStrictlySortedEdges verts.length (u0 + 1) (u0 + 2) es' = true := by
        clear hchk ih hrow hidx
        induction es' with
        | nil => rfl
        | cons hd tl ihs =>
          rcases hd with ⟨a, b⟩
          have hs1 := hr.1
          simp only [isStrictlySortedEdges, Bool.and_eq_true, decide_eq_true_eq] at hs1 ⊢
          obtain ⟨⟨⟨hab, hbn⟩, hge⟩, htl⟩ := hs1
          refine ⟨⟨⟨hab, hbn⟩, ?_⟩, htl⟩
          simp only [pairGe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hge ⊢
          rcases hge with h1 | ⟨rfl, h2⟩
          · by_cases ha1 : a = u0 + 1
            · right; exact ⟨ha1, by omega⟩
            · left; omega
          · omega
      have hidx' : ∀ k (hk : k < us.length), us[k] = verts[(u0 + 1) + k]! := by
        intro k hk
        have heq := hidx (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at heq
        rwa [show u0 + (k + 1) = (u0 + 1) + k by omega] at heq
      have ih_r := ih (u0 + 1) es' (by omega) hidx' hsu' hchk
      intro k l hkl hl
      cases k with
      | zero =>
        cases l with
        | zero => omega
        | succ l' =>
          have hlk : l' < us.length := by simp at hl; omega
          have hrow_kl := hr.2.1 l' hlk
          have hadd : u0 + (l' + 1) = (u0 + 1) + l' := by omega
          have hu : uPt = verts[u0 + 0]! := hidx 0 (by simp)
          have hv : us[l'] = verts[u0 + (l' + 1)]! := by
            have := hidx' l' hlk
            rwa [← hadd] at this
          rw [← hu, ← hv]
          simp only [Nat.add_zero]
          rw [← hadd] at hrow_kl
          exact hrow_kl
      | succ k' =>
        cases l with
        | zero => omega
        | succ l' =>
          have hkk : k' < l' := by omega
          have hll : l' < us.length := by simp at hl; omega
          have hadd1 : u0 + (k' + 1) = (u0 + 1) + k' := by omega
          have hadd2 : u0 + (l' + 1) = (u0 + 1) + l' := by omega
          have ih_kl := ih_r k' l' hkk hll
          rw [hadd1, hadd2]
          have hnotin_diff : ((u0 + 1 + k', u0 + 1 + l') ∈ es) ↔ ((u0 + 1 + k', u0 + 1 + l') ∈ es') := by
            constructor
            · intro hmem
              exact hr.2.2.2 _ hmem (by simp; omega)
            · exact hr.2.2.1 _
          exact ⟨fun hm => ih_kl.1 (hnotin_diff.mp hm), fun hn => ih_kl.2 (fun hm => hn (hnotin_diff.mpr hm))⟩

theorem checkMQPairwise2_sound {d1 d2 denomSq : Int} {verts : List (List (List Int))} {edges : List (Nat × Nat)}
    (h : checkPairwisePred (mqNormSq2Eq d1 d2 denomSq) verts edges = true) :
    (∀ p ∈ edges, p.1 < p.2 ∧ p.2 < verts.length ∧ mqNormSq2Eq d1 d2 denomSq verts[p.1]! verts[p.2]! = true) ∧
    (∀ i j, i < j → j < verts.length → (i, j) ∉ edges → mqNormSq2Eq d1 d2 denomSq verts[i]! verts[j]! = false) :=
  checkPairwisePred_sound h

end HNCert
