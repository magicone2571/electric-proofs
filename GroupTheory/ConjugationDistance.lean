import Mathlib.Data.Fintype.Fin
import TwoEvent
import Bluepug.Moves
import Mathlib.Tactic.FinCases

/-! Exact generator-conjugation distance between two conjugate words. -/
namespace ConjugationDistance

open FreeGroup

-- ============================================================================
-- Section 1: Fine–Wilf Periodicity, List Commutation & Computable Primitive Root
-- ============================================================================

def repWord {α : Type*} : ℕ → List α → List α
  | 0, _ => []
  | n + 1, w => w ++ repWord n w

@[simp] theorem repWord_zero {α : Type*} (w : List α) : repWord 0 w = [] := rfl
@[simp] theorem repWord_one {α : Type*} (w : List α) : repWord 1 w = w := List.append_nil w

theorem repWord_succ_right {α : Type*} (n : ℕ) (w : List α) :
    repWord (n + 1) w = repWord n w ++ w := by
  induction n with
  | zero => simp [repWord]
  | succ m ih =>
      simp only [repWord, List.append_assoc]
      rw [← ih]
      rfl

theorem repWord_add {α : Type*} (m n : ℕ) (w : List α) :
    repWord (m + n) w = repWord m w ++ repWord n w := by
  induction m with
  | zero => simp
  | succ k ih => simp [Nat.succ_add, repWord, ih, List.append_assoc]

theorem repWord_comm {α : Type*} (m n : ℕ) (w : List α) :
    repWord m w ++ repWord n w = repWord n w ++ repWord m w := by
  rw [← repWord_add, ← repWord_add, Nat.add_comm]

theorem repWord_mul {α : Type*} (m n : ℕ) (w : List α) :
    repWord (m * n) w = repWord m (repWord n w) := by
  induction m with
  | zero => simp [repWord]
  | succ k ih => rw [Nat.succ_mul, Nat.add_comm _ n, repWord_add, repWord, ih]

@[simp] theorem repWord_length {α : Type*} (n : ℕ) (w : List α) :
    (repWord n w).length = n * w.length := by
  induction n with
  | zero => simp
  | succ k ih => simp [repWord, ih, Nat.succ_mul, Nat.add_comm]

theorem repWord_take_first {α : Type*} {k : ℕ} (hk : 1 ≤ k) (w : List α) :
    (repWord k w).take w.length = w := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 1 + m := ⟨k - 1, by omega⟩
  rw [Nat.one_add, repWord, List.take_left]

theorem invRev_repWord (n : ℕ) (w : TwoEvent.Word) :
    invRev (repWord n w) = repWord n (invRev w) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [repWord, invRev_append, ih, ← repWord_succ_right]

theorem list_comm_common_root_aux {α : Type*} :
    ∀ (N : ℕ) (u v : List α), u.length + v.length ≤ N →
      u ++ v = v ++ u →
      ∃ (ρ : List α) (m n : ℕ), u = repWord m ρ ∧ v = repWord n ρ
  | 0, u, v, hN, _ => by
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu hv
      exact ⟨[], 0, 0, rfl, rfl⟩
  | _ + 1, [], v, _, _ => ⟨v, 0, 1, rfl, (repWord_one v).symm⟩
  | _ + 1, u, [], _, _ => ⟨u, 1, 0, (repWord_one u).symm, rfl⟩
  | N + 1, a :: u', b :: v', hN, huv => by
      rcases List.append_eq_append_iff.mp huv with ⟨w, hv_eq, hv_eq2⟩ | ⟨w, hu_eq, hu_eq2⟩
      · have hcomm : (a :: u') ++ w = w ++ (a :: u') := hv_eq.symm.trans hv_eq2
        have hlen : (a :: u').length + w.length ≤ N := by
          have hvlen := congrArg List.length hv_eq
          simp only [List.length_cons, List.length_append] at hvlen hN ⊢
          omega
        obtain ⟨ρ, m, k, huR, hwR⟩ := list_comm_common_root_aux N (a :: u') w hlen hcomm
        refine ⟨ρ, m, m + k, huR, ?_⟩
        rw [hv_eq, huR, hwR, ← repWord_add]
      · have hcomm : w ++ (b :: v') = (b :: v') ++ w := hu_eq2.symm.trans hu_eq
        have hlen : w.length + (b :: v').length ≤ N := by
          have hulen := congrArg List.length hu_eq
          simp only [List.length_cons, List.length_append] at hulen hN ⊢
          omega
        obtain ⟨ρ, k, n, hwR, hvR⟩ := list_comm_common_root_aux N w (b :: v') hlen hcomm
        refine ⟨ρ, n + k, n, ?_, hvR⟩
        rw [hu_eq, hvR, hwR, ← repWord_add]

theorem list_comm_common_root {α : Type*} {u v : List α} (h : u ++ v = v ++ u) :
    ∃ (ρ : List α) (m n : ℕ), u = repWord m ρ ∧ v = repWord n ρ :=
  list_comm_common_root_aux (u.length + v.length) u v le_rfl h

def HasPeriod {α : Type*} (d : ℕ) (L : List α) : Prop :=
  ∀ i (hi : i + d < L.length), L[i]'(by omega) = L[i + d]'hi

theorem hasPeriod_repWord {α : Type*} (n : ℕ) (w : List α) :
    HasPeriod w.length (repWord n w) := by
  induction n with
  | zero => intro i hi; simp at hi
  | succ k ih =>
      intro i hi
      rcases k with _ | k'
      · exfalso; simp [repWord] at hi
      · simp only [repWord, List.length_append, repWord_length] at hi ⊢
        by_cases hlt : i < w.length
        · have h1 : (w ++ (w ++ repWord k' w))[i]'(by simp [repWord_length]; omega) = w[i]'hlt :=
            List.getElem_append_left hlt
          have hge : w.length ≤ i + w.length := Nat.le_add_left w.length i
          have h2 : (w ++ (w ++ repWord k' w))[i + w.length]'(by simp [repWord_length]; omega) =
              (w ++ repWord k' w)[i]'(by simp [repWord_length]; omega) := by
            simp [List.getElem_append_right (as := w) (bs := w ++ repWord k' w) hge]
          have h3 : (w ++ repWord k' w)[i]'(by simp [repWord_length]; omega) = w[i]'hlt :=
            List.getElem_append_left hlt
          exact h1.trans (h2.trans h3).symm
        · have hge : w.length ≤ i := Nat.le_of_not_lt hlt
          have h1 : (w ++ (w ++ repWord k' w))[i]'(by simp [repWord_length]; omega) =
              (w ++ repWord k' w)[i - w.length]'(by simp [repWord_length]; omega) :=
            List.getElem_append_right hge
          have hge2 : w.length ≤ i + w.length := Nat.le_add_left w.length i
          have h2 : (w ++ (w ++ repWord k' w))[i + w.length]'(by simp [repWord_length]; omega) =
              (w ++ repWord k' w)[i - w.length + w.length]'(by simp [repWord_length]; omega) := by
            have heq : i + w.length - w.length = i - w.length + w.length := by omega
            simp [heq, List.getElem_append_right (as := w) (bs := w ++ repWord k' w) hge2]
          have h3 := ih (i - w.length) (by rw [repWord_length, Nat.add_mul, Nat.one_mul]; omega)
          exact h1.trans (h3.trans h2.symm)

theorem hasPeriod_sub {α : Type*} {a b : ℕ} {L : List α}
    (_hb : 0 < b) (hba : b < a) (hlen : a + b ≤ L.length)
    (ha : HasPeriod a L) (hpb : HasPeriod b L) :
    HasPeriod (a - b) L := by
  intro i hi
  by_cases hia : i + a < L.length
  · have h1 := ha i hia
    have h2 := hpb (i + (a - b)) (by omega)
    have idx_eq : i + (a - b) + b = i + a := by omega
    have e2 : L[i + (a - b)]'hi = L[i + a]'hia := by simpa [idx_eq] using h2
    exact h1.trans e2.symm
  · have hib : b ≤ i := by omega
    have h1 := hpb (i - b) (by omega)
    have h2 := ha (i - b) (by omega)
    have idx1 : i - b + b = i := by omega
    have idx2 : i - b + a = i + (a - b) := by omega
    have e1 : L[i - b]'(by omega) = L[i]'(by omega) := by simpa [idx1] using h1
    have e2 : L[i - b]'(by omega) = L[i + (a - b)]'hi := by simpa [idx2] using h2
    exact e1.symm.trans e2

theorem hasPeriod_gcd_aux {α : Type*} (L : List α) :
    ∀ (S a b : ℕ), a + b ≤ S → 0 < a → 0 < b → a + b ≤ L.length →
      HasPeriod a L → HasPeriod b L → HasPeriod (Nat.gcd a b) L
  | 0, a, _, hS, ha0, _, _, _, _ => by omega
  | S + 1, a, b, hS, ha0, hb0, hlen, ha, hb => by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have hsub := hasPeriod_sub ha0 hlt (by omega) hb ha
        have hgcd : Nat.gcd a b = Nat.gcd a (b - a) := by
          conv_lhs => rw [show b = (b - a) + a by omega, Nat.gcd_add_self_right]
        rw [hgcd]
        exact hasPeriod_gcd_aux L S a (b - a) (by omega) ha0 (by omega) (by omega) ha hsub
      · simpa [Nat.gcd_self] using ha
      · have hsub := hasPeriod_sub hb0 hgt hlen ha hb
        have hgcd : Nat.gcd a b = Nat.gcd (a - b) b := by
          conv_lhs => rw [Nat.gcd_comm, show a = (a - b) + b by omega, Nat.gcd_add_self_right,
            Nat.gcd_comm]
        rw [hgcd]
        exact hasPeriod_gcd_aux L S (a - b) b (by omega) (by omega) hb0 (by omega) hsub hb

theorem hasPeriod_take {α : Type*} {d : ℕ} {L : List α} (h : HasPeriod d L) (n : ℕ) :
    HasPeriod d (L.take n) := by
  intro i hi
  have hlt : (L.take n).length ≤ L.length := by rw [List.length_take]; omega
  have hn : i + d < L.length := lt_of_lt_of_le hi hlt
  simp only [List.getElem_take]
  exact h i hn

theorem eq_repWord_take_of_hasPeriod {α : Type*} {d : ℕ} (hd : 0 < d) :
    ∀ (k : ℕ) (L : List α), L.length = k * d → HasPeriod d L → L = repWord k (L.take d)
  | 0, L, hlen, _ => List.eq_nil_of_length_eq_zero (by simpa using hlen)
  | 1, L, hlen, _ => by simp [repWord, hlen]
  | k + 2, L, hlen, hp => by
      have hd_le : d ≤ L.length := by
        have : 1 * d ≤ (k + 2) * d := Nat.mul_le_mul_right d (by omega)
        omega
      let p := L.take d
      let rest := L.drop d
      have hsplit : L = p ++ rest := (List.take_append_drop d L).symm
      have hrest_len : rest.length = (k + 1) * d := by
        have hdrop : rest.length = L.length - d := List.length_drop
        rw [hdrop, hlen, show (k + 2) * d = (k + 1) * d + d by ring, Nat.add_sub_cancel]
      have hrest_per : HasPeriod d rest := by
        intro i hi
        simp only [rest, List.getElem_drop]
        have hiL : d + i + d < L.length := by
          have : L.length = (k + 1) * d + d := by rw [hlen]; ring
          omega
        simpa [Nat.add_assoc] using hp (d + i) hiL
      have htake_eq : rest.take d = p := by
        have hd_rest : d ≤ rest.length := by
          have : 1 * d ≤ (k + 1) * d := Nat.mul_le_mul_right d (by omega)
          omega
        apply List.ext_getElem
        · rw [List.length_take_of_le hd_rest, List.length_take_of_le hd_le]
        · intro i hi1 hi2
          have hid : i < d := by rw [List.length_take_of_le hd_le] at hi2; exact hi2
          simp only [rest, p, List.getElem_take, List.getElem_drop]
          have hpi := hp i (by
            have : 2 * d ≤ (k + 2) * d := Nat.mul_le_mul_right d (by omega)
            omega)
          simpa [Nat.add_comm] using hpi.symm
      have ih := eq_repWord_take_of_hasPeriod hd (k + 1) rest hrest_len hrest_per
      rw [htake_eq] at ih
      conv_lhs => rw [hsplit, ih]
      rfl

def findRootAux (c : TwoEvent.Word) : ℕ → ℕ → TwoEvent.Word
  | 0, _ => c
  | fuel + 1, d =>
      if d ∣ c.length ∧ repWord (c.length / d) (c.take d) = c then c.take d
      else findRootAux c fuel (d + 1)

def primRoot (c : TwoEvent.Word) : TwoEvent.Word :=
  if c = [] then [] else findRootAux c c.length 1

theorem findRootAux_spec (c : TwoEvent.Word) (hc : 0 < c.length) :
    ∀ (fuel d : ℕ), 1 ≤ d → d + fuel = c.length + 1 →
      let ρ := findRootAux c fuel d
      0 < ρ.length ∧ ρ.length ∣ c.length ∧ repWord (c.length / ρ.length) ρ = c ∧
      (∀ d' : ℕ, d ≤ d' → d' ∣ c.length → repWord (c.length / d') (c.take d') = c → ρ.length ≤ d')
  | 0, d, _, hinv => by
      simp only [findRootAux]
      have hdiv : c.length ∣ c.length := Nat.dvd_refl _
      refine ⟨hc, hdiv, by simp [Nat.div_self hc], ?_⟩
      intro d' hd' hdvd _
      have hle := Nat.le_of_dvd hc hdvd
      omega
  | fuel + 1, d, hd1, hinv => by
      simp only [findRootAux]
      by_cases hcond : d ∣ c.length ∧ repWord (c.length / d) (c.take d) = c
      · rw [if_pos hcond]
        have hd_le : d ≤ c.length := Nat.le_of_dvd hc hcond.1
        have hlen_take : (c.take d).length = d := List.length_take_of_le hd_le
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [hlen_take]; exact hcond.1
        · rw [hlen_take]; exact hcond.2
        · intro d' hd' _ _; rw [hlen_take]; exact hd'
      · rw [if_neg hcond]
        have hnot_eq : d ≠ c.length := by
          intro heq
          subst heq
          exact hcond ⟨Nat.dvd_refl _, by simp [Nat.div_self hc]⟩
        have ih := findRootAux_spec c hc fuel (d + 1) (by omega) (by omega)
        refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_⟩
        intro d' hd' hdvd hrep
        rcases eq_or_lt_of_le hd' with rfl | hlt
        · exact absurd ⟨hdvd, hrep⟩ hcond
        · exact ih.2.2.2 d' (by omega) hdvd hrep

theorem primRoot_spec {c : TwoEvent.Word} (hc : c ≠ []) :
    0 < (primRoot c).length ∧
    (primRoot c).length ∣ c.length ∧
    repWord (c.length / (primRoot c).length) (primRoot c) = c ∧
    (∀ d' : ℕ, 1 ≤ d' → d' ∣ c.length → repWord (c.length / d') (c.take d') = c →
      (primRoot c).length ≤ d') := by
  have hpos : 0 < c.length := List.length_pos_iff.mpr hc
  simpa [primRoot, hc] using findRootAux_spec c hpos c.length 1 le_rfl (Nat.one_add c.length)

theorem root_eq_repWord_primRoot {c τ : TwoEvent.Word} {n : ℕ}
    (hc : c ≠ []) (hn : 1 ≤ n) (hc_eq : c = repWord n τ) :
    ∃ q : ℕ, τ = repWord q (primRoot c) := by
  obtain ⟨hρ_pos, hρ_dvd, hρ_rep, hρ_min⟩ := primRoot_spec hc
  let ρ := primRoot c
  let r := c.length / ρ.length
  have htau_pos : 0 < τ.length := by
    by_contra h0
    have ht0 : τ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ht0
    have hclen : c.length = 0 := by simp [hc_eq]
    exact hc (List.eq_nil_of_length_eq_zero hclen)
  let L := c ++ c
  have hL_ρ : L = repWord (2 * r) ρ := by
    change c ++ c = repWord (2 * r) ρ
    conv_lhs => rw [← hρ_rep]
    rw [← repWord_add, Nat.two_mul]
  have hL_τ : L = repWord (2 * n) τ := by
    change c ++ c = repWord (2 * n) τ
    rw [hc_eq, ← repWord_add, Nat.two_mul]
  have hp_ρ : HasPeriod ρ.length L := hL_ρ ▸ hasPeriod_repWord (2 * r) ρ
  have hp_τ : HasPeriod τ.length L := hL_τ ▸ hasPeriod_repWord (2 * n) τ
  have hρ_le_c : ρ.length ≤ c.length := Nat.le_of_dvd (List.length_pos_iff.mpr hc) hρ_dvd
  have hτ_le_c : τ.length ≤ c.length := by
    have hcl : c.length = n * τ.length := by rw [hc_eq, repWord_length]
    have : 1 * τ.length ≤ n * τ.length := Nat.mul_le_mul_right τ.length hn
    omega
  have hsum_le : ρ.length + τ.length ≤ L.length := by
    simp only [L, List.length_append]; omega
  let g := Nat.gcd ρ.length τ.length
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left τ.length hρ_pos
  have hp_g_L : HasPeriod g L :=
    hasPeriod_gcd_aux L (ρ.length + τ.length) ρ.length τ.length le_rfl hρ_pos htau_pos hsum_le hp_ρ hp_τ
  have hc_take : L.take c.length = c := List.take_left
  have hp_g_c : HasPeriod g c := hc_take ▸ hasPeriod_take hp_g_L c.length
  have hg_dvd_ρ : g ∣ ρ.length := Nat.gcd_dvd_left _ _
  have hg_dvd_τ : g ∣ τ.length := Nat.gcd_dvd_right _ _
  have hg_dvd_c : g ∣ c.length := dvd_trans hg_dvd_ρ hρ_dvd
  have hc_g : c = repWord (c.length / g) (c.take g) :=
    eq_repWord_take_of_hasPeriod hg_pos (c.length / g) c (Nat.div_mul_cancel hg_dvd_c).symm hp_g_c
  have hρ_le_g : ρ.length ≤ g := hρ_min g hg_pos hg_dvd_c hc_g.symm
  have hg_le_ρ : g ≤ ρ.length := Nat.le_of_dvd hρ_pos hg_dvd_ρ
  have hg_eq : g = ρ.length := le_antisymm hg_le_ρ hρ_le_g
  have hρ_dvd_τ : ρ.length ∣ τ.length := hg_eq ▸ hg_dvd_τ
  have hτ_take : c.take τ.length = τ := by
    rw [hc_eq]
    exact repWord_take_first hn τ
  have hp_ρ_c : HasPeriod ρ.length c := by simpa [hg_eq] using hp_g_c
  have hp_ρ_τ : HasPeriod ρ.length τ := hτ_take ▸ hasPeriod_take hp_ρ_c τ.length
  have hτ_rep : τ = repWord (τ.length / ρ.length) (τ.take ρ.length) :=
    eq_repWord_take_of_hasPeriod hρ_pos (τ.length / ρ.length) τ
      (Nat.div_mul_cancel hρ_dvd_τ).symm hp_ρ_τ
  have htake_ρ : τ.take ρ.length = ρ := by
    have hρ_le_τ : ρ.length ≤ τ.length := Nat.le_of_dvd htau_pos hρ_dvd_τ
    have h1 : (c.take τ.length).take ρ.length = c.take ρ.length := by
      rw [List.take_take, Nat.min_eq_left hρ_le_τ]
    rw [hτ_take] at h1
    have hr_pos : 1 ≤ r := Nat.div_pos hρ_le_c hρ_pos
    have h2 : c.take ρ.length = ρ := by
      conv_lhs => rw [← hρ_rep]
      exact repWord_take_first hr_pos ρ
    exact h1.trans h2
  rw [htake_ρ] at hτ_rep
  exact ⟨τ.length / ρ.length, hτ_rep⟩

theorem comm_eq_repWord_primRoot {w c : TwoEvent.Word} (hc : c ≠ []) (hcomm : w ++ c = c ++ w) :
    ∃ k : ℕ, w = repWord k (primRoot c) := by
  obtain ⟨τ, m, n, hw_eq, hc_eq⟩ := list_comm_common_root hcomm
  have hn : 1 ≤ n := by
    rcases n with _ | n'
    · exfalso; simp [repWord] at hc_eq; exact hc hc_eq
    · omega
  obtain ⟨q, hτ⟩ := root_eq_repWord_primRoot hc hn hc_eq
  refine ⟨m * q, ?_⟩
  rw [hw_eq, hτ, ← repWord_mul]

theorem comm_invRev_eq_repWord_primRoot {w c : TwoEvent.Word} (hc : c ≠ [])
    (hcomm : w ++ invRev c = invRev c ++ w) :
    ∃ k : ℕ, w = repWord k (invRev (primRoot c)) := by
  have hcomm' : invRev w ++ c = c ++ invRev w := by
    have h := congrArg invRev hcomm
    simpa [invRev_append, invRev_invRev] using h.symm
  obtain ⟨k, hk⟩ := comm_eq_repWord_primRoot hc hcomm'
  refine ⟨k, ?_⟩
  have h2 := congrArg invRev hk
  simpa [invRev_invRev, invRev_repWord] using h2

-- ============================================================================
-- Section 2: Centralizer of Cyclically Reduced Words in FreeGroup (Fin 2)
-- ============================================================================

theorem mk_repWord (n : ℕ) (w : TwoEvent.Word) :
    (mk (repWord n w) : TwoEvent.F) = (mk w) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [repWord, TwoEvent.mk_append, ih, pow_succ']

theorem isCyclicallyReduced_of_repWord {ρ : TwoEvent.Word} {r : ℕ}
    (hr : 1 ≤ r) (hcr : IsCyclicallyReduced (repWord r ρ)) :
    IsCyclicallyReduced ρ := by
  by_cases hnil : ρ = []
  · subst hnil; exact IsCyclicallyReduced.nil
  · rcases r with _ | _ | m
    · omega
    · simpa [repWord] using hcr
    · rw [TwoEvent.cr_iff_rr]
      have hred := hcr.isReduced
      simp only [repWord] at hred
      exact hred.infix ⟨[], repWord m ρ, by simp [List.append_assoc]⟩

theorem isCyclicallyReduced_primRoot {c : TwoEvent.Word} (hc : c ≠ [])
    (hcr : IsCyclicallyReduced c) :
    IsCyclicallyReduced (primRoot c) := by
  obtain ⟨hpos, hdvd, hrep, _⟩ := primRoot_spec hc
  have hr : 1 ≤ c.length / (primRoot c).length :=
    Nat.div_pos (Nat.le_of_dvd (List.length_pos_iff.mpr hc) hdvd) hpos
  exact isCyclicallyReduced_of_repWord hr (hrep.symm ▸ hcr)

theorem isReduced_repWord {ρ : TwoEvent.Word} (hcr : IsCyclicallyReduced ρ) :
    ∀ n : ℕ, FreeGroup.IsReduced (repWord n ρ)
  | 0 => FreeGroup.IsReduced.nil
  | 1 => by simpa [repWord] using hcr.isReduced
  | n + 2 => by
      have ih := isReduced_repWord hcr (n + 1)
      rw [repWord, TwoEvent.isReduced_append]
      refine ⟨hcr.isReduced, ih, ?_⟩
      intro x hx y hy
      rcases ρ with _ | ⟨a, ρ'⟩
      · simp at hx
      · have hy' : y ∈ (a :: ρ').head? := by
          simp [repWord] at hy ⊢; exact hy
        exact (TwoEvent.isCyclicallyReduced_iff' (a :: ρ')).mp hcr |>.2 x hx y hy'

theorem toWord_zpow_cycRed {ρ : TwoEvent.Word} (hcr : IsCyclicallyReduced ρ) (k : ℤ) :
    ((mk ρ : TwoEvent.F) ^ k).toWord.length = k.natAbs * ρ.length := by
  cases k with
  | ofNat n =>
      change ((mk ρ : TwoEvent.F) ^ n).toWord.length = n * ρ.length
      rw [← mk_repWord, toWord_mk, (isReduced_repWord hcr n).reduce_eq, repWord_length]
  | negSucc n =>
      have heq : (mk ρ : TwoEvent.F) ^ Int.negSucc n = (mk (invRev ρ)) ^ (n + 1) := by
        rw [zpow_negSucc, ← inv_pow, TwoEvent.mk_invRev]
      have hcr_inv : IsCyclicallyReduced (invRev ρ) := TwoEvent.cr_invRev hcr
      rw [heq, ← mk_repWord, toWord_mk, (isReduced_repWord hcr_inv (n + 1)).reduce_eq,
        repWord_length, invRev_length]
      rfl

theorem red_length_le {L M : TwoEvent.Word} (hr : FreeGroup.Red L M) :
    M.length ≤ L.length := by
  induction hr with
  | refl => exact le_rfl
  | tail _ hstep ih =>
      cases hstep with
      | not => simp only [List.length_append, List.length_cons] at ih ⊢; omega

theorem eq_of_red_of_length_eq {L M : TwoEvent.Word} (hr : FreeGroup.Red L M)
    (hlen : M.length = L.length) : L = M := by
  cases hr with
  | refl => rfl
  | tail h1 hstep =>
      exfalso
      have hle := red_length_le h1
      cases hstep with
      | not => simp only [List.length_append, List.length_cons] at hle hlen; omega

theorem isReduced_of_reduce_length_eq {L : TwoEvent.Word}
    (hlen : (FreeGroup.reduce L).length = L.length) :
    FreeGroup.IsReduced L := by
  rw [isReduced_iff_reduce_eq]
  exact (eq_of_red_of_length_eq FreeGroup.reduce.red hlen).symm

/-- **Centralizer Theorem in `FreeGroup (Fin 2)`:**
    For every nonempty cyclically reduced word `c`, `g * mk c * g⁻¹ = mk c ↔ ∃ k : ℤ, g = (mk (primRoot c)) ^ k`. -/
theorem commutes_with_cycRed_iff_zpow_primRoot {c : TwoEvent.Word}
    (hc_ne : c ≠ []) (hcr : IsCyclicallyReduced c) (g : TwoEvent.F) :
    g * mk c * g⁻¹ = mk c ↔ ∃ k : ℤ, g = (mk (primRoot c)) ^ k := by
  obtain ⟨_, _, hρ_rep, _⟩ := primRoot_spec hc_ne
  let ρ := primRoot c
  let r := c.length / ρ.length
  have hmk_c : (mk c : TwoEvent.F) = (mk ρ) ^ (r : ℤ) := by
    conv_lhs => rw [← hρ_rep]
    rw [mk_repWord, zpow_natCast]
  constructor
  · intro hg
    have hg_comm : g * mk c = mk c * g := eq_mul_inv_iff_mul_eq.mp hg.symm |>.symm
    let w := g.toWord
    have hw_red : FreeGroup.IsReduced w := isReduced_toWord
    have hgw : (mk w : TwoEvent.F) = g := mk_toWord
    rcases List.eq_nil_or_concat w with hw0 | ⟨w0, b, hwb⟩
    · refine ⟨0, ?_⟩
      rw [← hgw, hw0]; simp
    · rw [List.concat_eq_append] at hwb
      have hw_last : w.getLast? = some b := by rw [hwb]; simp
      rcases c with _ | ⟨a, c_tail⟩
      · exact absurd rfl hc_ne
      · let c1 := a :: c_tail
        have hc_head : c1.head? = some a := rfl
        rcases List.eq_nil_or_concat c1 with hc0 | ⟨c_init, z, hcz⟩
        · simp [c1] at hc0
        · rw [List.concat_eq_append] at hcz
          have hc_last : c1.getLast? = some z := by rw [hcz]; simp
          have hinv_head : (invRev c1).head? = some (TwoEvent.linv z) := by
            rw [hcz, invRev_append]; rfl
          have ha_ne_z : a ≠ TwoEvent.linv z :=
            (TwoEvent.isCyclicallyReduced_iff' c1).mp hcr |>.2 z hc_last a hc_head
          by_cases hab : a ≠ TwoEvent.linv b
          · have hwd_red : FreeGroup.IsReduced (w ++ c1) := by
              rw [TwoEvent.isReduced_append]
              refine ⟨hw_red, hcr.isReduced, ?_⟩
              intro x hx y hy
              rw [hw_last] at hx; rw [hc_head] at hy
              simp at hx hy; subst hx hy; exact hab
            have hmk_eq : (mk (c1 ++ w) : TwoEvent.F) = mk (w ++ c1) := by
              rw [TwoEvent.mk_append, TwoEvent.mk_append, hgw]
              exact hg_comm.symm
            have hred_len : (FreeGroup.reduce (c1 ++ w)).length = (c1 ++ w).length := by
              have h1 := congrArg (fun x : TwoEvent.F => x.toWord.length) hmk_eq
              dsimp only at h1
              rw [toWord_mk, toWord_mk, hwd_red.reduce_eq] at h1
              simpa [List.length_append, Nat.add_comm] using h1
            have hdw_red : FreeGroup.IsReduced (c1 ++ w) := isReduced_of_reduce_length_eq hred_len
            have hlist_eq : w ++ c1 = c1 ++ w :=
              TwoEvent.eq_of_mk_eq hwd_red hdw_red hmk_eq.symm
            obtain ⟨k, hk⟩ := comm_eq_repWord_primRoot hc_ne hlist_eq
            refine ⟨(k : ℤ), ?_⟩
            rw [← hgw, hk, mk_repWord, zpow_natCast]
          · have hab_eq : a = TwoEvent.linv b := Classical.not_not.mp hab
            have hzb : TwoEvent.linv z ≠ TwoEvent.linv b := fun heq => ha_ne_z (hab_eq.trans heq.symm)
            have hcr_inv : IsCyclicallyReduced (invRev c1) := TwoEvent.cr_invRev hcr
            have hwd_red : FreeGroup.IsReduced (w ++ invRev c1) := by
              rw [TwoEvent.isReduced_append]
              refine ⟨hw_red, hcr_inv.isReduced, ?_⟩
              intro x hx y hy
              rw [hw_last] at hx; rw [hinv_head] at hy
              simp at hx hy; subst hx hy; exact hzb
            have hg_inv_comm : g * (mk c1)⁻¹ = (mk c1)⁻¹ * g := by
              generalize hmc : (mk c1 : TwoEvent.F) = mc at hg_comm ⊢
              calc g * mc⁻¹ = mc⁻¹ * (mc * g) * mc⁻¹ := by group
                _ = mc⁻¹ * (g * mc) * mc⁻¹ := by rw [← hg_comm]
                _ = mc⁻¹ * g := by group
            have hmk_eq : (mk (invRev c1 ++ w) : TwoEvent.F) = mk (w ++ invRev c1) := by
              rw [TwoEvent.mk_append, TwoEvent.mk_append, TwoEvent.mk_invRev, hgw]
              exact hg_inv_comm.symm
            have hred_len : (FreeGroup.reduce (invRev c1 ++ w)).length = (invRev c1 ++ w).length := by
              have h1 := congrArg (fun x : TwoEvent.F => x.toWord.length) hmk_eq
              dsimp only at h1
              rw [toWord_mk, toWord_mk, hwd_red.reduce_eq] at h1
              simpa [List.length_append, Nat.add_comm] using h1
            have hdw_red : FreeGroup.IsReduced (invRev c1 ++ w) := isReduced_of_reduce_length_eq hred_len
            have hlist_eq : w ++ invRev c1 = invRev c1 ++ w :=
              TwoEvent.eq_of_mk_eq hwd_red hdw_red hmk_eq.symm
            obtain ⟨k, hk⟩ := comm_invRev_eq_repWord_primRoot hc_ne hlist_eq
            refine ⟨-(k : ℤ), ?_⟩
            rw [← hgw, hk, mk_repWord, TwoEvent.mk_invRev, inv_pow, zpow_neg, zpow_natCast]
  · rintro ⟨k, rfl⟩
    rw [hmk_c]
    change (mk ρ : TwoEvent.F) ^ k * (mk ρ) ^ (r : ℤ) * ((mk ρ) ^ k)⁻¹ = (mk ρ) ^ (r : ℤ)
    generalize hm : (mk ρ : TwoEvent.F) = m
    group

-- ============================================================================
-- Section 3: Exact Conjugator Set & Bounded-Window Conjugation Distance (T6)
-- ============================================================================

theorem toWord_mul_length_le (x y : TwoEvent.F) :
    (x * y).toWord.length ≤ x.toWord.length + y.toWord.length := by
  have heq : x * y = mk (x.toWord ++ y.toWord) := by
    rw [TwoEvent.mk_append, mk_toWord, mk_toWord]
  rw [heq]
  exact (TwoEvent.toWord_length_le _).trans (by simp)

theorem toWord_inv_length (x : TwoEvent.F) :
    x⁻¹.toWord.length = x.toWord.length := by
  have heq : x⁻¹ = mk (invRev x.toWord) := by rw [TwoEvent.mk_invRev, mk_toWord]
  rw [heq, toWord_mk, (TwoEvent.isReduced_invRev isReduced_toWord).reduce_eq, invRev_length]

def conjCandidateG (a b mp mr : TwoEvent.F) (k : ℤ) : TwoEvent.F :=
  b * mp⁻¹ * mr ^ k * a⁻¹

def conjCandidate (a b : TwoEvent.F) (p c : TwoEvent.Word) (k : ℤ) : TwoEvent.F :=
  conjCandidateG a b (mk p) (mk (primRoot c)) k

theorem conj_set_iff_zpow_primRoot {a b : TwoEvent.F} {c p s : TwoEvent.Word}
    (hc_ne : c ≠ []) (hcr : IsCyclicallyReduced c)
    (hrot_c : c = p ++ s) (h : TwoEvent.F) :
    h * (a * mk c * a⁻¹) * h⁻¹ = b * mk (s ++ p) * b⁻¹ ↔
      ∃ k : ℤ, h = conjCandidate a b p c k := by
  have hmk_rot : (mk (s ++ p) : TwoEvent.F) = (mk p)⁻¹ * mk c * mk p := by
    rw [hrot_c, TwoEvent.mk_append, TwoEvent.mk_append]
    generalize (mk p : TwoEvent.F) = mp, (mk s : TwoEvent.F) = ms
    group
  rw [hmk_rot]
  let g := mk p * b⁻¹ * h * a
  have hiff : h * (a * mk c * a⁻¹) * h⁻¹ = b * ((mk p)⁻¹ * mk c * mk p) * b⁻¹ ↔
      g * mk c * g⁻¹ = mk c := by
    change h * (a * mk c * a⁻¹) * h⁻¹ = b * ((mk p)⁻¹ * mk c * mk p) * b⁻¹ ↔
      (mk p * b⁻¹ * h * a) * mk c * (mk p * b⁻¹ * h * a)⁻¹ = mk c
    generalize (mk p : TwoEvent.F) = mp, (mk c : TwoEvent.F) = mc
    constructor
    · intro hh
      calc mp * b⁻¹ * h * a * mc * (mp * b⁻¹ * h * a)⁻¹
          = mp * b⁻¹ * (h * (a * mc * a⁻¹) * h⁻¹) * b * mp⁻¹ := by group
        _ = mp * b⁻¹ * (b * (mp⁻¹ * mc * mp) * b⁻¹) * b * mp⁻¹ := by rw [hh]
        _ = mc := by group
    · intro hg
      calc h * (a * mc * a⁻¹) * h⁻¹
          = b * mp⁻¹ * (mp * b⁻¹ * h * a * mc * (mp * b⁻¹ * h * a)⁻¹) * mp * b⁻¹ := by group
        _ = b * mp⁻¹ * mc * mp * b⁻¹ := by rw [hg]
        _ = b * (mp⁻¹ * mc * mp) * b⁻¹ := by group
  rw [hiff, commutes_with_cycRed_iff_zpow_primRoot hc_ne hcr g]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    change h = conjCandidateG a b (mk p) (mk (primRoot c)) k
    have hg_eq : mk p * b⁻¹ * h * a = (mk (primRoot c)) ^ k := hk
    generalize (mk p : TwoEvent.F) = mp, (mk (primRoot c) : TwoEvent.F) = mr at hg_eq ⊢
    unfold conjCandidateG
    rw [← hg_eq]
    group
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    change mk p * b⁻¹ * conjCandidateG a b (mk p) (mk (primRoot c)) k * a = (mk (primRoot c)) ^ k
    generalize (mk p : TwoEvent.F) = mp, (mk (primRoot c) : TwoEvent.F) = mr
    unfold conjCandidateG
    group

def conjWindowBound (a b : TwoEvent.F) (p c : TwoEvent.Word) : ℕ :=
  2 * (a.toWord.length + b.toWord.length + p.length) / (primRoot c).length

theorem conjDist_window_bound {a b : TwoEvent.F} {c p s : TwoEvent.Word}
    (hc_ne : c ≠ []) (hcr : IsCyclicallyReduced c) (hrot_c : c = p ++ s)
    (h : TwoEvent.F) (hh : h * (a * mk c * a⁻¹) * h⁻¹ = b * mk (s ++ p) * b⁻¹) :
    ∃ k : ℤ,
      k.natAbs ≤ conjWindowBound a b p c ∧
      conjCandidate a b p c k * (a * mk c * a⁻¹) * (conjCandidate a b p c k)⁻¹ =
        b * mk (s ++ p) * b⁻¹ ∧
      (conjCandidate a b p c k).toWord.length ≤ h.toWord.length := by
  obtain ⟨k1, rfl⟩ := (conj_set_iff_zpow_primRoot hc_ne hcr hrot_c h).mp hh
  by_cases hk1 : k1.natAbs ≤ conjWindowBound a b p c
  · exact ⟨k1, hk1, hh, le_rfl⟩
  · have hk1_gt : conjWindowBound a b p c < k1.natAbs := Nat.lt_of_not_ge hk1
    refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · exact (conj_set_iff_zpow_primRoot hc_ne hcr hrot_c _).mpr ⟨0, rfl⟩
    · let ρ := primRoot c
      have hρ_pos : 0 < ρ.length := (primRoot_spec hc_ne).1
      have hρ_cr : IsCyclicallyReduced ρ := isCyclicallyReduced_primRoot hc_ne hcr
      let M := a.toWord.length + b.toWord.length + p.length
      have hp_le : (mk p : TwoEvent.F).toWord.length ≤ p.length := TwoEvent.toWord_length_le p
      have h0_eq : conjCandidate a b p c 0 = b * (mk p)⁻¹ * a⁻¹ := by
        unfold conjCandidate conjCandidateG
        simp only [zpow_zero, mul_one]
      have h0_le : (conjCandidate a b p c 0).toWord.length ≤
          a.toWord.length + b.toWord.length + p.length := by
        rw [h0_eq]
        have t1 := toWord_mul_length_le (b * (mk p)⁻¹) a⁻¹
        have t2 := toWord_mul_length_le b (mk p)⁻¹
        rw [toWord_inv_length a] at t1
        rw [toWord_inv_length (mk p)] at t2
        omega
      have hzpow_eq : (mk ρ : TwoEvent.F) ^ k1 =
          mk p * b⁻¹ * conjCandidate a b p c k1 * a := by
        change (mk (primRoot c) : TwoEvent.F) ^ k1 =
          mk p * b⁻¹ * conjCandidateG a b (mk p) (mk (primRoot c)) k1 * a
        generalize (mk p : TwoEvent.F) = mp, (mk (primRoot c) : TwoEvent.F) = mr
        unfold conjCandidateG
        group
      have hzpow_len : k1.natAbs * ρ.length ≤
          (a.toWord.length + b.toWord.length + p.length) + (conjCandidate a b p c k1).toWord.length := by
        have hl := toWord_zpow_cycRed hρ_cr k1
        rw [hzpow_eq] at hl
        have u1 := toWord_mul_length_le (mk p * b⁻¹ * conjCandidate a b p c k1) a
        have u2 := toWord_mul_length_le (mk p * b⁻¹) (conjCandidate a b p c k1)
        have u3 := toWord_mul_length_le (mk p) b⁻¹
        rw [toWord_inv_length b] at u3
        omega
      have h2M_lt : 2 * M < k1.natAbs * ρ.length := by
        unfold conjWindowBound at hk1_gt
        exact (Nat.div_lt_iff_lt_mul hρ_pos).mp hk1_gt
      omega

def windowInts (B : ℕ) : List ℤ :=
  (List.range (2 * B + 1)).map (fun (i : ℕ) => (i : ℤ) - (B : ℤ))

theorem mem_windowInts_of_natAbs_le {B : ℕ} {k : ℤ} (hk : k.natAbs ≤ B) :
    k ∈ windowInts B := by
  unfold windowInts
  cases k with
  | ofNat n =>
      have hn : n ≤ B := hk
      have hr : n + B ∈ List.range (2 * B + 1) := List.mem_range.mpr (by omega)
      have heq : ((n + B : ℕ) : ℤ) - (B : ℤ) = Int.ofNat n := by
        change ((n + B : ℕ) : ℤ) - (B : ℤ) = (n : ℤ)
        omega
      exact List.mem_map.mpr ⟨n + B, hr, heq⟩
  | negSucc n =>
      have hn : n + 1 ≤ B := hk
      have hr : B - (n + 1) ∈ List.range (2 * B + 1) := List.mem_range.mpr (by omega)
      have heq : ((B - (n + 1) : ℕ) : ℤ) - (B : ℤ) = Int.negSucc n := by
        change ((B - (n + 1) : ℕ) : ℤ) - (B : ℤ) = -((n + 1 : ℕ) : ℤ)
        omega
      exact List.mem_map.mpr ⟨B - (n + 1), hr, heq⟩

def conjDistWindow (a b : TwoEvent.F) (p c : TwoEvent.Word) : ℕ :=
  let B := conjWindowBound a b p c
  ((windowInts B).map (fun k => (conjCandidate a b p c k).toWord.length)).foldr
    min (conjCandidate a b p c 0).toWord.length

theorem foldr_min_le_of_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    l.foldr min init ≤ x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      simp only [List.foldr_cons]
      rcases hx with rfl | hmem
      · exact Nat.min_le_left _ _
      · exact (Nat.min_le_right _ _).trans (ih hmem)

theorem foldr_min_exists_mem (l : List ℕ) (init : ℕ) :
    l.foldr min init = init ∨ l.foldr min init ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
      simp only [List.foldr_cons, List.mem_cons]
      by_cases hle : y ≤ ys.foldr min init
      · rw [Nat.min_eq_left hle]; exact Or.inr (Or.inl rfl)
      · have hlt : ys.foldr min init < y := Nat.lt_of_not_ge hle
        rw [Nat.min_eq_right (Nat.le_of_lt hlt)]
        rcases ih with h0 | hm
        · exact Or.inl h0
        · exact Or.inr (Or.inr hm)

theorem conjDistWindow_exact {a b : TwoEvent.F} {c p s : TwoEvent.Word}
    (hc_ne : c ≠ []) (hcr : IsCyclicallyReduced c) (hrot_c : c = p ++ s) :
    (∃ h : TwoEvent.F,
      h * (a * mk c * a⁻¹) * h⁻¹ = b * mk (s ++ p) * b⁻¹ ∧
      h.toWord.length = conjDistWindow a b p c) ∧
    (∀ h : TwoEvent.F,
      h * (a * mk c * a⁻¹) * h⁻¹ = b * mk (s ++ p) * b⁻¹ →
      conjDistWindow a b p c ≤ h.toWord.length) := by
  constructor
  · unfold conjDistWindow
    let B := conjWindowBound a b p c
    let lens := (windowInts B).map (fun k => (conjCandidate a b p c k).toWord.length)
    rcases foldr_min_exists_mem lens (conjCandidate a b p c 0).toWord.length with h0 | hmem
    · refine ⟨conjCandidate a b p c 0, ?_, h0.symm⟩
      exact (conj_set_iff_zpow_primRoot hc_ne hcr hrot_c _).mpr ⟨0, rfl⟩
    · rw [List.mem_map] at hmem
      obtain ⟨k, _, hk_eq⟩ := hmem
      refine ⟨conjCandidate a b p c k, ?_, hk_eq⟩
      exact (conj_set_iff_zpow_primRoot hc_ne hcr hrot_c _).mpr ⟨k, rfl⟩
  · intro h hh
    obtain ⟨k, hkB, _, hlen⟩ := conjDist_window_bound hc_ne hcr hrot_c h hh
    unfold conjDistWindow
    have hmem : (conjCandidate a b p c k).toWord.length ∈
        (windowInts (conjWindowBound a b p c)).map
          (fun k => (conjCandidate a b p c k).toWord.length) :=
      List.mem_map.mpr ⟨k, mem_windowInts_of_natAbs_le hkB, rfl⟩
    exact (foldr_min_le_of_mem hmem).trans hlen

-- ============================================================================
-- Section 4: AC Gap Canonicalization & Move-Count Soundness (L-28)
-- ============================================================================

theorem inv_conj_comm_same {G : Type*} [Group G] (h u : G) :
    (h * u * h⁻¹)⁻¹ = h * u⁻¹ * h⁻¹ := by
  group

def letterToConj0Move : TwoEvent.Letter → ℕ
  | (0, true)  => 6
  | (0, false) => 7
  | (1, true)  => 8
  | (1, false) => 9

def wordToConj0Route : TwoEvent.Word → List ℕ
  | [] => []
  | g :: gs => wordToConj0Route gs ++ [letterToConj0Move g]

theorem applyRoute_snoc (R : AC.Relators 2) (ms : List ℕ) (m : ℕ) :
    Bluepug.applyRoute R (ms ++ [m]) = Bluepug.move m (Bluepug.applyRoute R ms) := by
  induction ms generalizing R with
  | nil => rfl
  | cons x xs ih => exact ih (Bluepug.move x R)

theorem move_letterToConj0Move (R : AC.Relators 2) (g : TwoEvent.Letter) :
    Bluepug.move (letterToConj0Move g) R 0 = mk [g] * R 0 * (mk [g])⁻¹ ∧
    Bluepug.move (letterToConj0Move g) R 1 = R 1 := by
  obtain ⟨i, b⟩ := g
  fin_cases i <;> cases b <;>
    exact ⟨rfl, by simp [letterToConj0Move, Bluepug.move]⟩

theorem applyRoute_wordToConj0Route (R : AC.Relators 2) (L : TwoEvent.Word) :
    Bluepug.applyRoute R (wordToConj0Route L) 0 = mk L * R 0 * (mk L)⁻¹ ∧
    Bluepug.applyRoute R (wordToConj0Route L) 1 = R 1 ∧
    (wordToConj0Route L).length = L.length := by
  induction L with
  | nil => simp [wordToConj0Route, Bluepug.applyRoute]
  | cons g gs ih =>
      rw [wordToConj0Route, applyRoute_snoc]
      obtain ⟨ih0, ih1, ihl⟩ := ih
      obtain ⟨hm0, hm1⟩ := move_letterToConj0Move (Bluepug.applyRoute R (wordToConj0Route gs)) g
      refine ⟨?_, hm1.trans ih1, by simp [ihl]⟩
      rw [hm0, ih0]
      conv_rhs => rw [TwoEvent.mk_cons_eq, TwoEvent.ltr]
      generalize (mk [g] : TwoEvent.F) = mg, (mk gs : TwoEvent.F) = mgs
      group

def IsRow0ConjMove (m : ℕ) : Prop := m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9

theorem row0ConjRoute_yields_short_conj (R : AC.Relators 2) (ms : List ℕ)
    (hms : ∀ m ∈ ms, IsRow0ConjMove m) :
    ∃ h : TwoEvent.F,
      Bluepug.applyRoute R ms 0 = h * R 0 * h⁻¹ ∧
      Bluepug.applyRoute R ms 1 = R 1 ∧
      h.toWord.length ≤ ms.length := by
  induction ms generalizing R with
  | nil => exact ⟨1, by simp [Bluepug.applyRoute], rfl, by simp⟩
  | cons m rest ih =>
      have hm : IsRow0ConjMove m := hms m List.mem_cons_self
      have hrest : ∀ x ∈ rest, IsRow0ConjMove x :=
        fun x hx => hms x (List.mem_cons_of_mem _ hx)
      obtain ⟨h2, ih0, ih1, ihl⟩ := ih (Bluepug.move m R) hrest
      have hstep : ∃ g : TwoEvent.Letter,
          Bluepug.move m R 0 = mk [g] * R 0 * (mk [g])⁻¹ ∧ Bluepug.move m R 1 = R 1 := by
        rcases hm with rfl | rfl | rfl | rfl
        · exact ⟨(0, true), rfl, by simp [Bluepug.move]⟩
        · exact ⟨(0, false), rfl, by simp [Bluepug.move]⟩
        · exact ⟨(1, true), rfl, by simp [Bluepug.move]⟩
        · exact ⟨(1, false), rfl, by simp [Bluepug.move]⟩
      obtain ⟨g, hg0, hg1⟩ := hstep
      refine ⟨h2 * mk [g], ?_, ih1.trans hg1, ?_⟩
      · change Bluepug.applyRoute (Bluepug.move m R) rest 0 = (h2 * mk [g]) * R 0 * (h2 * mk [g])⁻¹
        rw [ih0, hg0]
        generalize (mk [g] : TwoEvent.F) = mg
        group
      · have hle := toWord_mul_length_le h2 (mk [g])
        have h1 : (mk [g] : TwoEvent.F).toWord.length ≤ 1 := TwoEvent.toWord_length_le [g]
        simp only [List.length_cons]; omega

theorem row0_conj_route_min_length_eq_conjDistWindow
    {a b : TwoEvent.F} {c p s : TwoEvent.Word}
    (hc_ne : c ≠ []) (hcr : IsCyclicallyReduced c) (hrot_c : c = p ++ s)
    (R : AC.Relators 2) (hR0 : R 0 = a * mk c * a⁻¹) :
    (∀ ms : List ℕ, (∀ m ∈ ms, IsRow0ConjMove m) →
      Bluepug.applyRoute R ms 0 = b * mk (s ++ p) * b⁻¹ →
      conjDistWindow a b p c ≤ ms.length) ∧
    (∃ ms : List ℕ,
      Bluepug.applyRoute R ms 0 = b * mk (s ++ p) * b⁻¹ ∧
      Bluepug.applyRoute R ms 1 = R 1 ∧
      ms.length = conjDistWindow a b p c) := by
  obtain ⟨⟨h_opt, hh_opt, hlen_opt⟩, h_lb⟩ := conjDistWindow_exact hc_ne hcr hrot_c
  constructor
  · intro ms hms htarget
    obtain ⟨h, hh0, _, hhl⟩ := row0ConjRoute_yields_short_conj R ms hms
    rw [hR0] at hh0
    exact (h_lb h (hh0.symm.trans htarget)).trans hhl
  · refine ⟨wordToConj0Route h_opt.toWord, ?_, ?_, ?_⟩
    · obtain ⟨hr0, _, _⟩ := applyRoute_wordToConj0Route R h_opt.toWord
      rw [hr0, mk_toWord, hR0, hh_opt]
    · exact (applyRoute_wordToConj0Route R h_opt.toWord).2.1
    · rw [(applyRoute_wordToConj0Route R h_opt.toWord).2.2, hlen_opt]

end ConjugationDistance
