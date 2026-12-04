import AKnCoatReductionAllN

/-! AKnThreeRTrichotomy · Akbulut–Kirby presentations. -/

set_option maxHeartbeats 1600000

namespace AKnThreeRTrichotomy

open AC Bluepug
open AKOneT hiding Word
open RelativeQuadratic (IsPrimitive primitive_conj_of_expSum isPrimitive_inv isPrimitive_conj)
open TheoremBAllN
open AKnTwoTAllN
open AKnThreeTAnalysis
open AKnZnQuotient
open AKnZnBridgeObstruction
open AKnThreeTDualObstruction
open AKnTwoRObstructionAndFourMul
open AKnCoatReductionAllN

private theorem getLastD_append_ne_nil_t {α : Type} (d : α) :
    ∀ (A B : List α), B ≠ [] → (A ++ B).getLastD d = B.getLastD d
  | [], _, _ => rfl
  | _ :: as, B, hB => by
      have ih := getLastD_append_ne_nil_t d as B hB
      rcases h : as ++ B with _ | ⟨b, bs⟩
      · exact absurd (List.append_eq_nil_iff.mp h).2 hB
      · rw [List.cons_append, h]; rw [h] at ih; exact ih

theorem goodPosWord_zn_full {n : ℕ} (hn : 3 ≤ n) {v : Word 2} (hv : GoodPosWord v) :
    ∃ L : List SylZn,
      L ≠ [] ∧
      isRedZn n L = true ∧
      (L.headD (true, 0)).1 = false ∧
      (L.getLastD (false, 0)).1 = true ∧
      hasBadSyl n L = false ∧
      rhoZn n (by omega) v = evalSylZn n L ∧
      cycRedZn n (evalWordZn (rhoZn n (by omega) v)) = L ∧
      L.length = 2 * L.count (false, 1) ∧
      (L.count (false, 1) : ℤ) = expSum 0 v ∧
      (L.count (true, n - 1) : ℤ) = -(expSum 0 v + expSum 1 v) := by
  have hn2 : 2 ≤ n := by omega
  have hx_eq : rhoZn n hn2 gx = sylPermTotal n (false, 1) := by
    rw [rhoZn_gx, permXZn, sylPermTotal_valid n (validSyl_unit_x hn2)]
  have hyInv_eq : rhoZn n hn2 gy⁻¹ = sylPermTotal n (true, n) := by
    rw [map_inv, rhoZn_gy, permYZn, ← sylPermTotal_valid n (validSyl_unit_y (by omega)),
      sylPermTotal_inv (by omega)]
    rfl
  have hyInv2_eq : rhoZn n hn2 (gy⁻¹ * gy⁻¹) = sylPermTotal n (true, n - 1) := by
    rw [map_mul, hyInv_eq]
    have hv_n : validSyl n (true, n) = true := by
      simp only [validSyl, modLim, if_true, decide_eq_true_eq]; omega
    rw [sylPermTotal_mul_same_bool n true hv_n hv_n]
    have hmod : (n + n) % modLim n true = n - 1 := by
      change (n + n) % (n + 1) = n - 1
      have h1 : n + n = (n + 1) + (n - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, if_neg (by omega)]
  have hL_cyc : ∀ L : List SylZn,
      L ≠ [] → isRedZn n L = true →
      (L.headD (true, 0)).1 = false → (L.getLastD (false, 0)).1 = true →
      cycRedZn n L = L := by
    intro L hne _ hhd hlt
    rcases L with _ | ⟨a, _ | ⟨b, tl⟩⟩
    · exact absurd rfl hne
    · have hhd' : a.1 = false := hhd
      have hlt' : a.1 = true := hlt
      rw [hhd'] at hlt'; cases hlt'
    · have hsp : b :: tl = (b :: tl).dropLast ++ [(b :: tl).getLast (List.cons_ne_nil b tl)] :=
        (List.dropLast_append_getLast (List.cons_ne_nil b tl)).symm
      have ha_f : a.1 = false := hhd
      have hlast_t : ((b :: tl).getLast (List.cons_ne_nil b tl)).1 = true := hlt
      apply cycRedZn_step_none
      rw [hsp, cycStepZn_snoc, if_neg (by rw [ha_f, hlast_t]; decide)]
  have hx0 : expSum 0 gx = 1 := by simp [gx, expSum_of]
  have hx1 : expSum 1 gx = 0 := by simp [gx, expSum_of]
  have hy0 : expSum 0 gy = 0 := by simp [gy, expSum_of]
  have hy1 : expSum 1 gy = 1 := by simp [gy, expSum_of]
  induction hv with
  | b2 =>
      let L : List SylZn := [(false, 1), (true, n - 1)]
      have hred : isRedZn n L = true := by
        simp only [L, isRedZn, validSyl, modLim, Bool.false_eq_true, if_false, if_true,
          decide_eq_true_eq, Bool.and_eq_true]
        refine ⟨⟨⟨by omega, by omega⟩, by decide⟩, ⟨by omega, by omega⟩⟩
      have hbad : hasBadSyl n L = false := by simp [L, hasBadSyl, badSylPred]
      have hrho : rhoZn n hn2 (gx * gy⁻¹ * gy⁻¹) = evalSylZn n L := by
        rw [mul_assoc, map_mul, hx_eq, hyInv2_eq]; simp [L, evalSylZn]
      have hcx : L.count (false, 1) = 1 := by simp [L]
      have hcy : L.count (true, n - 1) = 1 := by simp [L]
      refine ⟨L, by simp [L], hred, rfl, rfl, hbad, hrho, ?_, ?_, ?_, ?_⟩
      · rw [hrho, evalWordZn_evalSylZn n hred]
        exact hL_cyc L (by simp [L]) hred rfl rfl
      · rw [hcx]; rfl
      · rw [hcx]; simp [expSum_mul, expSum_inv, hx0, hy0]
      · rw [hcy]; simp [expSum_mul, expSum_inv, hx0, hx1, hy0, hy1]
  | @prependB1 v₀ _ ih =>
      obtain ⟨L₀, hne₀, hred₀, hhd₀, hlt₀, hbad₀, hrho₀, _, hlen₀, hcx₀, hcy₀⟩ := ih
      let L : List SylZn := [(false, 1), (true, n)] ++ L₀
      have hred : isRedZn n L = true := by
        change isRedZn n ([(false, 1), (true, n)] ++ L₀) = true
        rw [isRedZn_append_iff]
        have hb1 : isRedZn n [(false, 1), (true, n)] = true := by
          simp only [isRedZn, validSyl, modLim, Bool.false_eq_true, if_false, if_true,
            decide_eq_true_eq, Bool.and_eq_true]
          refine ⟨⟨⟨by omega, by omega⟩, by decide⟩, ⟨by omega, by omega⟩⟩
        rcases L₀ with _ | ⟨x₀, xtl⟩
        · exact absurd rfl hne₀
        · simp only [List.headD_cons] at hhd₀
          simp [hb1, hred₀, hhd₀]
      have hlt : (L.getLastD (false, 0)).1 = true := by
        rcases L₀ with _ | ⟨x₀, xtl⟩
        · exact absurd rfl hne₀
        · simpa [L] using hlt₀
      have hbad : hasBadSyl n L = false := by
        change hasBadSyl n ([(false, 1), (true, n)] ++ L₀) = false
        rw [hasBadSyl_append, hbad₀]; simp [hasBadSyl, badSylPred]
      have hrho : rhoZn n hn2 ((gx * gy⁻¹) * v₀) = evalSylZn n L := by
        rw [map_mul, map_mul, hx_eq, hyInv_eq, hrho₀]
        change _ = evalSylZn n ([(false, 1), (true, n)] ++ L₀)
        rw [evalSylZn_append]; simp [evalSylZn, mul_assoc]
      have hcx : L.count (false, 1) = 1 + L₀.count (false, 1) := by
        change ([(false, 1), (true, n)] ++ L₀).count (false, 1) = _
        rw [List.count_append]; simp
      have hcy : L.count (true, n - 1) = L₀.count (true, n - 1) := by
        change ([(false, 1), (true, n)] ++ L₀).count (true, n - 1) = _
        rw [List.count_append]
        have hc0 : [(false, 1), (true, n)].count (true, n - 1) = 0 :=
          List.count_eq_zero.mpr (by
            intro h
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            omega)
        rw [hc0, Nat.zero_add]
      refine ⟨L, by simp [L], hred, rfl, hlt, hbad, hrho, ?_, ?_, ?_, ?_⟩
      · rw [hrho, evalWordZn_evalSylZn n hred]
        exact hL_cyc L (by simp [L]) hred rfl hlt
      · change ([(false, 1), (true, n)] ++ L₀).length = 2 * L.count (false, 1)
        rw [List.length_append, hcx]; simp [hlen₀]; omega
      · rw [hcx]; push_cast; rw [hcx₀]
        simp [expSum_mul, expSum_inv, hx0, hy0]
      · rw [hcy, hcy₀]
        simp [expSum_mul, expSum_inv, hx0, hx1, hy0, hy1]; ring
  | @mul u₀ v₀ _ _ ih₁ ih₂ =>
      obtain ⟨L₁, hne₁, hred₁, hhd₁, hlt₁, hbad₁, hrho₁, _, hlen₁, hcx₁, hcy₁⟩ := ih₁
      obtain ⟨L₂, hne₂, hred₂, hhd₂, hlt₂, hbad₂, hrho₂, _, hlen₂, hcx₂, hcy₂⟩ := ih₂
      let L := L₁ ++ L₂
      have hred : isRedZn n L = true := by
        dsimp [L]; rw [isRedZn_append_iff]
        rcases L₁ with _ | ⟨x₁, tl₁⟩
        · exact absurd rfl hne₁
        · rcases L₂ with _ | ⟨x₂, tl₂⟩
          · exact absurd rfl hne₂
          · have hg1 : (x₁ :: tl₁).getLast? =
                some ((x₁ :: tl₁).getLast (List.cons_ne_nil x₁ tl₁)) :=
              List.getLast?_eq_some_getLast (List.cons_ne_nil x₁ tl₁)
            have gl1 : ((x₁ :: tl₁).getLast (List.cons_ne_nil x₁ tl₁)).1 = true := by
              have hgd : (x₁ :: tl₁).getLastD (false, 0) =
                  (x₁ :: tl₁).getLast (List.cons_ne_nil x₁ tl₁) := by
                rcases tl₁ with _ | _ <;> rfl
              rwa [← hgd]
            simp only [List.headD_cons] at hhd₂
            simp [hred₁, hred₂, hg1, gl1, hhd₂]
      have hhd : (L.headD (true, 0)).1 = false := by
        rcases L₁ with _ | ⟨x₁, tl₁⟩
        · exact absurd rfl hne₁
        · simpa [L] using hhd₁
      have hlt : (L.getLastD (false, 0)).1 = true := by
        dsimp [L]; rw [getLastD_append_ne_nil_t _ L₁ L₂ hne₂]; exact hlt₂
      have hbad : hasBadSyl n L = false := by
        dsimp [L]; rw [hasBadSyl_append, hbad₁, hbad₂]; rfl
      have hrho : rhoZn n hn2 (u₀ * v₀) = evalSylZn n L := by
        rw [map_mul, hrho₁, hrho₂, evalSylZn_append]
      refine ⟨L, by simp [L, hne₁], hred, hhd, hlt, hbad, hrho, ?_, ?_, ?_, ?_⟩
      · rw [hrho, evalWordZn_evalSylZn n hred]
        exact hL_cyc L (by simp [L, hne₁]) hred hhd hlt
      · dsimp [L]; rw [List.length_append, List.count_append, hlen₁, hlen₂]; omega
      · dsimp [L]; rw [List.count_append]; push_cast; rw [hcx₁, hcx₂, expSum_mul]
      · dsimp [L]; rw [List.count_append]; push_cast
        rw [hcy₁, hcy₂, expSum_mul, expSum_mul]; ring

theorem conj_goodPosWord_zn_counts {n : ℕ} (hn : 3 ≤ n)
    {u v : Word 2} (hv : GoodPosWord v) (hconj : IsConj u v) :
    let C := cycRedZn n (evalWordZn (rhoZn n (by omega) u))
    2 ≤ C.length ∧
    hasBadSyl n C = false ∧
    (C.count (false, 1) : ℤ) = expSum 0 v ∧
    (C.count (true, n - 1) : ℤ) = -(expSum 0 v + expSum 1 v) := by
  intro C
  have hn2 : 2 ≤ n := by omega
  obtain ⟨L, hne, _, _, _, hbad, _, hcyc, hlen2, hcx, hcy⟩ := goodPosWord_zn_full hn hv
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hmap : rhoZn n hn2 c * rhoZn n hn2 u * (rhoZn n hn2 c)⁻¹ = rhoZn n hn2 v := by
    rw [← hc, map_mul, map_mul, map_inv]
  have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 c) (rhoZn_mem_HZn hn2 u)
  rw [hmap, hcyc] at hrot
  have hL_pos : 1 ≤ L.length := List.length_pos_iff.mpr hne
  have hL_ge2 : 2 ≤ L.length := by omega
  have hlen_eq : C.length = L.length := (isRotEqv_length hrot).symm
  have hbad_eq : hasBadSyl n C = hasBadSyl n L := (hasBadSyl_of_isRotEqv n hrot).symm
  have hcx_eq : C.count (false, 1) = L.count (false, 1) := (count_of_isRotEqv hrot (false, 1)).symm
  have hcy_eq : C.count (true, n - 1) = L.count (true, n - 1) :=
    (count_of_isRotEqv hrot (true, n - 1)).symm
  exact ⟨by omega, hbad_eq.trans hbad, by rw [hcx_eq]; exact hcx, by rw [hcy_eq]; exact hcy⟩

theorem conj_gx_mul_gy_inv_zn_len2 {n : ℕ} (hn : 3 ≤ n)
    {u : Word 2} (hconj : IsConj u (gx * gy⁻¹)) :
    let C := cycRedZn n (evalWordZn (rhoZn n (by omega) u))
    C.length = 2 ∧ hasBadSyl n C = false := by
  intro C
  have hn2 : 2 ≤ n := by omega
  let L : List SylZn := [(false, 1), (true, n)]
  have hL_red : isRedZn n L = true := by
    simp only [L, isRedZn, validSyl, modLim, Bool.false_eq_true, if_false, if_true,
      decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨⟨⟨by omega, by omega⟩, by decide⟩, ⟨by omega, by omega⟩⟩
  have hL_rho : rhoZn n hn2 (gx * gy⁻¹) = evalSylZn n L := by
    have hx : rhoZn n hn2 gx = sylPermTotal n (false, 1) := by
      rw [rhoZn_gx, permXZn, sylPermTotal_valid n (validSyl_unit_x hn2)]
    have hY : rhoZn n hn2 gy⁻¹ = sylPermTotal n (true, n) := by
      rw [map_inv, rhoZn_gy, permYZn, ← sylPermTotal_valid n (validSyl_unit_y (by omega)),
        sylPermTotal_inv (by omega)]
      rfl
    rw [map_mul, hx, hY]; simp [L, evalSylZn]
  have hL_cyc : cycRedZn n (evalWordZn (rhoZn n hn2 (gx * gy⁻¹))) = L := by
    rw [hL_rho, evalWordZn_evalSylZn n hL_red]
    apply cycRedZn_step_none
    change cycStepZn n ((false, 1) :: ([] ++ [(true, n)])) = none
    rw [cycStepZn_snoc, if_neg (by simp)]
  have hL_nobad : hasBadSyl n L = false := by simp [L, hasBadSyl, badSylPred]
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hmap : rhoZn n hn2 c * rhoZn n hn2 u * (rhoZn n hn2 c)⁻¹ = rhoZn n hn2 (gx * gy⁻¹) := by
    rw [← hc, map_mul, map_mul, map_inv]
  have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 c) (rhoZn_mem_HZn hn2 u)
  rw [hmap, hL_cyc] at hrot
  exact ⟨(isRotEqv_length hrot).symm, (hasBadSyl_of_isRotEqv n hrot).symm.trans hL_nobad⟩

private def autXYInvHom3 : Word 2 →* Word 2 := FreeGroup.lift ![gx * gy⁻¹, gy]
private def autXYHom3 : Word 2 →* Word 2 := FreeGroup.lift ![gx * gy, gy]

private def autXYInv3 : Word 2 ≃* Word 2 :=
  MonoidHom.toMulEquiv autXYInvHom3 autXYHom3
    (by apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp [autXYInvHom3, autXYHom3, gx, gy])
    (by apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp [autXYInvHom3, autXYHom3, gx, gy])

private def autYXInvPowHom3 (k : ℕ) : Word 2 →* Word 2 := FreeGroup.lift ![gx, gy * (gx ^ k)⁻¹]
private def autYXPowHom3 (k : ℕ) : Word 2 →* Word 2 := FreeGroup.lift ![gx, gy * gx ^ k]

private def autYXInvPow3 (k : ℕ) : Word 2 ≃* Word 2 :=
  MonoidHom.toMulEquiv (autYXInvPowHom3 k) (autYXPowHom3 k)
    (by apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp [autYXInvPowHom3, autYXPowHom3, gx, gy])
    (by apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp [autYXInvPowHom3, autYXPowHom3, gx, gy])

private def autXMulYInvPowHom3 (m : ℕ) : Word 2 →* Word 2 := FreeGroup.lift ![gx * (gy⁻¹) ^ m, gy]
private def autXMulYPowHom3 (m : ℕ) : Word 2 →* Word 2 := FreeGroup.lift ![gx * gy ^ m, gy]

private def autXMulYInvPow3 (m : ℕ) : Word 2 ≃* Word 2 :=
  MonoidHom.toMulEquiv (autXMulYInvPowHom3 m) (autXMulYPowHom3 m)
    (by apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp [autXMulYInvPowHom3, autXMulYPowHom3, gx, gy])
    (by apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp [autXMulYInvPowHom3, autXMulYPowHom3, gx, gy])

private def psiBlock3 (k : ℕ) : Word 2 ≃* Word 2 :=
  (autYXInvPow3 k).trans autXYInv3

private theorem isPrimitive_aut3 (φ : Word 2 ≃* Word 2) {w : Word 2} (hw : IsPrimitive w) :
    IsPrimitive (φ w) := by
  obtain ⟨ψ, hψ⟩ := hw
  exact ⟨ψ.trans φ, by simp [MulEquiv.trans_apply, hψ]⟩

private theorem psiBlock3_gx (k : ℕ) : psiBlock3 k gx = gx * gy⁻¹ := by
  simp [psiBlock3, autYXInvPow3, autXYInv3, autYXInvPowHom3, autXYInvHom3, gx, gy]

private theorem psiBlock3_gy_inv (k : ℕ) : psiBlock3 k gy⁻¹ = wSlope1 k := by
  unfold psiBlock3 wSlope1
  simp [autYXInvPow3, autXYInv3, autYXInvPowHom3, autXYInvHom3, gx, gy]

private theorem psiBlock3_gx_gy_inv_succ (k : ℕ) :
    psiBlock3 k (gx * gy⁻¹) = wSlope1 (k + 1) := by
  rw [map_mul, psiBlock3_gx, psiBlock3_gy_inv]
  unfold wSlope1; rw [pow_succ' (gx * gy⁻¹) k]; group

private theorem expSum_pow_int3 (i : Fin 2) (w : Word 2) (k : ℕ) :
    expSum i (w ^ k) = (k : ℤ) * expSum i w := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, expSum_mul, ih]; push_cast; ring

theorem goodPosWord_wPos_succ (m : ℕ) : GoodPosWord (wPos (m + 1)) := by
  have heq : wPos (m + 1) = wSlope1 (m + 2) * wSlope1 (m + 1) := by
    unfold wPos wSlope1; group
  rw [heq]
  exact .mul (goodPosWord_wSlope1_succ (m + 1)) (goodPosWord_wSlope1_succ m)

/-- `r = +3, t = 3q + 1`: `(3 + (3q + 1)n, -(3 + (3q + 1)(n + 1)))`. -/
def wR3PosMod1 (n q : ℕ) : Word 2 :=
  ((gx * gy⁻¹) * (wSlope1 n) ^ q) * ((gx * gy⁻¹) * (wSlope1 n) ^ q) *
    ((gx * gy⁻¹) * (wSlope1 n) ^ (q + 1))

theorem isPrimitive_wR3PosMod1 (n q : ℕ) : IsPrimitive (wR3PosMod1 n q) := by
  have hgyInv : IsPrimitive gy⁻¹ := isPrimitive_inv ⟨autSwapXY, by simp [autSwapXY_gx]⟩
  have h1 : IsPrimitive (psiBlock3 n (autXMulYInvPow3 q (autYXInvPow3 3 gy⁻¹))) :=
    isPrimitive_aut3 (psiBlock3 n)
      (isPrimitive_aut3 (autXMulYInvPow3 q) (isPrimitive_aut3 (autYXInvPow3 3) hgyInv))
  have heval : psiBlock3 n (autXMulYInvPow3 q (autYXInvPow3 3 gy⁻¹)) = wR3PosMod1 n q := by
    have hs1 : autYXInvPow3 3 gy⁻¹ = gx * gx * gx * gy⁻¹ := by
      simp [autYXInvPow3, autYXInvPowHom3, gx, gy, pow_succ, mul_assoc]
    have hs2 : autXMulYInvPow3 q (gx * gx * gx * gy⁻¹) =
        (gx * (gy⁻¹) ^ q) * (gx * (gy⁻¹) ^ q) * (gx * (gy⁻¹) ^ (q + 1)) := by
      rw [pow_succ (gy⁻¹) q]
      simp [autXMulYInvPow3, autXMulYInvPowHom3, gx, gy, mul_assoc]
    simp only [hs1, hs2, map_mul, map_pow, psiBlock3_gx, psiBlock3_gy_inv]
    rfl
  rwa [heval] at h1

theorem goodPosWord_wR3PosMod1 {n : ℕ} (hn : 3 ≤ n) (q : ℕ) :
    GoodPosWord (wR3PosMod1 n q) := by
  have hg_n : GoodPosWord (wSlope1 n) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [hn_eq]; exact goodPosWord_wSlope1_succ (n - 1)
  unfold wR3PosMod1
  cases q with
  | zero =>
      simp only [pow_zero, Nat.zero_add, pow_one, mul_one]
      have h_assoc : (gx * gy⁻¹) * (gx * gy⁻¹) * ((gx * gy⁻¹) * wSlope1 n) =
          (gx * gy⁻¹) * ((gx * gy⁻¹) * ((gx * gy⁻¹) * wSlope1 n)) := by group
      rw [h_assoc]
      exact .prependB1 (.prependB1 (.prependB1 hg_n))
  | succ j =>
      exact .mul (.mul (.prependB1 (goodPosWord_pow_succ hg_n j))
        (.prependB1 (goodPosWord_pow_succ hg_n j)))
        (.prependB1 (goodPosWord_pow_succ hg_n (j + 1)))

theorem expSum_wR3PosMod1 (n q : ℕ) :
    expSum 0 (wR3PosMod1 n q) = 3 + (3 * (q : ℤ) + 1) * (n : ℤ) ∧
    expSum 1 (wR3PosMod1 n q) = -(3 + (3 * (q : ℤ) + 1) * ((n : ℤ) + 1)) := by
  unfold wR3PosMod1
  simp only [expSum_mul, expSum_pow_int3, expSum_inv, expSum_of, gx, gy,
    (expSum_wSlope1 n).1, (expSum_wSlope1 n).2]
  push_cast; constructor <;> ring

/-- `r = +3, t = 3q + 2`: `(3 + (3q + 2)n, -(3 + (3q + 2)(n + 1)))`. -/
def wR3PosMod2 (n q : ℕ) : Word 2 :=
  ((gx * gy⁻¹) * (wSlope1 n) ^ q) * ((gx * gy⁻¹) * (wSlope1 n) ^ (q + 1)) *
    ((gx * gy⁻¹) * (wSlope1 n) ^ (q + 1))

theorem isPrimitive_wR3PosMod2 (n q : ℕ) : IsPrimitive (wR3PosMod2 n q) := by
  have hgx : IsPrimitive gx := ⟨MulEquiv.refl (Word 2), rfl⟩
  have h1 : IsPrimitive
      (psiBlock3 n (autXMulYInvPow3 q (autYXInvPow3 1 (autXMulYInvPow3 2 gx)))) :=
    isPrimitive_aut3 (psiBlock3 n)
      (isPrimitive_aut3 (autXMulYInvPow3 q)
        (isPrimitive_aut3 (autYXInvPow3 1) (isPrimitive_aut3 (autXMulYInvPow3 2) hgx)))
  have heval :
      psiBlock3 n (autXMulYInvPow3 q (autYXInvPow3 1 (autXMulYInvPow3 2 gx))) = wR3PosMod2 n q := by
    have hs1 : autXMulYInvPow3 2 gx = gx * gy⁻¹ * gy⁻¹ := by
      simp [autXMulYInvPow3, autXMulYInvPowHom3, gx, gy, pow_succ, mul_assoc]
    have hs2 : autYXInvPow3 1 (gx * gy⁻¹ * gy⁻¹) = gx * (gx * gy⁻¹) * (gx * gy⁻¹) := by
      simp [autYXInvPow3, autYXInvPowHom3, gx, gy, mul_assoc]
    have hs3 : autXMulYInvPow3 q (gx * (gx * gy⁻¹) * (gx * gy⁻¹)) =
        (gx * (gy⁻¹) ^ q) * (gx * (gy⁻¹) ^ (q + 1)) * (gx * (gy⁻¹) ^ (q + 1)) := by
      rw [pow_succ (gy⁻¹) q]
      simp [autXMulYInvPow3, autXMulYInvPowHom3, gx, gy, mul_assoc]
    simp only [hs1, hs2, hs3, map_mul, map_pow, psiBlock3_gx, psiBlock3_gy_inv]
    rfl
  rwa [heval] at h1

theorem goodPosWord_wR3PosMod2 {n : ℕ} (hn : 3 ≤ n) (q : ℕ) :
    GoodPosWord (wR3PosMod2 n q) := by
  have hg_n : GoodPosWord (wSlope1 n) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [hn_eq]; exact goodPosWord_wSlope1_succ (n - 1)
  unfold wR3PosMod2
  cases q with
  | zero =>
      simp only [pow_zero, Nat.zero_add, pow_one, mul_one]
      have h_assoc : (gx * gy⁻¹) * ((gx * gy⁻¹) * wSlope1 n) * ((gx * gy⁻¹) * wSlope1 n) =
          (gx * gy⁻¹) * (((gx * gy⁻¹) * wSlope1 n) * ((gx * gy⁻¹) * wSlope1 n)) := by group
      rw [h_assoc]
      exact .prependB1 (.mul (.prependB1 hg_n) (.prependB1 hg_n))
  | succ j =>
      exact .mul (.mul (.prependB1 (goodPosWord_pow_succ hg_n j))
        (.prependB1 (goodPosWord_pow_succ hg_n (j + 1))))
        (.prependB1 (goodPosWord_pow_succ hg_n (j + 1)))

theorem expSum_wR3PosMod2 (n q : ℕ) :
    expSum 0 (wR3PosMod2 n q) = 3 + (3 * (q : ℤ) + 2) * (n : ℤ) ∧
    expSum 1 (wR3PosMod2 n q) = -(3 + (3 * (q : ℤ) + 2) * ((n : ℤ) + 1)) := by
  unfold wR3PosMod2
  simp only [expSum_mul, expSum_pow_int3, expSum_inv, expSum_of, gx, gy,
    (expSum_wSlope1 n).1, (expSum_wSlope1 n).2]
  push_cast; constructor <;> ring

/-- `r = -3, t = 3q + 4`: `(-3 + (3q + 4)n, 3 - (3q + 4)(n + 1))`. -/
def wR3NegMod1 (n q : ℕ) : Word 2 :=
  (wSlope1 n) ^ (q + 1) * wSlope1 (n - 1) *
    (wSlope1 n) ^ q * wSlope1 (n - 1) *
    (wSlope1 n) ^ q * wSlope1 (n - 1)

theorem isPrimitive_wR3NegMod1 {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    IsPrimitive (wR3NegMod1 n q) := by
  have hgx : IsPrimitive gx := ⟨MulEquiv.refl (Word 2), rfl⟩
  have h1 : IsPrimitive
      (psiBlock3 (n - 1) (autXYInv3 (autYXInvPow3 q (autXMulYInvPow3 3 gx)))) :=
    isPrimitive_aut3 (psiBlock3 (n - 1))
      (isPrimitive_aut3 autXYInv3
        (isPrimitive_aut3 (autYXInvPow3 q) (isPrimitive_aut3 (autXMulYInvPow3 3) hgx)))
  have heval :
      psiBlock3 (n - 1) (autXYInv3 (autYXInvPow3 q (autXMulYInvPow3 3 gx))) = wR3NegMod1 n q := by
    have hs1 : autXMulYInvPow3 3 gx = gx * gy⁻¹ * gy⁻¹ * gy⁻¹ := by
      simp [autXMulYInvPow3, autXMulYInvPowHom3, gx, gy, pow_succ, mul_assoc]
    have hs2 : autYXInvPow3 q (gx * gy⁻¹ * gy⁻¹ * gy⁻¹) =
        gx * (gx ^ q * gy⁻¹) * (gx ^ q * gy⁻¹) * (gx ^ q * gy⁻¹) := by
      simp [autYXInvPow3, autYXInvPowHom3, gx, gy, mul_assoc]
    have hs3 : autXYInv3 (gx * (gx ^ q * gy⁻¹) * (gx ^ q * gy⁻¹) * (gx ^ q * gy⁻¹)) =
        (gx * gy⁻¹) * ((gx * gy⁻¹) ^ q * gy⁻¹) *
          ((gx * gy⁻¹) ^ q * gy⁻¹) * ((gx * gy⁻¹) ^ q * gy⁻¹) := by
      simp [autXYInv3, autXYInvHom3, gx, gy, mul_assoc]
    rw [hs1, hs2, hs3]
    simp only [map_mul, map_pow, psiBlock3_gx_gy_inv_succ (n - 1), psiBlock3_gy_inv (n - 1)]
    have hn_eq : (n - 1) + 1 = n := by omega
    rw [hn_eq]
    unfold wR3NegMod1
    rw [pow_succ' (wSlope1 n) q]
    group
  rwa [heval] at h1

theorem goodPosWord_wR3NegMod1 {n : ℕ} (hn : 3 ≤ n) (q : ℕ) :
    GoodPosWord (wR3NegMod1 n q) := by
  have hg_nm1 : GoodPosWord (wSlope1 (n - 1)) := by
    have hnm1 : wSlope1 (n - 1) = wSlope1 ((n - 2) + 1) := by congr 1; omega
    rw [hnm1]; exact goodPosWord_wSlope1_succ (n - 2)
  have hg_n : GoodPosWord (wSlope1 n) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [hn_eq]; exact goodPosWord_wSlope1_succ (n - 1)
  unfold wR3NegMod1
  cases q with
  | zero =>
      simp only [pow_zero, Nat.zero_add, pow_one, mul_one]
      exact .mul (.mul (.mul hg_n hg_nm1) hg_nm1) hg_nm1
  | succ j =>
      exact .mul (.mul (.mul (.mul (.mul (goodPosWord_pow_succ hg_n (j + 1)) hg_nm1)
        (goodPosWord_pow_succ hg_n j)) hg_nm1)
        (goodPosWord_pow_succ hg_n j)) hg_nm1

theorem expSum_wR3NegMod1 {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    expSum 0 (wR3NegMod1 n q) = -3 + (3 * (q : ℤ) + 4) * (n : ℤ) ∧
    expSum 1 (wR3NegMod1 n q) = 3 - (3 * (q : ℤ) + 4) * ((n : ℤ) + 1) := by
  unfold wR3NegMod1
  simp only [expSum_mul, expSum_pow_int3, (expSum_wSlope1 n).1, (expSum_wSlope1 n).2,
    (expSum_wSlope1 (n - 1)).1, (expSum_wSlope1 (n - 1)).2]
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [hcast]; push_cast; constructor <;> ring

/-- `r = -3, t = 3q + 5`: `(-3 + (3q + 5)n, 3 - (3q + 5)(n + 1))`. -/
def wR3NegMod2 (n q : ℕ) : Word 2 :=
  (wSlope1 n) ^ (q + 1) * wSlope1 (n - 1) *
    (wSlope1 n) ^ (q + 1) * wSlope1 (n - 1) *
    (wSlope1 n) ^ q * wSlope1 (n - 1)

theorem isPrimitive_wR3NegMod2 {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    IsPrimitive (wR3NegMod2 n q) := by
  have hgyInv : IsPrimitive gy⁻¹ := isPrimitive_inv ⟨autSwapXY, by simp [autSwapXY_gx]⟩
  have h1 : IsPrimitive
      (psiBlock3 (n - 1) (autXYInv3 (autYXInvPow3 q (autXMulYInvPow3 1 (autYXInvPow3 2 gy⁻¹))))) :=
    isPrimitive_aut3 (psiBlock3 (n - 1))
      (isPrimitive_aut3 autXYInv3
        (isPrimitive_aut3 (autYXInvPow3 q)
          (isPrimitive_aut3 (autXMulYInvPow3 1) (isPrimitive_aut3 (autYXInvPow3 2) hgyInv))))
  have heval :
      psiBlock3 (n - 1) (autXYInv3 (autYXInvPow3 q (autXMulYInvPow3 1 (autYXInvPow3 2 gy⁻¹)))) =
        wR3NegMod2 n q := by
    have hs1 : autYXInvPow3 2 gy⁻¹ = gx * gx * gy⁻¹ := by
      simp [autYXInvPow3, autYXInvPowHom3, gx, gy, pow_succ, mul_assoc]
    have hs2 : autXMulYInvPow3 1 (gx * gx * gy⁻¹) = gx * gy⁻¹ * gx * gy⁻¹ * gy⁻¹ := by
      simp [autXMulYInvPow3, autXMulYInvPowHom3, gx, gy, mul_assoc]
    have hs3 : autYXInvPow3 q (gx * gy⁻¹ * gx * gy⁻¹ * gy⁻¹) =
        gx * (gx ^ q * gy⁻¹) * gx * (gx ^ q * gy⁻¹) * (gx ^ q * gy⁻¹) := by
      simp [autYXInvPow3, autYXInvPowHom3, gx, gy, mul_assoc]
    have hs4 : autXYInv3 (gx * (gx ^ q * gy⁻¹) * gx * (gx ^ q * gy⁻¹) * (gx ^ q * gy⁻¹)) =
        (gx * gy⁻¹) * ((gx * gy⁻¹) ^ q * gy⁻¹) *
          (gx * gy⁻¹) * ((gx * gy⁻¹) ^ q * gy⁻¹) * ((gx * gy⁻¹) ^ q * gy⁻¹) := by
      simp [autXYInv3, autXYInvHom3, gx, gy, mul_assoc]
    rw [hs1, hs2, hs3, hs4]
    simp only [map_mul, map_pow, psiBlock3_gx_gy_inv_succ (n - 1), psiBlock3_gy_inv (n - 1)]
    have hn_eq : (n - 1) + 1 = n := by omega
    rw [hn_eq]
    unfold wR3NegMod2
    rw [pow_succ' (wSlope1 n) q]
    group
  rwa [heval] at h1

theorem goodPosWord_wR3NegMod2 {n : ℕ} (hn : 3 ≤ n) (q : ℕ) :
    GoodPosWord (wR3NegMod2 n q) := by
  have hg_nm1 : GoodPosWord (wSlope1 (n - 1)) := by
    have hnm1 : wSlope1 (n - 1) = wSlope1 ((n - 2) + 1) := by congr 1; omega
    rw [hnm1]; exact goodPosWord_wSlope1_succ (n - 2)
  have hg_n : GoodPosWord (wSlope1 n) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [hn_eq]; exact goodPosWord_wSlope1_succ (n - 1)
  unfold wR3NegMod2
  cases q with
  | zero =>
      simp only [pow_zero, Nat.zero_add, pow_one, mul_one]
      exact .mul (.mul (.mul (.mul hg_n hg_nm1) hg_n) hg_nm1) hg_nm1
  | succ j =>
      exact .mul (.mul (.mul (.mul (.mul (goodPosWord_pow_succ hg_n (j + 1)) hg_nm1)
        (goodPosWord_pow_succ hg_n (j + 1))) hg_nm1)
        (goodPosWord_pow_succ hg_n j)) hg_nm1

theorem expSum_wR3NegMod2 {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    expSum 0 (wR3NegMod2 n q) = -3 + (3 * (q : ℤ) + 5) * (n : ℤ) ∧
    expSum 1 (wR3NegMod2 n q) = 3 - (3 * (q : ℤ) + 5) * ((n : ℤ) + 1) := by
  unfold wR3NegMod2
  simp only [expSum_mul, expSum_pow_int3, (expSum_wSlope1 n).1, (expSum_wSlope1 n).2,
    (expSum_wSlope1 (n - 1)).1, (expSum_wSlope1 (n - 1)).2]
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [hcast]; push_cast; constructor <;> ring

private theorem int_mul_eq_one_right3 {c z : ℤ} (h : c * z = 1) : z = 1 ∨ z = -1 := by
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · right
    rcases lt_trichotomy c 0 with _ | rfl | _ <;> [nlinarith; simp at h; nlinarith]
  · simp at h
  · left
    rcases lt_trichotomy c 0 with _ | rfl | _ <;> [nlinarith; simp at h; nlinarith]

/-- **Complete All-`n` `|r| ≤ 3` Primitive Trichotomy (`∀ n ≥ 3`, Arbitrary `t : ℤ`):**
Every primitive word `w : Word 2` with `expSum 0 w = r + n * t`, `expSum 1 w = -r - (n + 1) * t`,
and `|r| ≤ 3` satisfies one of:
1. `n = 3 ∧ (IsConj w gy ∨ IsConj w gy⁻¹)` (`(r, t) = (3, -1)` or `(-3, 1)` at `n = 3`),
2. `IsConj w (gx * gy⁻¹) ∨ IsConj w⁻¹ (gx * gy⁻¹)` (`t = 0, r = ±1`), or
3. `∃ v : Word 2, GoodPosWord v ∧ IsPrimitive v ∧ (IsConj w v ∨ IsConj w⁻¹ v)`. -/
theorem abs_r_le_three_primitive_trichotomy {n : ℕ} (hn : 3 ≤ n)
    {w : Word 2} (hw : IsPrimitive w) {r t : ℤ}
    (he0 : expSum 0 w = r + (n : ℤ) * t)
    (he1 : expSum 1 w = -r - ((n : ℤ) + 1) * t)
    (hr : |r| ≤ 3) :
    (n = 3 ∧ (IsConj w gy ∨ IsConj w gy⁻¹)) ∨
    (IsConj w (gx * gy⁻¹) ∨ IsConj w⁻¹ (gx * gy⁻¹)) ∨
    (∃ v : Word 2, GoodPosWord v ∧ IsPrimitive v ∧ (IsConj w v ∨ IsConj w⁻¹ v)) := by
  have pos_t_case :
      ∀ (u : Word 2) (r' t' : ℤ),
        IsPrimitive u →
        expSum 0 u = r' + (n : ℤ) * t' →
        expSum 1 u = -r' - ((n : ℤ) + 1) * t' →
        |r'| ≤ 3 →
        1 ≤ t' →
        (n = 3 ∧ IsConj u gy⁻¹) ∨
        (∃ v : Word 2, GoodPosWord v ∧ IsPrimitive v ∧ IsConj u v) := by
    intro u r' t' hu hu0 hu1 hr' ht'
    obtain ⟨a, b, hab⟩ := bezout_expSum_of_isPrimitive hu
    have hbez : (a - b) * r' + ((n : ℤ) * (a - b) - b) * t' = 1 := by
      rw [hu0, hu1] at hab; linarith
    have hr'_bds := abs_le.mp hr'
    have hr'_cases :
        r' = -3 ∨ r' = -2 ∨ r' = -1 ∨ r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 := by omega
    rcases hr'_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have ht_mod3 : t' % 3 = 1 ∨ t' % 3 = 2 := by
        have hlt3 : t' % 3 < 3 := Int.emod_lt_of_pos t' (by decide)
        have hge0 : 0 ≤ t' % 3 := Int.emod_nonneg t' (by decide)
        by_cases h0 : t' % 3 = 0
        · exfalso
          obtain ⟨q0, hq0⟩ : ∃ q0 : ℤ, t' = 3 * q0 := ⟨t' / 3, by omega⟩
          rw [hq0] at hbez
          have h3 : 3 * (-(a - b) + ((n : ℤ) * (a - b) - b) * q0) = 1 := by linarith
          omega
        · omega
      by_cases ht1 : t' = 1
      · by_cases hn3 : n = 3
        · left; refine ⟨hn3, ?_⟩
          have hgyInv : IsPrimitive gy⁻¹ := isPrimitive_inv ⟨autSwapXY, by simp [autSwapXY_gx]⟩
          apply primitive_conj_of_expSum u gy⁻¹ hu hgyInv
          · rw [hu0, ht1, hn3]; simp [gy, expSum_inv, expSum_of]
          · rw [hu1, ht1, hn3]; simp [gy, expSum_inv, expSum_of]
        · right
          have hn4 : 4 ≤ n := by omega
          have hg : GoodPosWord (wSlope1 (n - 3)) := by
            have hrew : wSlope1 (n - 3) = wSlope1 ((n - 4) + 1) := by congr 1; omega
            rw [hrew]; exact goodPosWord_wSlope1_succ (n - 4)
          refine ⟨wSlope1 (n - 3), hg, isPrimitive_wSlope1 (n - 3), ?_⟩
          apply primitive_conj_of_expSum u (wSlope1 (n - 3)) hu (isPrimitive_wSlope1 (n - 3))
          · rw [hu0, ht1, (expSum_wSlope1 (n - 3)).1]; omega
          · rw [hu1, ht1, (expSum_wSlope1 (n - 3)).2]; omega
      · by_cases ht2 : t' = 2
        · right
          have hg : GoodPosWord (wPos (n - 2)) := by
            have hrew : wPos (n - 2) = wPos ((n - 3) + 1) := by congr 1; omega
            rw [hrew]; exact goodPosWord_wPos_succ (n - 3)
          refine ⟨wPos (n - 2), hg, isPrimitive_wPos (n - 2), ?_⟩
          apply primitive_conj_of_expSum u (wPos (n - 2)) hu (isPrimitive_wPos (n - 2))
          · rw [hu0, ht2, (expSum_wPos (n - 2)).1]; omega
          · rw [hu1, ht2, (expSum_wPos (n - 2)).2]; omega
        · right
          rcases ht_mod3 with hm1 | hm2
          · obtain ⟨q, hq⟩ : ∃ q : ℕ, t' = 3 * (q : ℤ) + 4 :=
              ⟨((t' - 4) / 3).toNat, by omega⟩
            refine ⟨wR3NegMod1 n q, goodPosWord_wR3NegMod1 hn q,
              isPrimitive_wR3NegMod1 (by omega) q, ?_⟩
            apply primitive_conj_of_expSum u (wR3NegMod1 n q) hu (isPrimitive_wR3NegMod1 (by omega) q)
            · rw [hu0, hq, (expSum_wR3NegMod1 (by omega) q).1]; ring
            · rw [hu1, hq, (expSum_wR3NegMod1 (by omega) q).2]; ring
          · obtain ⟨q, hq⟩ : ∃ q : ℕ, t' = 3 * (q : ℤ) + 5 :=
              ⟨((t' - 5) / 3).toNat, by omega⟩
            refine ⟨wR3NegMod2 n q, goodPosWord_wR3NegMod2 hn q,
              isPrimitive_wR3NegMod2 (by omega) q, ?_⟩
            apply primitive_conj_of_expSum u (wR3NegMod2 n q) hu (isPrimitive_wR3NegMod2 (by omega) q)
            · rw [hu0, hq, (expSum_wR3NegMod2 (by omega) q).1]; ring
            · rw [hu1, hq, (expSum_wR3NegMod2 (by omega) q).2]; ring
    · right
      have ht_odd : t' % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one t' with h0 | h1
        · exfalso
          obtain ⟨q0, hq0⟩ : ∃ q0 : ℤ, t' = 2 * q0 := ⟨t' / 2, by omega⟩
          rw [hq0] at hbez
          have h2 : 2 * (-(a - b) + ((n : ℤ) * (a - b) - b) * q0) = 1 := by linarith
          omega
        · exact h1
      obtain ⟨q, hq⟩ : ∃ q : ℕ, t' = 2 * (q : ℤ) + 1 := ⟨((t' - 1) / 2).toNat, by omega⟩
      cases q with
      | zero =>
          have ht1 : t' = 1 := by omega
          have hg : GoodPosWord (wSlope1 (n - 2)) := by
            have hrew : wSlope1 (n - 2) = wSlope1 ((n - 3) + 1) := by congr 1; omega
            rw [hrew]; exact goodPosWord_wSlope1_succ (n - 3)
          refine ⟨wSlope1 (n - 2), hg, isPrimitive_wSlope1 (n - 2), ?_⟩
          apply primitive_conj_of_expSum u (wSlope1 (n - 2)) hu (isPrimitive_wSlope1 (n - 2))
          · rw [hu0, ht1, (expSum_wSlope1 (n - 2)).1]; omega
          · rw [hu1, ht1, (expSum_wSlope1 (n - 2)).2]; omega
      | succ j =>
          refine ⟨wR2NegSucc n j, goodPosWord_wR2NegSucc hn j,
            isPrimitive_wR2NegSucc (by omega) j, ?_⟩
          apply primitive_conj_of_expSum u (wR2NegSucc n j) hu (isPrimitive_wR2NegSucc (by omega) j)
          · rw [hu0, hq, (expSum_wR2NegSucc (by omega) j).1]; push_cast; ring
          · rw [hu1, hq, (expSum_wR2NegSucc (by omega) j).2]; push_cast; ring
    · right
      obtain ⟨m, hm⟩ : ∃ m : ℕ, t' = (m : ℤ) + 1 := ⟨(t' - 1).toNat, by omega⟩
      refine ⟨wR1Neg n m, goodPosWord_wR1Neg hn m, isPrimitive_wR1Neg (by omega) m, ?_⟩
      apply primitive_conj_of_expSum u (wR1Neg n m) hu (isPrimitive_wR1Neg (by omega) m)
      · rw [hu0, hm, (expSum_wR1Neg (by omega) m).1]; ring
      · rw [hu1, hm, (expSum_wR1Neg (by omega) m).2]; ring
    · right
      have ht1_or : t' = 1 ∨ t' = -1 :=
        int_mul_eq_one_right3 (by linarith : ((n : ℤ) * (a - b) - b) * t' = 1)
      have ht1 : t' = 1 := by omega
      have hg : GoodPosWord (wSlope1 n) := by
        have hrew : wSlope1 n = wSlope1 ((n - 1) + 1) := by congr 1; omega
        rw [hrew]; exact goodPosWord_wSlope1_succ (n - 1)
      refine ⟨wSlope1 n, hg, isPrimitive_wSlope1 n, ?_⟩
      apply primitive_conj_of_expSum u (wSlope1 n) hu (isPrimitive_wSlope1 n)
      · rw [hu0, ht1, (expSum_wSlope1 n).1]; ring
      · rw [hu1, ht1, (expSum_wSlope1 n).2]; ring
    · right
      obtain ⟨m, hm⟩ : ∃ m : ℕ, t' = (m : ℤ) + 1 := ⟨(t' - 1).toNat, by omega⟩
      refine ⟨wR1Pos n m, goodPosWord_wR1Pos hn m, isPrimitive_wR1Pos n m, ?_⟩
      apply primitive_conj_of_expSum u (wR1Pos n m) hu (isPrimitive_wR1Pos n m)
      · rw [hu0, hm, (expSum_wR1Pos n m).1]; ring
      · rw [hu1, hm, (expSum_wR1Pos n m).2]; ring
    · right
      have ht_odd : t' % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one t' with h0 | h1
        · exfalso
          obtain ⟨q0, hq0⟩ : ∃ q0 : ℤ, t' = 2 * q0 := ⟨t' / 2, by omega⟩
          rw [hq0] at hbez
          have h2 : 2 * ((a - b) + ((n : ℤ) * (a - b) - b) * q0) = 1 := by linarith
          omega
        · exact h1
      obtain ⟨q, hq⟩ : ∃ q : ℕ, t' = 2 * (q : ℤ) + 1 := ⟨((t' - 1) / 2).toNat, by omega⟩
      refine ⟨wR2Pos n q, goodPosWord_wR2Pos hn q, isPrimitive_wR2Pos n q, ?_⟩
      apply primitive_conj_of_expSum u (wR2Pos n q) hu (isPrimitive_wR2Pos n q)
      · rw [hu0, hq, (expSum_wR2Pos n q).1]; ring
      · rw [hu1, hq, (expSum_wR2Pos n q).2]; ring
    · right
      have ht_mod3 : t' % 3 = 1 ∨ t' % 3 = 2 := by
        have hlt3 : t' % 3 < 3 := Int.emod_lt_of_pos t' (by decide)
        have hge0 : 0 ≤ t' % 3 := Int.emod_nonneg t' (by decide)
        by_cases h0 : t' % 3 = 0
        · exfalso
          obtain ⟨q0, hq0⟩ : ∃ q0 : ℤ, t' = 3 * q0 := ⟨t' / 3, by omega⟩
          rw [hq0] at hbez
          have h3 : 3 * ((a - b) + ((n : ℤ) * (a - b) - b) * q0) = 1 := by linarith
          omega
        · omega
      rcases ht_mod3 with hm1 | hm2
      · obtain ⟨q, hq⟩ : ∃ q : ℕ, t' = 3 * (q : ℤ) + 1 := ⟨((t' - 1) / 3).toNat, by omega⟩
        refine ⟨wR3PosMod1 n q, goodPosWord_wR3PosMod1 hn q, isPrimitive_wR3PosMod1 n q, ?_⟩
        apply primitive_conj_of_expSum u (wR3PosMod1 n q) hu (isPrimitive_wR3PosMod1 n q)
        · rw [hu0, hq, (expSum_wR3PosMod1 n q).1]; ring
        · rw [hu1, hq, (expSum_wR3PosMod1 n q).2]; ring
      · obtain ⟨q, hq⟩ : ∃ q : ℕ, t' = 3 * (q : ℤ) + 2 := ⟨((t' - 2) / 3).toNat, by omega⟩
        refine ⟨wR3PosMod2 n q, goodPosWord_wR3PosMod2 hn q, isPrimitive_wR3PosMod2 n q, ?_⟩
        apply primitive_conj_of_expSum u (wR3PosMod2 n q) hu (isPrimitive_wR3PosMod2 n q)
        · rw [hu0, hq, (expSum_wR3PosMod2 n q).1]; ring
        · rw [hu1, hq, (expSum_wR3PosMod2 n q).2]; ring
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hinv := pos_t_case w⁻¹ (-r) (-t) (isPrimitive_inv hw)
      (by rw [expSum_inv, he0]; ring) (by rw [expSum_inv, he1]; ring) (by rwa [abs_neg]) (by omega)
    rcases hinv with ⟨hn3, hc_inv⟩ | ⟨v, hgv, hpv, hcv⟩
    · left
      refine ⟨hn3, Or.inl ?_⟩
      obtain ⟨c, hc⟩ := isConj_iff.mp hc_inv
      refine isConj_iff.mpr ⟨c, ?_⟩
      have h1 : (c * w⁻¹ * c⁻¹)⁻¹ = (gy⁻¹)⁻¹ := congrArg Inv.inv hc
      simpa [mul_inv_rev, mul_assoc] using h1
    · exact Or.inr (Or.inr ⟨v, hgv, hpv, Or.inr hcv⟩)
  · obtain ⟨a, b, hab⟩ := bezout_expSum_of_isPrimitive hw
    have hr_unit : r = 1 ∨ r = -1 := by
      apply int_mul_eq_one_right3 (c := a - b)
      rw [he0, he1] at hab; linarith
    rcases hr_unit with rfl | rfl
    · right; left; left
      apply primitive_conj_of_expSum w (gx * gy⁻¹) hw isPrimitive_gx_mul_gyInv
      · rw [he0]; simp [gx, gy, expSum_mul, expSum_inv, expSum_of]
      · rw [he1]; simp [gx, gy, expSum_mul, expSum_inv, expSum_of]
    · right; left; right
      apply primitive_conj_of_expSum w⁻¹ (gx * gy⁻¹) (isPrimitive_inv hw) isPrimitive_gx_mul_gyInv
      · rw [expSum_inv, he0]; simp [gx, gy, expSum_mul, expSum_inv, expSum_of]
      · rw [expSum_inv, he1]; simp [gx, gy, expSum_mul, expSum_inv, expSum_of]
  · rcases pos_t_case w r t hw he0 he1 hr (by omega) with ⟨hn3, hc⟩ | ⟨v, hgv, hpv, hcv⟩
    · exact Or.inl ⟨hn3, Or.inr hc⟩
    · exact Or.inr (Or.inr ⟨v, hgv, hpv, Or.inl hcv⟩)

/-- `(4, -7)` (`r = -5, t = 3` on `AK(3)`): `wSlope1 2 * wSlope1 1 * wSlope1 1`. -/
def wAb4_7 : Word 2 := wR2NegSucc 2 0

theorem isPrimitive_wAb4_7 : IsPrimitive wAb4_7 := isPrimitive_wR2NegSucc (by decide) 0

theorem expSum_wAb4_7 : expSum 0 wAb4_7 = 4 ∧ expSum 1 wAb4_7 = -7 := by
  have h := expSum_wR2NegSucc (n := 2) (by decide) 0
  unfold wAb4_7; norm_num at h; exact h

/-- `(5, -8)` (`r = -4, t = 3` on `AK(3)`): `wSlope1 2 * wSlope1 2 * wSlope1 1`. -/
def wAb5_8 : Word 2 := wR1Neg 2 2

theorem isPrimitive_wAb5_8 : IsPrimitive wAb5_8 := isPrimitive_wR1Neg (by decide) 2

theorem expSum_wAb5_8 : expSum 0 wAb5_8 = 5 ∧ expSum 1 wAb5_8 = -8 := by
  have h := expSum_wR1Neg (n := 2) (by decide) 2
  unfold wAb5_8; norm_num at h; exact h

/-- `(8, -11)` (`r = -4, t = 3` on `AK(4)`, `r = -1, t = 3` on `AK(3)`): `wSlope1 3 * wSlope1 3 * wSlope1 2`. -/
def wAb8_11 : Word 2 := wR1Neg 3 2

theorem isPrimitive_wAb8_11 : IsPrimitive wAb8_11 := isPrimitive_wR1Neg (by decide) 2

theorem expSum_wAb8_11 : expSum 0 wAb8_11 = 8 ∧ expSum 1 wAb8_11 = -11 := by
  have h := expSum_wR1Neg (n := 3) (by decide) 2
  unfold wAb8_11; norm_num at h; exact h

/-- `(13, -16)` (`r = 4, t = 3` on `AK(3)`, `r = 1, t = 3` on `AK(4)`): `wR1Pos 4 2`. -/
def wAb13_16 : Word 2 := wR1Pos 4 2

theorem isPrimitive_wAb13_16 : IsPrimitive wAb13_16 := isPrimitive_wR1Pos 4 2

theorem expSum_wAb13_16 : expSum 0 wAb13_16 = 13 ∧ expSum 1 wAb13_16 = -16 := by
  have h := expSum_wR1Pos 4 2
  unfold wAb13_16; omega

/-- `(16, -19)` (`r = 4, t = 3` on `AK(4)`): `wR1Pos 5 2`. -/
def wAb16_19 : Word 2 := wR1Pos 5 2

theorem isPrimitive_wAb16_19 : IsPrimitive wAb16_19 := isPrimitive_wR1Pos 5 2

theorem expSum_wAb16_19 : expSum 0 wAb16_19 = 16 ∧ expSum 1 wAb16_19 = -19 := by
  have h := expSum_wR1Pos 5 2
  unfold wAb16_19; omega

/-- `(17, -20)` (`r = 5, t = 3` on `AK(4)`): `((gx * gy⁻¹)^2 * wSlope1 4)^2 * ((gx * gy⁻¹) * wSlope1 4)`. -/
def wAb17_20 : Word 2 :=
  ((gx * gy⁻¹) ^ 2 * wSlope1 4) * ((gx * gy⁻¹) ^ 2 * wSlope1 4) * ((gx * gy⁻¹) * wSlope1 4)

theorem isPrimitive_wAb17_20 : IsPrimitive wAb17_20 := by
  have hgx : IsPrimitive gx := ⟨MulEquiv.refl (Word 2), rfl⟩
  have h1 : IsPrimitive
      (psiBlock3 4 (autYXInvPow3 1 (autXMulYInvPow3 1 (autYXInvPow3 1 (autXMulYInvPow3 1 gx))))) :=
    isPrimitive_aut3 (psiBlock3 4)
      (isPrimitive_aut3 (autYXInvPow3 1)
        (isPrimitive_aut3 (autXMulYInvPow3 1)
          (isPrimitive_aut3 (autYXInvPow3 1) (isPrimitive_aut3 (autXMulYInvPow3 1) hgx))))
  have heval :
      psiBlock3 4 (autYXInvPow3 1 (autXMulYInvPow3 1 (autYXInvPow3 1 (autXMulYInvPow3 1 gx)))) =
        wAb17_20 := by
    have hs1 : autXMulYInvPow3 1 gx = gx * gy⁻¹ := by
      simp [autXMulYInvPow3, autXMulYInvPowHom3, gx, gy]
    have hs2 : autYXInvPow3 1 (gx * gy⁻¹) = gx * gx * gy⁻¹ := by
      simp [autYXInvPow3, autYXInvPowHom3, gx, gy, mul_assoc]
    have hs3 : autXMulYInvPow3 1 (gx * gx * gy⁻¹) = (gx * gy⁻¹) * (gx * gy⁻¹) * gy⁻¹ := by
      simp [autXMulYInvPow3, autXMulYInvPowHom3, gx, gy, mul_assoc]
    have hs4 : autYXInvPow3 1 ((gx * gy⁻¹) * (gx * gy⁻¹) * gy⁻¹) =
        (gx * gx * gy⁻¹) * (gx * gx * gy⁻¹) * (gx * gy⁻¹) := by
      simp [autYXInvPow3, autYXInvPowHom3, gx, gy, mul_assoc]
    rw [hs1, hs2, hs3, hs4]
    simp only [map_mul, psiBlock3_gx 4, psiBlock3_gy_inv 4]
    unfold wAb17_20
    rw [sq (gx * gy⁻¹)]
  rwa [heval] at h1

theorem expSum_wAb17_20 : expSum 0 wAb17_20 = 17 ∧ expSum 1 wAb17_20 = -20 := by
  unfold wAb17_20
  simp only [expSum_mul, expSum_pow_int3, expSum_inv, expSum_of, gx, gy,
    (expSum_wSlope1 4).1, (expSum_wSlope1 4).2]
  constructor <;> norm_num

end AKnThreeRTrichotomy
