import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Choose.Sum

/-! The defining relations of the power family force both generators to be the identity. -/
namespace PowerRelations

private theorem no_gt_one_dvd_pow_two_sub_one {d : ℕ} (hd : 1 ≤ d) (hdvd : d ∣ 2 ^ d - 1) : d = 1 := by
  by_contra hne1
  have hd2 : 2 ≤ d := by omega
  let q := d.minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime hne1
  have hq_dvd_d : q ∣ d := Nat.minFac_dvd d
  have hq_dvd_pow : q ∣ 2 ^ d - 1 := dvd_trans hq_dvd_d hdvd
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at hq_dvd_pow
    have hd1 : 1 ≤ d := hd
    rcases Nat.exists_eq_add_of_le hd1 with ⟨k, rfl⟩
    have heven : 2 ∣ 2 ^ (1 + k) := ⟨2 ^ k, by rw [pow_add, pow_one]⟩
    have hpos : 1 ≤ 2 ^ (1 + k) := Nat.one_le_pow _ _ (by decide)
    omega
  have hq_gt2 : 2 < q := by have := hq_prime.two_le; omega
  have hq_odd : ¬ 2 ∣ q := by
    intro h2
    rcases hq_prime.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
  let m : ℕ := (q + 1) / 2
  have hm_eq : 2 * m = q + 1 := by omega
  haveI : NeZero q := ⟨by omega⟩
  have hmul : (2 : ZMod q) * (m : ZMod q) = 1 := by
    calc (2 : ZMod q) * (m : ZMod q)
        = ((2 * m : ℕ) : ZMod q) := by push_cast; ring
      _ = ((q + 1 : ℕ) : ZMod q) := by rw [hm_eq]
      _ = (q : ZMod q) + 1 := by push_cast; ring
      _ = 1 := by rw [ZMod.natCast_self, zero_add]
  let u : (ZMod q)ˣ := ⟨2, m, hmul, by rw [mul_comm]; exact hmul⟩
  have hpow_d : (2 : ZMod q) ^ d = 1 := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hmod : ((2 ^ d - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd_pow
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hmod
    exact sub_eq_zero.mp hmod
  have hu_pow : u ^ d = 1 := Units.ext (by simpa [u] using hpow_d)
  let r := orderOf u
  have hr_dvd_d : r ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hu_pow
  have hr_dvd_card : r ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
  have hcard_lt : Fintype.card (ZMod q)ˣ < q := by
    have himg : (Finset.univ.image (Units.val : (ZMod q)ˣ → ZMod q)).card = Fintype.card (ZMod q)ˣ :=
      Finset.card_image_of_injective _ (fun _ _ => Units.ext)
    have hss : Finset.univ.image (Units.val : (ZMod q)ˣ → ZMod q) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have h0 : (0 : ZMod q) ∈ Finset.univ.image (Units.val : (ZMod q)ˣ → ZMod q) := by
        rw [heq]; exact Finset.mem_univ 0
      rcases Finset.mem_image.mp h0 with ⟨v, _, hv⟩
      have h10 : (1 : ZMod q) = 0 := by
        calc (1 : ZMod q) = (v : ZMod q) * ↑v⁻¹ := v.val_inv.symm
          _ = 0 := by rw [hv, zero_mul]
      have hqd1 : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by rw [Nat.cast_one]; exact h10)
      have : q ≤ 1 := Nat.le_of_dvd (by decide) hqd1
      omega
    have hlt := Finset.card_lt_card hss
    rw [himg, Finset.card_univ, ZMod.card] at hlt
    exact hlt
  have hcard_pos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
  have hr_le : r ≤ Fintype.card (ZMod q)ˣ := Nat.le_of_dvd hcard_pos hr_dvd_card
  have hr_eq1 : r = 1 := by
    by_contra hr_ne1
    by_cases hr0 : r = 0
    · rw [hr0, zero_dvd_iff] at hr_dvd_d; omega
    · have hmin : q ≤ r := Nat.minFac_le_of_dvd (by omega) hr_dvd_d
      omega
  have hu_eq1 : u = 1 := by
    have h := pow_orderOf_eq_one u
    simpa [r, hr_eq1] using h
  have h2_eq1 : (2 : ZMod q) = 1 := congrArg Units.val hu_eq1
  have h1_eq0 : (1 : ZMod q) = 0 := by
    have : (1 + 1 : ZMod q) = 1 + 0 := by simpa [one_add_one_eq_two] using h2_eq1
    exact add_left_cancel this
  have hqd1 : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by rw [Nat.cast_one]; exact h1_eq0)
  have : q ≤ 1 := Nat.le_of_dvd (by decide) hqd1
  omega

theorem power_group_relations_trivial {G : Type*} [Group G] (p y : G) {s n : ℕ}
    (hs : 1 ≤ s) (hn : 1 ≤ n)
    (h1 : p * (y⁻¹) ^ s * (p⁻¹) ^ 2 * y ^ s = 1)
    (h2 : (p * y * p⁻¹) * y ^ n * ((p * y * p⁻¹)⁻¹) ^ 2 * (y⁻¹) ^ n = 1) :
    p = 1 ∧ y = 1 := by
  have _ := hn
  set B : G := y ^ s
  set a : G := p * y * p⁻¹
  have hBp : B * p * B⁻¹ = p ^ 2 := by
    have : p * B⁻¹ * (p⁻¹) ^ 2 * B = 1 := by simpa [B, inv_pow] using h1
    calc B * p * B⁻¹
        = B * (p * B⁻¹ * (p⁻¹) ^ 2 * B)⁻¹ * p * B⁻¹ := by rw [this, inv_one, mul_one]
      _ = p ^ 2 := by group
  have hBp_pow : ∀ m : ℕ, B * p ^ m * B⁻¹ = p ^ (2 * m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      calc B * p ^ (m + 1) * B⁻¹
          = (B * p ^ m * B⁻¹) * (B * p * B⁻¹) := by rw [pow_succ]; group
        _ = p ^ (2 * m) * p ^ 2 := by rw [ih, hBp]
        _ = p ^ (2 * (m + 1)) := by rw [← pow_add]; congr 1
  have hBpow_p : ∀ k m : ℕ, B ^ k * p ^ m * (B ^ k)⁻¹ = p ^ (2 ^ k * m) := by
    intro k; induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      calc B ^ (k + 1) * p ^ m * (B ^ (k + 1))⁻¹
          = B ^ k * (B * p ^ m * B⁻¹) * (B ^ k)⁻¹ := by rw [pow_succ']; group
        _ = B ^ k * p ^ (2 * m) * (B ^ k)⁻¹ := by rw [hBp_pow]
        _ = p ^ (2 ^ k * (2 * m)) := ih (2 * m)
        _ = p ^ (2 ^ (k + 1) * m) := by congr 1; ring
  have has_B : a ^ s = p⁻¹ * B := by
    have hapow : ∀ t : ℕ, a ^ t = p * y ^ t * p⁻¹ := by
      dsimp only [a]
      intro t; induction t with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ih]; group
    rw [hapow s]
    calc p * B * p⁻¹
        = p⁻¹ * (p ^ 2) * B * p⁻¹ := by group
      _ = p⁻¹ * (B * p * B⁻¹) * B * p⁻¹ := by rw [← hBp]
      _ = p⁻¹ * B := by group
  have has_pow : ∀ k : ℕ, (a ^ s) ^ k = (p ^ (2 ^ k - 1))⁻¹ * B ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, has_B]
      have hcomm : B ^ k * p⁻¹ * (B ^ k)⁻¹ = (p ^ (2 ^ k))⁻¹ := by
        calc B ^ k * p⁻¹ * (B ^ k)⁻¹
            = (B ^ k * p ^ 1 * (B ^ k)⁻¹)⁻¹ := by group
          _ = (p ^ (2 ^ k))⁻¹ := by rw [hBpow_p k 1, mul_one]
      have hsub : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      calc (p ^ (2 ^ k - 1))⁻¹ * B ^ k * (p⁻¹ * B)
          = (p ^ (2 ^ k - 1))⁻¹ * (B ^ k * p⁻¹ * (B ^ k)⁻¹) * B ^ (k + 1) := by rw [pow_succ]; group
        _ = (p ^ (2 ^ k - 1))⁻¹ * (p ^ (2 ^ k))⁻¹ * B ^ (k + 1) := by rw [hcomm]
        _ = (p ^ (2 ^ k + (2 ^ k - 1)))⁻¹ * B ^ (k + 1) := by rw [pow_add]; group
        _ = (p ^ (2 ^ (k + 1) - 1))⁻¹ * B ^ (k + 1) := by rw [hsub]
  have hyna : (y ^ n)⁻¹ * a * y ^ n = a ^ 2 := by
    have : a * y ^ n * (a⁻¹) ^ 2 * (y ^ n)⁻¹ = 1 := by simpa [inv_pow] using h2
    calc (y ^ n)⁻¹ * a * y ^ n
        = (y ^ n)⁻¹ * (a * y ^ n * (a⁻¹) ^ 2 * (y ^ n)⁻¹)⁻¹ * a * y ^ n := by rw [this, inv_one, mul_one]
      _ = a ^ 2 := by group
  have hyn_pow : ∀ m : ℕ, (y ^ n)⁻¹ * a ^ m * y ^ n = a ^ (2 * m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      calc (y ^ n)⁻¹ * a ^ (m + 1) * y ^ n
          = ((y ^ n)⁻¹ * a ^ m * y ^ n) * ((y ^ n)⁻¹ * a * y ^ n) := by rw [pow_succ]; group
        _ = a ^ (2 * m) * a ^ 2 := by rw [ih, hyna]
        _ = a ^ (2 * (m + 1)) := by rw [← pow_add]; congr 1
  have hykn : ∀ k m : ℕ, (y ^ (k * n))⁻¹ * a ^ m * y ^ (k * n) = a ^ (2 ^ k * m) := by
    intro k; induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      have hexp : (k + 1) * n = n + k * n := by ring
      calc (y ^ ((k + 1) * n))⁻¹ * a ^ m * y ^ ((k + 1) * n)
          = (y ^ (k * n))⁻¹ * ((y ^ n)⁻¹ * a ^ m * y ^ n) * y ^ (k * n) := by rw [hexp, pow_add]; group
        _ = (y ^ (k * n))⁻¹ * a ^ (2 * m) * y ^ (k * n) := by rw [hyn_pow]
        _ = a ^ (2 ^ k * (2 * m)) := ih (2 * m)
        _ = a ^ (2 ^ (k + 1) * m) := by congr 1; ring
  have hBn_as : (B ^ n)⁻¹ * (a ^ s) * B ^ n = (a ^ s) ^ (2 ^ s) := by
    have hBny : B ^ n = y ^ (s * n) := by dsimp only [B]; rw [← pow_mul]
    rw [hBny, hykn s s, ← pow_mul, mul_comm s (2 ^ s)]
  have hconj_eq : B ^ n * ((a ^ s) ^ (2 ^ s)) * (B ^ n)⁻¹ = a ^ s := by
    rw [← hBn_as]; group
  rw [has_pow (2 ^ s), has_B] at hconj_eq
  have hconj_lhs : B ^ n * ((p ^ (2 ^ (2 ^ s) - 1))⁻¹ * B ^ (2 ^ s)) * (B ^ n)⁻¹ =
      (p ^ (2 ^ n * (2 ^ (2 ^ s) - 1)))⁻¹ * B ^ (2 ^ s) := by
    have hc : B ^ n * (p ^ (2 ^ (2 ^ s) - 1))⁻¹ * (B ^ n)⁻¹ =
        (p ^ (2 ^ n * (2 ^ (2 ^ s) - 1)))⁻¹ := by
      calc B ^ n * (p ^ (2 ^ (2 ^ s) - 1))⁻¹ * (B ^ n)⁻¹
          = (B ^ n * p ^ (2 ^ (2 ^ s) - 1) * (B ^ n)⁻¹)⁻¹ := by group
        _ = (p ^ (2 ^ n * (2 ^ (2 ^ s) - 1)))⁻¹ := by rw [hBpow_p]
    have hcommB : B ^ n * B ^ (2 ^ s) * (B ^ n)⁻¹ = B ^ (2 ^ s) := by
      rw [← pow_add, add_comm n (2 ^ s), pow_add]; group
    calc B ^ n * ((p ^ (2 ^ (2 ^ s) - 1))⁻¹ * B ^ (2 ^ s)) * (B ^ n)⁻¹
        = (B ^ n * (p ^ (2 ^ (2 ^ s) - 1))⁻¹ * (B ^ n)⁻¹) * (B ^ n * B ^ (2 ^ s) * (B ^ n)⁻¹) := by group
      _ = (p ^ (2 ^ n * (2 ^ (2 ^ s) - 1)))⁻¹ * B ^ (2 ^ s) := by rw [hc, hcommB]
  rw [hconj_lhs] at hconj_eq
  let M : ℕ := 2 ^ n * (2 ^ (2 ^ s) - 1) - 1
  have h2s_ge2 : 2 ≤ 2 ^ s := by
    rcases Nat.exists_eq_add_of_le hs with ⟨k, rfl⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [pow_add, pow_one]; omega
  have h22s_ge4 : 4 ≤ 2 ^ (2 ^ s) := by
    rcases Nat.exists_eq_add_of_le h2s_ge2 with ⟨k, hk⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [hk, pow_add]; omega
  have h2n_ge2 : 2 ≤ 2 ^ n := by
    rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [pow_add, pow_one]; omega
  have hsub3 : 3 ≤ 2 ^ (2 ^ s) - 1 := by omega
  have hprod_ge6 : 6 ≤ 2 ^ n * (2 ^ (2 ^ s) - 1) := by nlinarith
  have hM_add1 : M + 1 = 2 ^ n * (2 ^ (2 ^ s) - 1) := by dsimp [M]; omega
  have hB_comm0 : B * B ^ (2 ^ s - 1) = B ^ (2 ^ s - 1) * B := by
    rw [← pow_succ', pow_succ]
  have hpM_eq_B : p ^ M = B ^ (2 ^ s - 1) := by
    have hsplit_p : p ^ (2 ^ n * (2 ^ (2 ^ s) - 1)) = p ^ M * p := by
      rw [← hM_add1, pow_succ]
    have hsub_s : 2 ^ s - 1 + 1 = 2 ^ s := by omega
    have hsplit_B : B ^ (2 ^ s) = B * B ^ (2 ^ s - 1) := by
      conv_lhs => rw [← hsub_s, pow_succ']
    rw [hsplit_p, hsplit_B] at hconj_eq
    calc p ^ M
        = (p ^ M * p) * (p⁻¹ * B) * B⁻¹ := by group
      _ = (p ^ M * p) * ((p ^ M * p)⁻¹ * (B * B ^ (2 ^ s - 1))) * B⁻¹ := by rw [← hconj_eq]
      _ = (B * B ^ (2 ^ s - 1)) * B⁻¹ := by group
      _ = (B ^ (2 ^ s - 1) * B) * B⁻¹ := by rw [hB_comm0]
      _ = B ^ (2 ^ s - 1) := by group
  have hpM_idemp : (p ^ M) ^ 2 = p ^ M := by
    calc (p ^ M) ^ 2
        = p ^ (2 * M) := by rw [← pow_mul, mul_comm]
      _ = B * p ^ M * B⁻¹ := (hBp_pow M).symm
      _ = (B * B ^ (2 ^ s - 1)) * B⁻¹ := by rw [hpM_eq_B]
      _ = (B ^ (2 ^ s - 1) * B) * B⁻¹ := by rw [hB_comm0]
      _ = B ^ (2 ^ s - 1) := by group
      _ = p ^ M := hpM_eq_B.symm
  have hpM_one : p ^ M = 1 := by
    calc p ^ M = (p ^ M)⁻¹ * (p ^ M) ^ 2 := by rw [pow_two]; group
      _ = (p ^ M)⁻¹ * p ^ M := by rw [hpM_idemp]
      _ = 1 := inv_mul_cancel _
  have hB_fin : y ^ (s * (2 ^ s - 1)) = 1 := by
    rw [pow_mul]
    change B ^ (2 ^ s - 1) = 1
    rw [← hpM_eq_B, hpM_one]
  have hs_sub_pos : 1 ≤ 2 ^ s - 1 := by omega
  have hexp_pos : 0 < s * (2 ^ s - 1) := Nat.mul_pos hs hs_sub_pos
  have hy_fin : IsOfFinOrder y := isOfFinOrder_iff_pow_eq_one.mpr ⟨s * (2 ^ s - 1), hexp_pos, hB_fin⟩
  have ha_fin : IsOfFinOrder a := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨s * (2 ^ s - 1), hexp_pos, ?_⟩
    have : a ^ (s * (2 ^ s - 1)) = p * y ^ (s * (2 ^ s - 1)) * p⁻¹ := by
      dsimp only [a]
      generalize s * (2 ^ s - 1) = E
      induction E with
      | zero => simp
      | succ E ih => rw [pow_succ, pow_succ, ih]; group
    rw [this, hB_fin]; group
  let d := orderOf a
  have hd_pos : 1 ≤ d := orderOf_pos_iff.mpr ha_fin
  have had_one : a ^ d = 1 := pow_orderOf_eq_one a
  have ha2d_eq_a : a ^ (2 ^ d) = a := by
    have h := hykn d 1
    rw [mul_one, pow_one] at h
    have hydn : y ^ (d * n) = 1 := by
      have had_p : p * y ^ d * p⁻¹ = 1 := by
        have : a ^ d = p * y ^ d * p⁻¹ := by
          dsimp only [a]; clear had_one; induction d with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_succ, ih]; group
        rwa [← this]
      have hyd : y ^ d = 1 := by
        calc y ^ d = p⁻¹ * (p * y ^ d * p⁻¹) * p := by group
          _ = 1 := by rw [had_p]; group
      rw [pow_mul, hyd, one_pow]
    rw [hydn] at h
    simpa using h.symm
  have hd_dvd : d ∣ 2 ^ d - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have h1pow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hsplit : 2 ^ d - 1 + 1 = 2 ^ d := by omega
    calc a ^ (2 ^ d - 1)
        = a ^ (2 ^ d - 1) * a * a⁻¹ := by group
      _ = a ^ (2 ^ d) * a⁻¹ := by rw [← pow_succ, hsplit]
      _ = a * a⁻¹ := by rw [ha2d_eq_a]
      _ = 1 := mul_inv_cancel a
  have hd1 : d = 1 := no_gt_one_dvd_pow_two_sub_one hd_pos hd_dvd
  have ha1 : a = 1 := by simpa [d, hd1] using had_one
  have hy1 : y = 1 := by
    calc y = p⁻¹ * a * p := by dsimp [a]; group
      _ = 1 := by rw [ha1]; group
  have hB1 : B = 1 := by dsimp [B]; rw [hy1, one_pow]
  have hp2 : p ^ 2 = p := by simpa [hB1] using hBp.symm
  have hp1 : p = 1 := by
    calc p = p⁻¹ * p ^ 2 := by rw [pow_two]; group
      _ = p⁻¹ * p := by rw [hp2]
      _ = 1 := inv_mul_cancel p
  exact ⟨hp1, hy1⟩

end PowerRelations
