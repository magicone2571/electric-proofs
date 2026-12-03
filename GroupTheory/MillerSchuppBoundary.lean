import MillerSchupp
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group

/-! The exponent lattice and the conjugacy collision on its boundary. -/
namespace MillerSchuppBoundary

open AC Bluepug

def ms63Gen1 (n : ℕ) : ℤ × ℤ × ℤ := (-(n : ℤ), (n : ℤ) + 1, 0)
def ms63Gen2 (n : ℕ) : ℤ × ℤ × ℤ := (0, -((n : ℤ) + 1), (n : ℤ))
def ms63Gen3 (n : ℕ) : ℤ × ℤ × ℤ := ((n : ℤ), 0, -((n : ℤ) + 1))

theorem ms63_gens_sum_eq_neg_e3 (n : ℕ) :
    ms63Gen1 n + ms63Gen2 n + ms63Gen3 n = (0, 0, -1) := by
  ext <;> dsimp [ms63Gen1, ms63Gen2, ms63Gen3] <;> ring

def ms63Lattice (n : ℕ) : AddSubgroup (ℤ × ℤ × ℤ) :=
  AddSubgroup.closure ({ms63Gen1 n, ms63Gen2 n, ms63Gen3 n} : Set (ℤ × ℤ × ℤ))

theorem mem_ms63Lattice_iff (n : ℕ) (v : ℤ × ℤ × ℤ) :
    v ∈ ms63Lattice n ↔ (n : ℤ) ∣ v.1 ∧ ((n + 1 : ℕ) : ℤ) ∣ v.2.1 := by
  let L := ms63Lattice n
  have hg1 : ms63Gen1 n ∈ L := AddSubgroup.subset_closure (by simp)
  have hg2 : ms63Gen2 n ∈ L := AddSubgroup.subset_closure (by simp)
  have hg3 : ms63Gen3 n ∈ L := AddSubgroup.subset_closure (by simp)
  constructor
  · intro hv
    let K : AddSubgroup (ℤ × ℤ × ℤ) :=
      { carrier := { u | (n : ℤ) ∣ u.1 ∧ ((n + 1 : ℕ) : ℤ) ∣ u.2.1 }
        add_mem' := fun ha hb => ⟨dvd_add ha.1 hb.1, dvd_add ha.2 hb.2⟩
        zero_mem' := ⟨dvd_zero _, dvd_zero _⟩
        neg_mem' := fun ha => ⟨ha.1.neg_right, ha.2.neg_right⟩ }
    have hle : L ≤ K := by
      apply (AddSubgroup.closure_le K).mpr
      intro u hu
      rcases hu with rfl | rfl | hu3
      · exact ⟨⟨-1, by dsimp [ms63Gen1]; ring⟩, ⟨1, by dsimp [ms63Gen1]; ring⟩⟩
      · exact ⟨⟨0, by dsimp [ms63Gen2]; ring⟩, ⟨-1, by dsimp [ms63Gen2]; ring⟩⟩
      · have h3 : u = ms63Gen3 n := Set.mem_singleton_iff.mp hu3
        subst h3
        exact ⟨⟨1, by dsimp [ms63Gen3]; ring⟩, ⟨0, by dsimp [ms63Gen3]; ring⟩⟩
    exact hle hv
  · rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
    have he3 : ((0 : ℤ), (0 : ℤ), -1) ∈ L := by
      rw [← ms63_gens_sum_eq_neg_e3 n]
      exact L.add_mem (L.add_mem hg1 hg2) hg3
    have he1 : ((n : ℤ), (0 : ℤ), 0) ∈ L := by
      have h := L.sub_mem hg3 (L.zsmul_mem he3 (n + 1 : ℤ))
      convert h using 1
      ext <;> dsimp [ms63Gen3] <;> ring
    have he2 : ((0 : ℤ), ((n + 1 : ℕ) : ℤ), 0) ∈ L := by
      have h := L.add_mem hg1 he1
      convert h using 1
      ext <;> dsimp [ms63Gen1] <;> ring
    have hv_decomp : v = q1 • ((n : ℤ), (0 : ℤ), 0) +
        q2 • ((0 : ℤ), ((n + 1 : ℕ) : ℤ), 0) +
        (-v.2.2) • ((0 : ℤ), (0 : ℤ), -1) := by
      rcases v with ⟨v1, v2, v3⟩
      dsimp at hq1 hq2 ⊢
      ext <;> dsimp <;> [rw [hq1]; rw [hq2]; skip] <;> ring
    rw [hv_decomp]
    exact L.add_mem (L.add_mem (L.zsmul_mem he1 q1) (L.zsmul_mem he2 q2)) (L.zsmul_mem he3 (-v.2.2))

def ms63Proj (n : ℕ) : (ℤ × ℤ × ℤ) →+ ZMod n × ZMod (n + 1) where
  toFun v := (Int.castAddHom (ZMod n) v.1, Int.castAddHom (ZMod (n + 1)) v.2.1)
  map_zero' := by simp
  map_add' u v := by ext <;> simp

theorem ms63Proj_ker (n : ℕ) : (ms63Proj n).ker = ms63Lattice n := by
  ext v
  rw [AddMonoidHom.mem_ker, mem_ms63Lattice_iff]
  simp only [ms63Proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
    Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem ms63Proj_surjective (n : ℕ) [NeZero n] : Function.Surjective (ms63Proj n) := by
  rintro ⟨a, b⟩
  refine ⟨((a.val : ℤ), (b.val : ℤ), 0), ?_⟩
  ext <;> simp [ms63Proj]

noncomputable def ms63LatticeQuotientEquiv (n : ℕ) [NeZero n] :
    ((ℤ × ℤ × ℤ) ⧸ ms63Lattice n) ≃+ ZMod n × ZMod (n + 1) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ms63Proj_ker n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (ms63Proj n) (ms63Proj_surjective n))

def W_ms63 (a c : ℤ) : Word 2 :=
  (gx⁻¹) ^ (2 : ℕ) * gy ^ a * gx * gy ^ c

theorem W_ms63_boundary_conj_eq (a : ℤ) :
    gx * W_ms63 a 0 * gx⁻¹ = W_ms63 0 a := by
  unfold W_ms63
  group

theorem MS63_boundary_counterexample_ge2 {n : ℕ} (hn : 2 ≤ n) :
    ((1 : ℤ), (0 : ℤ)) ≠ ((0 : ℤ), (1 : ℤ)) ∧
    (0 ≤ (1 : ℤ) ∧ (1 : ℤ) < (n : ℤ) ∧ 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (n : ℤ)) ∧
    (0 ≤ (0 : ℤ) ∧ (0 : ℤ) < (n : ℤ) ∧ 0 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ (n : ℤ)) ∧
    (∃ g : Word 2, g * W_ms63 1 0 * g⁻¹ = W_ms63 0 1) ∧
    IsConj (W_ms63 1 0) (W_ms63 0 1) := by
  refine ⟨by decide, ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩,
    ⟨gx, W_ms63_boundary_conj_eq 1⟩, ?_⟩
  refine ⟨⟨gx, gx⁻¹, mul_inv_cancel gx, inv_mul_cancel gx⟩, ?_⟩
  change gx * W_ms63 1 0 = W_ms63 0 1 * gx
  unfold W_ms63
  group

end MillerSchuppBoundary
