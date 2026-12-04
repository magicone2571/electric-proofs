import RelativeQuadratic
import ShearDistance
import Bluepug.FastWords

/-! Cyclic Britton length and primitivity with a protected Baumslag–Solitar relator. -/

namespace Ext.BSCollinsFL17

open AC Function RelativeQuadratic
open Bluepug (LW move applyRoute conjLetter)

/-! ## Section 1: HNN Canonical Normal Forms `BSNF p q` & Van der Waerden Action -/

/-- Relator `Y^q X y^p x` presenting `BS(p, q) = ⟨x, y | X y^p x = y^q⟩`. -/
def bsRel (p q : ℕ) : Word 2 :=
  (FreeGroup.of 1)⁻¹ ^ q * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1) ^ p * FreeGroup.of 0

def isPinchHead (p q : ℕ) (sPrev : Bool) (tail : ℤ) (sNext : Bool) : Bool :=
  (!sPrev && sNext && (tail % (p : ℤ) == 0)) ||
  (sPrev && !sNext && (tail % (q : ℤ) == 0))

/-- Reverse-ordered segments `[(ε, r)]`: head is rightmost segment immediately preceding `y^tail`.
`ε = true` stands for `y^r * x` (`0 ≤ r < p`); `ε = false` stands for `y^r * X` (`0 ≤ r < q`). -/
def validSegs (p q : ℕ) : List (Bool × ℕ) → Prop
  | [] => True
  | (true, r) :: [] => r < p
  | (false, r) :: [] => r < q
  | (true, r) :: (true, r') :: rest => r < p ∧ validSegs p q ((true, r') :: rest)
  | (true, r) :: (false, r') :: rest => 0 < r ∧ r < p ∧ validSegs p q ((false, r') :: rest)
  | (false, r) :: (false, r') :: rest => r < q ∧ validSegs p q ((false, r') :: rest)
  | (false, r) :: (true, r') :: rest => 0 < r ∧ r < q ∧ validSegs p q ((true, r') :: rest)

structure BSNF (p q : ℕ) where
  segs : List (Bool × ℕ)
  tail : ℤ
  valid : validSegs p q segs

instance (p q : ℕ) : DecidableEq (BSNF p q) := fun a b =>
  if h : a.segs = b.segs ∧ a.tail = b.tail then
    isTrue (by cases a; cases b; cases h.1; cases h.2; rfl)
  else
    isFalse (fun heq => h (by cases heq; exact ⟨rfl, rfl⟩))

private theorem validSegs_tail {p q : ℕ} :
    ∀ {hd : Bool × ℕ} {tl : List (Bool × ℕ)}, validSegs p q (hd :: tl) → validSegs p q tl
  | (true, _), [], _ => trivial
  | (false, _), [], _ => trivial
  | (true, _), (true, _) :: _, h => h.2
  | (true, _), (false, _) :: _, h => h.2.2
  | (false, _), (false, _) :: _, h => h.2
  | (false, _), (true, _) :: _, h => h.2.2

private theorem validSegs_head_lt {p q : ℕ} :
    ∀ {s : Bool} {r : ℕ} {tl : List (Bool × ℕ)},
      validSegs p q ((s, r) :: tl) → (if s then r < p else r < q)
  | true, _, [], h => h
  | false, _, [], h => h
  | true, _, (true, _) :: _, h => h.1
  | true, _, (false, _) :: _, h => h.2.1
  | false, _, (false, _) :: _, h => h.1
  | false, _, (true, _) :: _, h => h.2.1

private theorem validSegs_cons {p q : ℕ} (s : Bool) (r : ℕ) (tl : List (Bool × ℕ))
    (hr : if s then r < p else r < q) (htl : validSegs p q tl)
    (hnopinch : ∀ s' r', tl.head? = some (s', r') → s' ≠ s → 0 < r) :
    validSegs p q ((s, r) :: tl) := by
  cases tl with
  | nil => cases s <;> simpa using hr
  | cons hd rest =>
    obtain ⟨s', r'⟩ := hd
    cases s <;> cases s'
    · exact ⟨hr, htl⟩
    · exact ⟨hnopinch true r' rfl (by decide), hr, htl⟩
    · exact ⟨hnopinch false r' rfl (by decide), hr, htl⟩
    · exact ⟨hr, htl⟩

private theorem validSegs_no_adj_zero {p q : ℕ} {s : Bool} {s' : Bool} {r' : ℕ}
    {tl : List (Bool × ℕ)} (h : validSegs p q ((s, 0) :: (s', r') :: tl)) : s' = s := by
  cases s <;> cases s'
  · rfl
  · exact absurd h.1 (Nat.lt_irrefl 0)
  · exact absurd h.1 (Nat.lt_irrefl 0)
  · rfl

private theorem int_emod_toNat_lt {t : ℤ} {m : ℕ} (hm : 1 ≤ m) : (t % (m : ℤ)).toNat < m := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have h1 : 0 ≤ t % (m : ℤ) := Int.emod_nonneg t (ne_of_gt hm0)
  have h2 : t % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos t hm0
  omega

private theorem int_toNat_emod_eq_self {t : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    ((t % (m : ℤ)).toNat : ℤ) = t % (m : ℤ) := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have h1 : 0 ≤ t % (m : ℤ) := Int.emod_nonneg t (ne_of_gt hm0)
  omega

def actY {p q : ℕ} (d : ℤ) (nf : BSNF p q) : BSNF p q :=
  ⟨nf.segs, nf.tail + d, nf.valid⟩

def actX (p q : ℕ) (hp : 1 ≤ p) (nf : BSNF p q) : BSNF p q :=
  let r := (nf.tail % (p : ℤ)).toNat
  let k := nf.tail / (p : ℤ)
  if hr0 : r = 0 then
    match nf.segs, nf.valid with
    | (false, r') :: rest, hval =>
      ⟨rest, (r' : ℤ) + k * (q : ℤ), validSegs_tail hval⟩
    | [], hval =>
      ⟨(true, 0) :: [], k * (q : ℤ), by simpa using hp⟩
    | (true, r') :: rest, hval =>
      ⟨(true, 0) :: (true, r') :: rest, k * (q : ℤ),
        validSegs_cons true 0 ((true, r') :: rest) (by simpa using hp) hval
          (fun _ _ hhead hne => by
            injection hhead with hhd
            injection hhd with hs _
            exact absurd hs.symm hne)⟩
  else
    ⟨(true, r) :: nf.segs, k * (q : ℤ), by
      apply validSegs_cons true r nf.segs (int_emod_toNat_lt hp) nf.valid
      intro _ _ _ _; omega⟩

def actXinv (p q : ℕ) (hq : 1 ≤ q) (nf : BSNF p q) : BSNF p q :=
  let r := (nf.tail % (q : ℤ)).toNat
  let k := nf.tail / (q : ℤ)
  if hr0 : r = 0 then
    match nf.segs, nf.valid with
    | (true, r') :: rest, hval =>
      ⟨rest, (r' : ℤ) + k * (p : ℤ), validSegs_tail hval⟩
    | [], hval =>
      ⟨(false, 0) :: [], k * (p : ℤ), by simpa using hq⟩
    | (false, r') :: rest, hval =>
      ⟨(false, 0) :: (false, r') :: rest, k * (p : ℤ),
        validSegs_cons false 0 ((false, r') :: rest) (by simpa using hq) hval
          (fun _ _ hhead hne => by
            injection hhead with hhd
            injection hhd with hs _
            exact absurd hs.symm hne)⟩
  else
    ⟨(false, r) :: nf.segs, k * (p : ℤ), by
      apply validSegs_cons false r nf.segs (int_emod_toNat_lt hq) nf.valid
      intro _ _ _ _; omega⟩

private theorem int_mul_add_div_mod {r k : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hr0 : 0 ≤ r) (hrm : r < (m : ℤ)) :
    (r + k * (m : ℤ)) / (m : ℤ) = k ∧ (r + k * (m : ℤ)) % (m : ℤ) = r := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have h1 : (r + k * (m : ℤ)) % (m : ℤ) = r := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr0 hrm]
  have h2 : (r + k * (m : ℤ)) / (m : ℤ) = k := by
    rw [Int.add_mul_ediv_right r k (ne_of_gt hm0), Int.ediv_eq_zero_of_lt hr0 hrm, Int.zero_add]
  exact ⟨h2, h1⟩

private theorem actX_val_nil_zero {p q : ℕ} (hp : 1 ≤ p) (nf : BSNF p q)
    (hr : (nf.tail % (p : ℤ)).toNat = 0) (hs : nf.segs = []) :
    (actX p q hp nf).segs = [(true, 0)] ∧ (actX p q hp nf).tail = (nf.tail / (p : ℤ)) * (q : ℤ) := by
  rcases nf with ⟨segs, tail, valid⟩; simp only at hs hr; subst hs; simp [actX, hr]

private theorem actX_val_cons_false_zero {p q : ℕ} (hp : 1 ≤ p) (nf : BSNF p q)
    (hr : (nf.tail % (p : ℤ)).toNat = 0) {r' : ℕ} {rest : List (Bool × ℕ)}
    (hs : nf.segs = (false, r') :: rest) :
    (actX p q hp nf).segs = rest ∧
      (actX p q hp nf).tail = (r' : ℤ) + (nf.tail / (p : ℤ)) * (q : ℤ) := by
  rcases nf with ⟨segs, tail, valid⟩; simp only at hs hr; subst hs; simp [actX, hr]

private theorem actX_val_cons_true_zero {p q : ℕ} (hp : 1 ≤ p) (nf : BSNF p q)
    (hr : (nf.tail % (p : ℤ)).toNat = 0) {r' : ℕ} {rest : List (Bool × ℕ)}
    (hs : nf.segs = (true, r') :: rest) :
    (actX p q hp nf).segs = (true, 0) :: (true, r') :: rest ∧
      (actX p q hp nf).tail = (nf.tail / (p : ℤ)) * (q : ℤ) := by
  rcases nf with ⟨segs, tail, valid⟩; simp only at hs hr; subst hs; simp [actX, hr]

private theorem actX_val_nonzero {p q : ℕ} (hp : 1 ≤ p) (nf : BSNF p q)
    (hr : (nf.tail % (p : ℤ)).toNat ≠ 0) :
    (actX p q hp nf).segs = (true, (nf.tail % (p : ℤ)).toNat) :: nf.segs ∧
      (actX p q hp nf).tail = (nf.tail / (p : ℤ)) * (q : ℤ) := by
  rcases nf with ⟨segs, tail, valid⟩; cases segs <;> simp [actX, hr]

private theorem actXinv_val_nil_zero {p q : ℕ} (hq : 1 ≤ q) (nf : BSNF p q)
    (hr : (nf.tail % (q : ℤ)).toNat = 0) (hs : nf.segs = []) :
    (actXinv p q hq nf).segs = [(false, 0)] ∧
      (actXinv p q hq nf).tail = (nf.tail / (q : ℤ)) * (p : ℤ) := by
  rcases nf with ⟨segs, tail, valid⟩; simp only at hs hr; subst hs; simp [actXinv, hr]

private theorem actXinv_val_cons_true_zero {p q : ℕ} (hq : 1 ≤ q) (nf : BSNF p q)
    (hr : (nf.tail % (q : ℤ)).toNat = 0) {r' : ℕ} {rest : List (Bool × ℕ)}
    (hs : nf.segs = (true, r') :: rest) :
    (actXinv p q hq nf).segs = rest ∧
      (actXinv p q hq nf).tail = (r' : ℤ) + (nf.tail / (q : ℤ)) * (p : ℤ) := by
  rcases nf with ⟨segs, tail, valid⟩; simp only at hs hr; subst hs; simp [actXinv, hr]

private theorem actXinv_val_cons_false_zero {p q : ℕ} (hq : 1 ≤ q) (nf : BSNF p q)
    (hr : (nf.tail % (q : ℤ)).toNat = 0) {r' : ℕ} {rest : List (Bool × ℕ)}
    (hs : nf.segs = (false, r') :: rest) :
    (actXinv p q hq nf).segs = (false, 0) :: (false, r') :: rest ∧
      (actXinv p q hq nf).tail = (nf.tail / (q : ℤ)) * (p : ℤ) := by
  rcases nf with ⟨segs, tail, valid⟩; simp only at hs hr; subst hs; simp [actXinv, hr]

private theorem actXinv_val_nonzero {p q : ℕ} (hq : 1 ≤ q) (nf : BSNF p q)
    (hr : (nf.tail % (q : ℤ)).toNat ≠ 0) :
    (actXinv p q hq nf).segs = (false, (nf.tail % (q : ℤ)).toNat) :: nf.segs ∧
      (actXinv p q hq nf).tail = (nf.tail / (q : ℤ)) * (p : ℤ) := by
  rcases nf with ⟨segs, tail, valid⟩; cases segs <;> simp [actXinv, hr]

private theorem bsnf_ext {p q : ℕ} {a b : BSNF p q}
    (hs : a.segs = b.segs) (ht : a.tail = b.tail) : a = b := by
  cases a; cases b; cases hs; cases ht; rfl

theorem actXinv_actX (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (nf : BSNF p q) :
    actXinv p q hq (actX p q hp nf) = nf := by
  rcases nf with ⟨segs, tail, valid⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
  have hrm := int_toNat_emod_eq_self hp (t := tail)
  have h0 := int_mul_add_div_mod hq (r := 0) (k := tail / (p : ℤ)) (by omega) hq0
  simp only [zero_add] at h0
  have hkmod : (((tail / (p : ℤ)) * (q : ℤ)) % (q : ℤ)).toNat = 0 := by rw [h0.2]; rfl
  by_cases hr0 : (tail % (p : ℤ)).toNat = 0
  · have hr_zero : tail % (p : ℤ) = 0 := by omega
    have htail_eq : tail = (tail / (p : ℤ)) * (p : ℤ) := by
      have hdm := Int.mul_ediv_add_emod tail (p : ℤ)
      rw [hr_zero, add_zero, Int.mul_comm] at hdm; exact hdm.symm
    cases segs with
    | nil =>
      obtain ⟨hxs, hxt⟩ := actX_val_nil_zero hp ⟨[], tail, valid⟩ hr0 rfl
      have hmod1 : ((actX p q hp ⟨[], tail, valid⟩).tail % (q : ℤ)).toNat = 0 := by rw [hxt]; exact hkmod
      obtain ⟨hfs, hft⟩ := actXinv_val_cons_true_zero hq _ hmod1 hxs
      apply bsnf_ext
      · exact hfs
      · rw [hft, hxt, h0.1, ← htail_eq]; simp
    | cons hd rest =>
      obtain ⟨s', r'⟩ := hd
      cases s'
      · have hr'lt : r' < q := by simpa using validSegs_head_lt valid
        have hdmq := int_mul_add_div_mod hq (r := (r' : ℤ)) (k := tail / (p : ℤ)) (by omega) (by exact_mod_cast hr'lt)
        obtain ⟨hxs, hxt⟩ := actX_val_cons_false_zero hp ⟨(false, r') :: rest, tail, valid⟩ hr0 rfl
        have htoNat : ((actX p q hp ⟨(false, r') :: rest, tail, valid⟩).tail % (q : ℤ)).toNat = r' := by
          rw [hxt, hdmq.2]; omega
        by_cases hr'0 : r' = 0
        · subst hr'0
          have hmod1 : ((actX p q hp ⟨(false, 0) :: rest, tail, valid⟩).tail % (q : ℤ)).toNat = 0 := htoNat
          cases rest with
          | nil =>
            obtain ⟨hfs, hft⟩ := actXinv_val_nil_zero hq _ hmod1 (by rw [hxs])
            apply bsnf_ext
            · exact hfs
            · rw [hft, hxt, hdmq.1, ← htail_eq]
          | cons hd2 rest2 =>
            obtain ⟨s2, r2⟩ := hd2
            cases s2
            · obtain ⟨hfs, hft⟩ := actXinv_val_cons_false_zero hq _ hmod1 (by rw [hxs])
              apply bsnf_ext
              · exact hfs
              · rw [hft, hxt, hdmq.1, ← htail_eq]
            · exact absurd (validSegs_no_adj_zero valid) (by decide)
        · have hne1 : ((actX p q hp ⟨(false, r') :: rest, tail, valid⟩).tail % (q : ℤ)).toNat ≠ 0 := by omega
          obtain ⟨hfs, hft⟩ := actXinv_val_nonzero hq _ hne1
          apply bsnf_ext
          · rw [hfs, htoNat, hxs]
          · rw [hft, hxt, hdmq.1, ← htail_eq]
      · obtain ⟨hxs, hxt⟩ := actX_val_cons_true_zero hp ⟨(true, r') :: rest, tail, valid⟩ hr0 rfl
        have hmod1 : ((actX p q hp ⟨(true, r') :: rest, tail, valid⟩).tail % (q : ℤ)).toNat = 0 := by rw [hxt]; exact hkmod
        obtain ⟨hfs, hft⟩ := actXinv_val_cons_true_zero hq _ hmod1 hxs
        apply bsnf_ext
        · exact hfs
        · rw [hft, hxt, h0.1, ← htail_eq]; simp
  · obtain ⟨hxs, hxt⟩ := actX_val_nonzero hp ⟨segs, tail, valid⟩ hr0
    have hmod1 : ((actX p q hp ⟨segs, tail, valid⟩).tail % (q : ℤ)).toNat = 0 := by rw [hxt]; exact hkmod
    obtain ⟨hfs, hft⟩ := actXinv_val_cons_true_zero hq _ hmod1 hxs
    apply bsnf_ext
    · exact hfs
    · rw [hft, hxt, h0.1, hrm, Int.mul_comm (tail / (p : ℤ)) (p : ℤ), add_comm, Int.mul_ediv_add_emod]

theorem actX_actXinv (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (nf : BSNF p q) :
    actX p q hp (actXinv p q hq nf) = nf := by
  rcases nf with ⟨segs, tail, valid⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
  have hrm := int_toNat_emod_eq_self hq (t := tail)
  have h0 := int_mul_add_div_mod hp (r := 0) (k := tail / (q : ℤ)) (by omega) hp0
  simp only [zero_add] at h0
  have hkmod : (((tail / (q : ℤ)) * (p : ℤ)) % (p : ℤ)).toNat = 0 := by rw [h0.2]; rfl
  by_cases hr0 : (tail % (q : ℤ)).toNat = 0
  · have hr_zero : tail % (q : ℤ) = 0 := by omega
    have htail_eq : tail = (tail / (q : ℤ)) * (q : ℤ) := by
      have hdm := Int.mul_ediv_add_emod tail (q : ℤ)
      rw [hr_zero, add_zero, Int.mul_comm] at hdm; exact hdm.symm
    cases segs with
    | nil =>
      obtain ⟨hxs, hxt⟩ := actXinv_val_nil_zero hq ⟨[], tail, valid⟩ hr0 rfl
      have hmod1 : ((actXinv p q hq ⟨[], tail, valid⟩).tail % (p : ℤ)).toNat = 0 := by rw [hxt]; exact hkmod
      obtain ⟨hfs, hft⟩ := actX_val_cons_false_zero hp _ hmod1 hxs
      apply bsnf_ext
      · exact hfs
      · rw [hft, hxt, h0.1, ← htail_eq]; simp
    | cons hd rest =>
      obtain ⟨s', r'⟩ := hd
      cases s'
      · obtain ⟨hxs, hxt⟩ := actXinv_val_cons_false_zero hq ⟨(false, r') :: rest, tail, valid⟩ hr0 rfl
        have hmod1 : ((actXinv p q hq ⟨(false, r') :: rest, tail, valid⟩).tail % (p : ℤ)).toNat = 0 := by rw [hxt]; exact hkmod
        obtain ⟨hfs, hft⟩ := actX_val_cons_false_zero hp _ hmod1 hxs
        apply bsnf_ext
        · exact hfs
        · rw [hft, hxt, h0.1, ← htail_eq]; simp
      · have hr'lt : r' < p := by simpa using validSegs_head_lt valid
        have hdmp := int_mul_add_div_mod hp (r := (r' : ℤ)) (k := tail / (q : ℤ)) (by omega) (by exact_mod_cast hr'lt)
        obtain ⟨hxs, hxt⟩ := actXinv_val_cons_true_zero hq ⟨(true, r') :: rest, tail, valid⟩ hr0 rfl
        have htoNat : ((actXinv p q hq ⟨(true, r') :: rest, tail, valid⟩).tail % (p : ℤ)).toNat = r' := by
          rw [hxt, hdmp.2]; omega
        by_cases hr'0 : r' = 0
        · subst hr'0
          have hmod1 : ((actXinv p q hq ⟨(true, 0) :: rest, tail, valid⟩).tail % (p : ℤ)).toNat = 0 := htoNat
          cases rest with
          | nil =>
            obtain ⟨hfs, hft⟩ := actX_val_nil_zero hp _ hmod1 (by rw [hxs])
            apply bsnf_ext
            · exact hfs
            · rw [hft, hxt, hdmp.1, ← htail_eq]
          | cons hd2 rest2 =>
            obtain ⟨s2, r2⟩ := hd2
            cases s2
            · exact absurd (validSegs_no_adj_zero valid) (by decide)
            · obtain ⟨hfs, hft⟩ := actX_val_cons_true_zero hp _ hmod1 (by rw [hxs])
              apply bsnf_ext
              · exact hfs
              · rw [hft, hxt, hdmp.1, ← htail_eq]
        · have hne1 : ((actXinv p q hq ⟨(true, r') :: rest, tail, valid⟩).tail % (p : ℤ)).toNat ≠ 0 := by omega
          obtain ⟨hfs, hft⟩ := actX_val_nonzero hp _ hne1
          apply bsnf_ext
          · rw [hfs, htoNat, hxs]
          · rw [hft, hxt, hdmp.1, ← htail_eq]
  · obtain ⟨hxs, hxt⟩ := actXinv_val_nonzero hq ⟨segs, tail, valid⟩ hr0
    have hmod1 : ((actXinv p q hq ⟨segs, tail, valid⟩).tail % (p : ℤ)).toNat = 0 := by rw [hxt]; exact hkmod
    obtain ⟨hfs, hft⟩ := actX_val_cons_false_zero hp _ hmod1 hxs
    apply bsnf_ext
    · exact hfs
    · rw [hft, hxt, h0.1, hrm, Int.mul_comm (tail / (q : ℤ)) (q : ℤ), add_comm, Int.mul_ediv_add_emod]

theorem act_BS_rel (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (nf : BSNF p q) :
    actX p q hp (actY p (actXinv p q hq nf)) = actY q nf := by
  rcases nf with ⟨segs, tail, valid⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
  have hrm := int_toNat_emod_eq_self hq (t := tail)
  have h0 := int_mul_add_div_mod hp (r := 0) (k := tail / (q : ℤ) + 1) (by omega) hp0
  simp only [zero_add] at h0
  have hkmod : (((tail / (q : ℤ) + 1) * (p : ℤ)) % (p : ℤ)).toNat = 0 := by rw [h0.2]; rfl
  have hqmul : ∀ h : tail % (q : ℤ) = 0, (tail / (q : ℤ)) * (q : ℤ) = tail := by
    intro hz
    have hdm := Int.mul_ediv_add_emod tail (q : ℤ)
    rw [hz, add_zero, Int.mul_comm] at hdm; exact hdm
  by_cases hr0 : (tail % (q : ℤ)).toNat = 0
  · have hr_zero : tail % (q : ℤ) = 0 := by omega
    have hmulq := hqmul hr_zero
    cases segs with
    | nil =>
      obtain ⟨hxs, hxt⟩ := actXinv_val_nil_zero hq ⟨[], tail, valid⟩ hr0 rfl
      have hyt : (actY (p : ℤ) (actXinv p q hq ⟨[], tail, valid⟩)).tail = (tail / (q : ℤ) + 1) * (p : ℤ) := by
        simp only [actY]; rw [hxt]; ring
      have hmod1 : ((actY (p : ℤ) (actXinv p q hq ⟨[], tail, valid⟩)).tail % (p : ℤ)).toNat = 0 := by rw [hyt]; exact hkmod
      obtain ⟨hfs, hft⟩ := actX_val_cons_false_zero hp _ hmod1 hxs
      apply bsnf_ext
      · exact hfs
      · rw [hft, hyt, h0.1]; simp only [Nat.cast_zero, zero_add, actY, add_mul, one_mul, hmulq]
    | cons hd rest =>
      obtain ⟨s', r'⟩ := hd
      cases s'
      · obtain ⟨hxs, hxt⟩ := actXinv_val_cons_false_zero hq ⟨(false, r') :: rest, tail, valid⟩ hr0 rfl
        have hyt : (actY (p : ℤ) (actXinv p q hq ⟨(false, r') :: rest, tail, valid⟩)).tail =
            (tail / (q : ℤ) + 1) * (p : ℤ) := by
          simp only [actY]; rw [hxt]; ring
        have hmod1 : ((actY (p : ℤ) (actXinv p q hq ⟨(false, r') :: rest, tail, valid⟩)).tail % (p : ℤ)).toNat = 0 := by
          rw [hyt]; exact hkmod
        obtain ⟨hfs, hft⟩ := actX_val_cons_false_zero hp _ hmod1 hxs
        apply bsnf_ext
        · exact hfs
        · rw [hft, hyt, h0.1]; simp only [Nat.cast_zero, zero_add, actY, add_mul, one_mul, hmulq]
      · have hr'lt : r' < p := by simpa using validSegs_head_lt valid
        have hm := int_mul_add_div_mod hp (r := (r' : ℤ)) (k := tail / (q : ℤ) + 1) (by omega) (by exact_mod_cast hr'lt)
        obtain ⟨hxs, hxt⟩ := actXinv_val_cons_true_zero hq ⟨(true, r') :: rest, tail, valid⟩ hr0 rfl
        have hyt : (actY (p : ℤ) (actXinv p q hq ⟨(true, r') :: rest, tail, valid⟩)).tail =
            (r' : ℤ) + (tail / (q : ℤ) + 1) * (p : ℤ) := by
          simp only [actY]; rw [hxt]; ring
        have htoNat : ((actY (p : ℤ) (actXinv p q hq ⟨(true, r') :: rest, tail, valid⟩)).tail % (p : ℤ)).toNat = r' := by
          rw [hyt, hm.2]; omega
        by_cases hr'0 : r' = 0
        · subst hr'0
          have hmod1 : ((actY (p : ℤ) (actXinv p q hq ⟨(true, 0) :: rest, tail, valid⟩)).tail % (p : ℤ)).toNat = 0 := htoNat
          cases rest with
          | nil =>
            obtain ⟨hfs, hft⟩ := actX_val_nil_zero hp _ hmod1
              (by rw [show (actY (p : ℤ) (actXinv p q hq ⟨(true, 0) :: [], tail, valid⟩)).segs = [] from hxs])
            apply bsnf_ext
            · exact hfs
            · rw [hft, hyt, hm.1]; simp only [actY, add_mul, one_mul, hmulq]
          | cons hd2 rest2 =>
            obtain ⟨s2, r2⟩ := hd2
            cases s2
            · exact absurd (validSegs_no_adj_zero valid) (by decide)
            · obtain ⟨hfs, hft⟩ := actX_val_cons_true_zero hp _ hmod1
                (by rw [show (actY (p : ℤ) (actXinv p q hq ⟨(true, 0) :: (true, r2) :: rest2, tail, valid⟩)).segs =
                  (true, r2) :: rest2 from hxs])
              apply bsnf_ext
              · exact hfs
              · rw [hft, hyt, hm.1]; simp only [actY, add_mul, one_mul, hmulq]
        · have hne1 : ((actY (p : ℤ) (actXinv p q hq ⟨(true, r') :: rest, tail, valid⟩)).tail % (p : ℤ)).toNat ≠ 0 := by omega
          obtain ⟨hfs, hft⟩ := actX_val_nonzero hp _ hne1
          apply bsnf_ext
          · rw [hfs, htoNat]; exact congrArg ((true, r') :: ·) hxs
          · rw [hft, hyt, hm.1]; simp only [actY, add_mul, one_mul, hmulq]
  · obtain ⟨hxs, hxt⟩ := actXinv_val_nonzero hq ⟨segs, tail, valid⟩ hr0
    have hyt : (actY (p : ℤ) (actXinv p q hq ⟨segs, tail, valid⟩)).tail = (tail / (q : ℤ) + 1) * (p : ℤ) := by
      simp only [actY]; rw [hxt]; ring
    have hmod1 : ((actY (p : ℤ) (actXinv p q hq ⟨segs, tail, valid⟩)).tail % (p : ℤ)).toNat = 0 := by rw [hyt]; exact hkmod
    obtain ⟨hfs, hft⟩ := actX_val_cons_false_zero hp _ hmod1 hxs
    apply bsnf_ext
    · exact hfs
    · rw [hft, hyt, h0.1]
      simp only [actY]
      have hdm : ((tail % (q : ℤ)).toNat : ℤ) + (tail / (q : ℤ)) * (q : ℤ) = tail := by
        rw [hrm, Int.mul_comm (tail / (q : ℤ)) (q : ℤ), add_comm, Int.mul_ediv_add_emod]
      calc
        ((tail % (q : ℤ)).toNat : ℤ) + (tail / (q : ℤ) + 1) * (q : ℤ)
            = ((tail % (q : ℤ)).toNat : ℤ) + (tail / (q : ℤ)) * (q : ℤ) + (q : ℤ) := by ring
        _ = tail + (q : ℤ) := by rw [hdm]

def permX (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) : Equiv.Perm (BSNF p q) :=
  ⟨actX p q hp, actXinv p q hq, actXinv_actX p q hp hq, actX_actXinv p q hp hq⟩

def permY (p q : ℕ) (d : ℤ) : Equiv.Perm (BSNF p q) :=
  ⟨actY d, actY (-d), fun nf => by simp [actY], fun nf => by simp [actY]⟩

/-- Right action of `F₂` on `BSNF p q` via `(Equiv.Perm (BSNF p q))ᵐᵒᵖ`. -/
def bsRightAct (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) : Word 2 →* (Equiv.Perm (BSNF p q))ᵐᵒᵖ :=
  FreeGroup.lift fun g =>
    match g with
    | 0 => MulOpposite.op (permX p q hp hq)
    | 1 => MulOpposite.op (permY p q 1)

def nfApply {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (nf : BSNF p q) (w : Word 2) : BSNF p q :=
  (bsRightAct p q hp hq w).unop nf

theorem nfApply_one {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (nf : BSNF p q) :
    nfApply hp hq nf 1 = nf := by
  simp [nfApply]

theorem nfApply_mul {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (nf : BSNF p q) (u v : Word 2) :
    nfApply hp hq nf (u * v) = nfApply hp hq (nfApply hp hq nf u) v := by
  simp [nfApply, map_mul]

theorem nfApply_of0 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (nf : BSNF p q) :
    nfApply hp hq nf (FreeGroup.of 0) = actX p q hp nf := rfl

theorem nfApply_inv_of0 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (nf : BSNF p q) :
    nfApply hp hq nf (FreeGroup.of 0)⁻¹ = actXinv p q hq nf := by
  change ((bsRightAct p q hp hq (FreeGroup.of 0))⁻¹).unop nf = actXinv p q hq nf
  simp [bsRightAct, permX]

theorem nfApply_of1_zpow {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (nf : BSNF p q) (d : ℤ) :
    nfApply hp hq nf ((FreeGroup.of 1) ^ d) = actY d nf := by
  have h1 : ∀ st : BSNF p q, nfApply hp hq st (FreeGroup.of 1) = actY 1 st := fun _ => rfl
  have hi1 : ∀ st : BSNF p q, nfApply hp hq st (FreeGroup.of 1)⁻¹ = actY (-1) st := by
    intro st; change ((bsRightAct p q hp hq (FreeGroup.of 1))⁻¹).unop st = actY (-1) st
    simp [bsRightAct, permY]
  have hnat : ∀ m : ℕ, nfApply hp hq nf ((FreeGroup.of 1) ^ m) = actY (m : ℤ) nf := by
    intro m; induction m with
    | zero => simp [nfApply_one, actY]
    | succ m ih =>
      rw [pow_succ, nfApply_mul, ih, h1]
      cases nf; simp [actY]; ring
  rcases d with m | m
  · simpa using hnat m
  · have hinv : ∀ m : ℕ, nfApply hp hq nf ((FreeGroup.of 1)⁻¹ ^ m) = actY (-(m : ℤ)) nf := by
      intro m; induction m with
      | zero => simp [nfApply_one, actY]
      | succ m ih =>
        rw [pow_succ, nfApply_mul, ih, hi1]
        cases nf; simp [actY]; ring
    rw [zpow_negSucc, ← inv_pow, hinv (m + 1), Int.negSucc_eq]
    cases nf; simp [actY]

theorem bsRightAct_kills_rel (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    bsRightAct p q hp hq (bsRel p q) = 1 := by
  apply MulOpposite.unop_injective
  ext nf
  change nfApply hp hq nf (bsRel p q) = nf
  have hrel : bsRel p q = (FreeGroup.of 1) ^ (-(q : ℤ)) * (FreeGroup.of 0)⁻¹ *
      (FreeGroup.of 1) ^ (p : ℤ) * FreeGroup.of 0 := by
    simp [bsRel, zpow_neg]
  rw [hrel, nfApply_mul, nfApply_mul, nfApply_mul,
    nfApply_of1_zpow, nfApply_inv_of0, nfApply_of1_zpow, nfApply_of0]
  change actX p q hp (actY (p : ℤ) (actXinv p q hq (actY (-(q : ℤ)) nf))) = nf
  rw [act_BS_rel]
  simp [actY]

abbrev bsNC (p q : ℕ) : Subgroup (Word 2) := Subgroup.normalClosure ({bsRel p q} : Set (Word 2))
abbrev BSQuot (p q : ℕ) := Word 2 ⧸ bsNC p q

def bsMk (p q : ℕ) : Word 2 →* BSQuot p q := QuotientGroup.mk' (bsNC p q)

theorem bsMk_rel_eq_one (p q : ℕ) : bsMk p q (bsRel p q) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure rfl)

theorem nfApply_eq_of_bsMk_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u v : Word 2} (huv : bsMk p q u = bsMk p q v) (nf : BSNF p q) :
    nfApply hp hq nf u = nfApply hp hq nf v := by
  have hker : bsNC p q ≤ (bsRightAct p q hp hq).ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (bsRightAct_kills_rel p q hp hq))
  have hmem : u⁻¹ * v ∈ bsNC p q := QuotientGroup.eq.mp huv
  have hk1 : bsRightAct p q hp hq (u⁻¹ * v) = 1 := hker hmem
  have heq : bsRightAct p q hp hq u = bsRightAct p q hp hq v := by
    rw [map_mul, map_inv] at hk1
    exact (inv_mul_eq_one.mp hk1)
  simp [nfApply, heq]

/-! ## Section 2: Britton Length `britLen`, Subadditivity, Power Growth & Collins' Lemma -/

def nfId (p q : ℕ) : BSNF p q := ⟨[], 0, trivial⟩

def britLen (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (w : Word 2) : ℕ :=
  (nfApply hp hq (nfId p q) w).segs.length

private def segsWord : List (Bool × ℕ) → Word 2
  | [] => 1
  | (s, r) :: rest =>
    segsWord rest * (FreeGroup.of 1) ^ r * (if s then FreeGroup.of 0 else (FreeGroup.of 0)⁻¹)

private def wordOfNF {p q : ℕ} (nf : BSNF p q) : Word 2 :=
  segsWord nf.segs * (FreeGroup.of 1) ^ nf.tail

theorem actX_len_le {p q : ℕ} (hp : 1 ≤ p) (nf : BSNF p q) :
    (actX p q hp nf).segs.length ≤ nf.segs.length + 1 := by
  by_cases hr0 : (nf.tail % (p : ℤ)).toNat = 0
  · cases hsegs : nf.segs with
    | nil =>
      rw [(actX_val_nil_zero hp nf hr0 hsegs).1]; simp
    | cons hd rest =>
      rcases hd with ⟨s', r'⟩
      cases s'
      · rw [(actX_val_cons_false_zero hp nf hr0 hsegs).1]; simp; omega
      · rw [(actX_val_cons_true_zero hp nf hr0 hsegs).1]; simp
  · rw [(actX_val_nonzero hp nf hr0).1]; simp

theorem actXinv_len_le {p q : ℕ} (hq : 1 ≤ q) (nf : BSNF p q) :
    (actXinv p q hq nf).segs.length ≤ nf.segs.length + 1 := by
  by_cases hr0 : (nf.tail % (q : ℤ)).toNat = 0
  · cases hsegs : nf.segs with
    | nil =>
      rw [(actXinv_val_nil_zero hq nf hr0 hsegs).1]; simp
    | cons hd rest =>
      rcases hd with ⟨s', r'⟩
      cases s'
      · rw [(actXinv_val_cons_false_zero hq nf hr0 hsegs).1]; simp
      · rw [(actXinv_val_cons_true_zero hq nf hr0 hsegs).1]; simp; omega
  · rw [(actXinv_val_nonzero hq nf hr0).1]; simp

private def xCount : List (Fin 2 × Bool) → ℕ
  | [] => 0
  | (0, _) :: tl => 1 + xCount tl
  | (1, _) :: tl => xCount tl

private theorem nfApply_mk_len_le {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∀ (L : List (Fin 2 × Bool)) (nf : BSNF p q),
      (nfApply hp hq nf (FreeGroup.mk L)).segs.length ≤ nf.segs.length + xCount L
  | [], nf => by
    rw [show FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 from rfl, nfApply_one]
    simp [xCount]
  | (0, true) :: tl, nf => by
    have hmul : FreeGroup.mk ((0, true) :: tl) = FreeGroup.of 0 * FreeGroup.mk tl := rfl
    rw [hmul, nfApply_mul, nfApply_of0]
    have h1 := nfApply_mk_len_le hp hq tl (actX p q hp nf)
    have h2 := actX_len_le hp nf
    simp only [xCount]; omega
  | (0, false) :: tl, nf => by
    have hmul : FreeGroup.mk ((0, false) :: tl) = (FreeGroup.of 0)⁻¹ * FreeGroup.mk tl := rfl
    rw [hmul, nfApply_mul, nfApply_inv_of0]
    have h1 := nfApply_mk_len_le hp hq tl (actXinv p q hq nf)
    have h2 := actXinv_len_le hq nf
    simp only [xCount]; omega
  | (1, true) :: tl, nf => by
    have hmul : FreeGroup.mk ((1, true) :: tl) = (FreeGroup.of 1) ^ (1 : ℤ) * FreeGroup.mk tl := by
      simp; rfl
    rw [hmul, nfApply_mul, nfApply_of1_zpow]
    have h1 := nfApply_mk_len_le hp hq tl (actY 1 nf)
    simpa [actY, xCount] using h1
  | (1, false) :: tl, nf => by
    have hmul : FreeGroup.mk ((1, false) :: tl) = (FreeGroup.of 1) ^ (-1 : ℤ) * FreeGroup.mk tl := by
      simp; rfl
    rw [hmul, nfApply_mul, nfApply_of1_zpow]
    have h1 := nfApply_mk_len_le hp hq tl (actY (-1) nf)
    simpa [actY, xCount] using h1

private theorem bsMk_BS_conj_x {p q : ℕ} (k : ℤ) :
    bsMk p q ((FreeGroup.of 1) ^ (k * (p : ℤ)) * FreeGroup.of 0) =
      bsMk p q (FreeGroup.of 0 * (FreeGroup.of 1) ^ (k * (q : ℤ))) := by
  let π := bsMk p q
  have hrel : (π (FreeGroup.of 0))⁻¹ * (π (FreeGroup.of 1)) ^ (p : ℤ) * π (FreeGroup.of 0) =
      (π (FreeGroup.of 1)) ^ (q : ℤ) := by
    have h0 : π (bsRel p q) = 1 := bsMk_rel_eq_one p q
    have h0' : ((π (FreeGroup.of 1)) ^ (q : ℤ))⁻¹ *
        ((π (FreeGroup.of 0))⁻¹ * (π (FreeGroup.of 1)) ^ (p : ℤ) * π (FreeGroup.of 0)) = 1 := by
      have hm : π (bsRel p q) = ((π (FreeGroup.of 1)) ^ (q : ℤ))⁻¹ *
          ((π (FreeGroup.of 0))⁻¹ * (π (FreeGroup.of 1)) ^ (p : ℤ) * π (FreeGroup.of 0)) := by
        simp [π, bsRel, map_mul, map_inv, zpow_natCast, mul_assoc]
      rw [← hm]; exact h0
    exact (inv_mul_eq_one.mp h0').symm
  have hconj_zpow : ∀ (a b : BSQuot p q) (m : ℤ), (a⁻¹ * b * a) ^ m = a⁻¹ * b ^ m * a := by
    intro a b m
    have hpow : ∀ n : ℕ, (a⁻¹ * b * a) ^ n = a⁻¹ * b ^ n * a := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih]; group
    rcases m with n | n
    · simpa using hpow n
    · simp only [zpow_negSucc, ← inv_pow, hpow (n + 1)]
      group
  have hpow := congrArg (fun z => z ^ k) hrel
  dsimp only at hpow
  rw [hconj_zpow] at hpow
  simp only [← zpow_mul] at hpow
  rw [show (p : ℤ) * k = k * (p : ℤ) from mul_comm _ _,
      show (q : ℤ) * k = k * (q : ℤ) from mul_comm _ _] at hpow
  have heq : (π (FreeGroup.of 1)) ^ (k * (p : ℤ)) * π (FreeGroup.of 0) =
      π (FreeGroup.of 0) * (π (FreeGroup.of 1)) ^ (k * (q : ℤ)) := by
    rw [← hpow]; group
  simpa [π, map_mul, map_zpow] using heq

private theorem bsMk_BS_conj_X {p q : ℕ} (k : ℤ) :
    bsMk p q ((FreeGroup.of 1) ^ (k * (q : ℤ)) * (FreeGroup.of 0)⁻¹) =
      bsMk p q ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1) ^ (k * (p : ℤ))) := by
  have h := congrArg (fun z => (bsMk p q (FreeGroup.of 0))⁻¹ * z * (bsMk p q (FreeGroup.of 0))⁻¹)
    (bsMk_BS_conj_x (p := p) (q := q) k).symm
  simpa [map_mul, map_inv, map_zpow, mul_assoc] using h

theorem bsMk_wordOfNF_apply {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (w : Word 2) :
    bsMk p q (wordOfNF (nfApply hp hq (nfId p q) w)) = bsMk p q w := by
  have hstep : ∀ (nf : BSNF p q) (g : Fin 2 × Bool),
      bsMk p q (wordOfNF (nfApply hp hq nf (FreeGroup.mk [g]))) =
        bsMk p q (wordOfNF nf * FreeGroup.mk [g]) := by
    rintro ⟨segs, tail, valid⟩ ⟨g, b⟩
    have hqX : ∀ k : ℤ,
        bsMk p q (FreeGroup.of 1) ^ (k * (p : ℤ)) * bsMk p q (FreeGroup.of 0) =
          bsMk p q (FreeGroup.of 0) * bsMk p q (FreeGroup.of 1) ^ (k * (q : ℤ)) := by
      intro k
      simpa only [map_mul, map_zpow] using bsMk_BS_conj_x (p := p) (q := q) k
    have hqXinv : ∀ k : ℤ,
        bsMk p q (FreeGroup.of 1) ^ (k * (q : ℤ)) * (bsMk p q (FreeGroup.of 0))⁻¹ =
          (bsMk p q (FreeGroup.of 0))⁻¹ * bsMk p q (FreeGroup.of 1) ^ (k * (p : ℤ)) := by
      intro k
      simpa only [map_mul, map_inv, map_zpow] using bsMk_BS_conj_X (p := p) (q := q) k
    fin_cases g <;> cases b
    · -- (0, false): actXinv
      change bsMk p q (wordOfNF (actXinv p q hq ⟨segs, tail, valid⟩)) =
        bsMk p q (wordOfNF ⟨segs, tail, valid⟩ * (FreeGroup.of 0)⁻¹)
      have hrm := int_toNat_emod_eq_self hq (t := tail)
      have htail : tail = ((tail % (q : ℤ)).toNat : ℤ) + (tail / (q : ℤ)) * (q : ℤ) := by
        rw [hrm, Int.mul_comm (tail / (q : ℤ)) (q : ℤ), add_comm, Int.mul_ediv_add_emod]
      by_cases hr0 : (tail % (q : ℤ)).toNat = 0
      · have htail0 : (tail / (q : ℤ)) * (q : ℤ) = tail := by
          calc (tail / (q : ℤ)) * (q : ℤ)
              = ((tail % (q : ℤ)).toNat : ℤ) + (tail / (q : ℤ)) * (q : ℤ) := by rw [hr0]; simp
            _ = tail := htail.symm
        cases segs with
        | nil =>
          obtain ⟨hxs, hxt⟩ := actXinv_val_nil_zero hq ⟨[], tail, valid⟩ hr0 rfl
          simp only [wordOfNF, hxs, hxt, segsWord, Bool.false_eq_true, ↓reduceIte,
            map_mul, map_inv, map_zpow, pow_zero, mul_one, one_mul]
          rw [← hqXinv (tail / (q : ℤ)), htail0]
        | cons hd rest =>
          obtain ⟨s', r'⟩ := hd
          cases s'
          · obtain ⟨hxs, hxt⟩ := actXinv_val_cons_false_zero hq ⟨(false, r') :: rest, tail, valid⟩ hr0 rfl
            simp only [wordOfNF, hxs, hxt, segsWord, Bool.false_eq_true, ↓reduceIte,
              map_mul, map_inv, map_zpow, pow_zero, mul_one, mul_assoc]
            rw [← hqXinv (tail / (q : ℤ)), htail0]
          · obtain ⟨hxs, hxt⟩ := actXinv_val_cons_true_zero hq ⟨(true, r') :: rest, tail, valid⟩ hr0 rfl
            simp only [wordOfNF, hxs, hxt, segsWord, ↓reduceIte, zpow_add, map_mul, map_inv,
              map_zpow, zpow_natCast, mul_assoc]
            have hconj := congrArg (· * (bsMk p q (FreeGroup.of 0))⁻¹) (hqX (tail / (q : ℤ))).symm
            dsimp only at hconj
            rw [mul_inv_cancel_right] at hconj
            have hconj' : bsMk p q (FreeGroup.of 1) ^ ((tail / (q : ℤ)) * (p : ℤ)) =
                bsMk p q (FreeGroup.of 0) *
                  (bsMk p q (FreeGroup.of 1) ^ ((tail / (q : ℤ)) * (q : ℤ)) * (bsMk p q (FreeGroup.of 0))⁻¹) := by
              rw [← hconj, mul_assoc]
            conv_rhs => rw [← htail0]
            rw [hconj']
      · obtain ⟨hxs, hxt⟩ := actXinv_val_nonzero hq ⟨segs, tail, valid⟩ hr0
        simp only [wordOfNF, hxs, hxt, segsWord, Bool.false_eq_true, ↓reduceIte,
          map_mul, ← zpow_natCast, map_zpow, mul_assoc]
        conv_rhs => rw [htail, zpow_add]
        simp only [map_inv, mul_assoc]
        rw [← hqXinv (tail / (q : ℤ))]
    · -- (0, true): actX
      change bsMk p q (wordOfNF (actX p q hp ⟨segs, tail, valid⟩)) =
        bsMk p q (wordOfNF ⟨segs, tail, valid⟩ * FreeGroup.of 0)
      have hrm := int_toNat_emod_eq_self hp (t := tail)
      have htail : tail = ((tail % (p : ℤ)).toNat : ℤ) + (tail / (p : ℤ)) * (p : ℤ) := by
        rw [hrm, Int.mul_comm (tail / (p : ℤ)) (p : ℤ), add_comm, Int.mul_ediv_add_emod]
      by_cases hr0 : (tail % (p : ℤ)).toNat = 0
      · have htail0 : (tail / (p : ℤ)) * (p : ℤ) = tail := by
          calc (tail / (p : ℤ)) * (p : ℤ)
              = ((tail % (p : ℤ)).toNat : ℤ) + (tail / (p : ℤ)) * (p : ℤ) := by rw [hr0]; simp
            _ = tail := htail.symm
        cases segs with
        | nil =>
          obtain ⟨hxs, hxt⟩ := actX_val_nil_zero hp ⟨[], tail, valid⟩ hr0 rfl
          simp only [wordOfNF, hxs, hxt, segsWord, ↓reduceIte,
            map_mul, map_zpow, pow_zero, mul_one, one_mul]
          rw [← hqX (tail / (p : ℤ)), htail0]
        | cons hd rest =>
          obtain ⟨s', r'⟩ := hd
          cases s'
          · obtain ⟨hxs, hxt⟩ := actX_val_cons_false_zero hp ⟨(false, r') :: rest, tail, valid⟩ hr0 rfl
            simp only [wordOfNF, hxs, hxt, segsWord, Bool.false_eq_true, ↓reduceIte, zpow_add,
              map_mul, map_inv, map_zpow, zpow_natCast, mul_assoc]
            have hconj := congrArg (· * bsMk p q (FreeGroup.of 0)) (hqXinv (tail / (p : ℤ))).symm
            dsimp only at hconj
            rw [inv_mul_cancel_right] at hconj
            have hconj' : bsMk p q (FreeGroup.of 1) ^ ((tail / (p : ℤ)) * (q : ℤ)) =
                (bsMk p q (FreeGroup.of 0))⁻¹ *
                  (bsMk p q (FreeGroup.of 1) ^ ((tail / (p : ℤ)) * (p : ℤ)) * bsMk p q (FreeGroup.of 0)) := by
              rw [← hconj, mul_assoc]
            conv_rhs => rw [← htail0]
            rw [hconj']
          · obtain ⟨hxs, hxt⟩ := actX_val_cons_true_zero hp ⟨(true, r') :: rest, tail, valid⟩ hr0 rfl
            simp only [wordOfNF, hxs, hxt, segsWord, ↓reduceIte,
              map_mul, map_zpow, pow_zero, mul_one, mul_assoc]
            rw [← hqX (tail / (p : ℤ)), htail0]
      · obtain ⟨hxs, hxt⟩ := actX_val_nonzero hp ⟨segs, tail, valid⟩ hr0
        simp only [wordOfNF, hxs, hxt, segsWord, ↓reduceIte,
          map_mul, ← zpow_natCast, map_zpow, mul_assoc]
        conv_rhs => rw [htail, zpow_add]
        simp only [mul_assoc]
        rw [← hqX (tail / (p : ℤ))]
    · -- (1, false): actY (-1)
      change bsMk p q (wordOfNF (nfApply hp hq ⟨segs, tail, valid⟩ (FreeGroup.of 1)⁻¹)) =
        bsMk p q (wordOfNF ⟨segs, tail, valid⟩ * (FreeGroup.of 1)⁻¹)
      rw [show (FreeGroup.of 1 : Word 2)⁻¹ = (FreeGroup.of 1) ^ (-1 : ℤ) from (zpow_neg_one _).symm,
        nfApply_of1_zpow]
      change bsMk p q (segsWord segs * (FreeGroup.of 1) ^ (tail + -1)) =
        bsMk p q (segsWord segs * (FreeGroup.of 1) ^ tail * ((FreeGroup.of 1) ^ (-1 : ℤ)))
      simp [zpow_add, mul_assoc]
    · -- (1, true): actY 1
      change bsMk p q (wordOfNF (nfApply hp hq ⟨segs, tail, valid⟩ (FreeGroup.of 1))) =
        bsMk p q (wordOfNF ⟨segs, tail, valid⟩ * FreeGroup.of 1)
      rw [show (FreeGroup.of 1 : Word 2) = (FreeGroup.of 1) ^ (1 : ℤ) from (zpow_one _).symm,
        nfApply_of1_zpow]
      change bsMk p q (segsWord segs * (FreeGroup.of 1) ^ (tail + 1)) =
        bsMk p q (segsWord segs * (FreeGroup.of 1) ^ tail * ((FreeGroup.of 1) ^ (1 : ℤ)))
      simp [zpow_add, mul_assoc]
  have hfold : ∀ (L : List (Fin 2 × Bool)) (nf : BSNF p q),
      bsMk p q (wordOfNF (nfApply hp hq nf (FreeGroup.mk L))) =
        bsMk p q (wordOfNF nf * FreeGroup.mk L) := by
    intro L; induction L with
    | nil =>
      intro nf
      rw [show FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 from rfl, nfApply_one, mul_one]
    | cons a tl ih =>
      intro nf
      have hmul : FreeGroup.mk (a :: tl) = FreeGroup.mk [a] * FreeGroup.mk tl := rfl
      rw [hmul, nfApply_mul, ih, map_mul, hstep]
      simp only [map_mul, mul_assoc]
  rw [← FreeGroup.mk_toWord (x := w)]
  have h0 := hfold w.toWord (nfId p q)
  have hid : wordOfNF (nfId p q) = 1 := by simp [nfId, wordOfNF, segsWord]
  simpa [hid] using h0

theorem britLen_mul_le {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (u v : Word 2) :
    britLen p q hp hq (u * v) ≤ britLen p q hp hq u + britLen p q hp hq v := by
  have hx_le : ∀ (nf : BSNF p q),
      (nfApply hp hq (nfId p q) (u * wordOfNF nf)).segs.length ≤
        (nfApply hp hq (nfId p q) u).segs.length + nf.segs.length := by
    intro nf
    rw [nfApply_mul]
    have hnf_bound : ∀ (segs : List (Bool × ℕ)) (st : BSNF p q),
        (nfApply hp hq st (segsWord segs)).segs.length ≤ st.segs.length + segs.length := by
      intro segs st; induction segs generalizing st with
      | nil => simp [segsWord, nfApply_one]
      | cons hd rest ih =>
        obtain ⟨s, r⟩ := hd
        have hmul1 : segsWord ((s, r) :: rest) =
            segsWord rest * (FreeGroup.of 1) ^ (r : ℤ) *
              (if s then FreeGroup.of 0 else (FreeGroup.of 0)⁻¹) := by
          simp [segsWord, zpow_natCast]
        rw [hmul1, nfApply_mul, nfApply_mul, nfApply_of1_zpow]
        have h1 := ih st
        have h2 : (nfApply hp hq (actY (r : ℤ) (nfApply hp hq st (segsWord rest)))
            (if s then FreeGroup.of 0 else (FreeGroup.of 0)⁻¹)).segs.length ≤
            (nfApply hp hq st (segsWord rest)).segs.length + 1 := by
          cases s
          · simpa [actY, nfApply_inv_of0] using actXinv_len_le hq _
          · simpa [actY, nfApply_of0] using actX_len_le hp _
        simp only [List.length_cons]; omega
    simp only [wordOfNF]
    rw [nfApply_mul, nfApply_of1_zpow]
    change (actY nf.tail (nfApply hp hq (nfApply hp hq (nfId p q) u) (segsWord nf.segs))).segs.length ≤ _
    simpa [actY] using hnf_bound nf.segs (nfApply hp hq (nfId p q) u)
  have hmk : bsMk p q (u * v) = bsMk p q (u * wordOfNF (nfApply hp hq (nfId p q) v)) := by
    simp only [map_mul, bsMk_wordOfNF_apply]
  rw [britLen, nfApply_eq_of_bsMk_eq hp hq hmk]
  exact hx_le (nfApply hp hq (nfId p q) v)

private theorem segsWord_inv_xCount_le :
    ∀ (segs : List (Bool × ℕ)) (tail : ℤ),
      ∃ L : List (Fin 2 × Bool),
        FreeGroup.mk L = (segsWord segs * (FreeGroup.of 1) ^ tail)⁻¹ ∧
        xCount L ≤ segs.length := by
  intro segs tail
  have hzpow : ∀ (k : ℤ), FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 := fun _ => rfl
  have hpowY : ∀ (d : ℤ), ∃ L : List (Fin 2 × Bool),
      FreeGroup.mk L = (FreeGroup.of 1) ^ d ∧ xCount L = 0 := by
    intro d
    rcases d with m | m
    · refine ⟨List.replicate m (1, true), ?_, ?_⟩
      · rw [Int.ofNat_eq_natCast, zpow_natCast, ← FreeGroup.toWord_of_pow, FreeGroup.mk_toWord]
      · induction m with
        | zero => rfl
        | succ m ih => simpa [xCount] using ih
    · refine ⟨List.replicate (m + 1) ((1 : Fin 2), false), ?_, ?_⟩
      · rw [zpow_negSucc, ← inv_pow]
        have h : ∀ k : ℕ, FreeGroup.mk (List.replicate k ((1 : Fin 2), false)) = (FreeGroup.of 1)⁻¹ ^ k := by
          intro k; induction k with
          | zero => rfl
          | succ k ih =>
            rw [List.replicate_succ, show FreeGroup.mk (((1 : Fin 2), false) :: List.replicate k ((1 : Fin 2), false)) =
                (FreeGroup.of 1)⁻¹ * FreeGroup.mk (List.replicate k ((1 : Fin 2), false)) from rfl,
              ih, pow_succ']
        exact h (m + 1)
      · have hxc : ∀ k : ℕ, xCount (List.replicate k ((1 : Fin 2), false)) = 0 := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => simpa [List.replicate_succ, xCount] using ih
        exact hxc (m + 1)
  have hxCount_app : ∀ L₁ L₂, xCount (L₁ ++ L₂) = xCount L₁ + xCount L₂ := by
    intro L₁ L₂; induction L₁ with
    | nil => simp [xCount]
    | cons a tl ih =>
      rcases a with ⟨g, b⟩
      fin_cases g <;> simp [xCount, ih]
      omega
  have hseg : ∀ segs : List (Bool × ℕ), ∃ L : List (Fin 2 × Bool),
      FreeGroup.mk L = (segsWord segs)⁻¹ ∧ xCount L ≤ segs.length := by
    intro segs; induction segs with
    | nil => exact ⟨[], rfl, Nat.zero_le _⟩
    | cons hd rest ih =>
      obtain ⟨s, r⟩ := hd
      obtain ⟨L_rest, hLr, hcx⟩ := ih
      obtain ⟨Ly, hLy, hcy⟩ := hpowY (-(r : ℤ))
      refine ⟨[(0, !s)] ++ Ly ++ L_rest, ?_, ?_⟩
      · have h0x : FreeGroup.mk [((0 : Fin 2), !s)] = (if s then FreeGroup.of 0 else (FreeGroup.of 0)⁻¹)⁻¹ := by
          cases s
          · rfl
          · rfl
        simp only [segsWord, mul_inv_rev]
        rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hLr, hLy, h0x]
        simp only [← zpow_natCast, zpow_neg, mul_assoc]
      · rw [hxCount_app, hxCount_app, hcy]
        have hx0 : xCount [(0, !s)] = 1 := rfl
        simp only [List.length_cons]
        omega
  obtain ⟨Ls, hLs, hcs⟩ := hseg segs
  obtain ⟨Lt, hLt, hct⟩ := hpowY (-tail)
  refine ⟨Lt ++ Ls, ?_, ?_⟩
  · rw [mul_inv_rev, ← FreeGroup.mul_mk, hLt, hLs, zpow_neg]
  · rw [hxCount_app, hct, zero_add]; exact hcs

theorem britLen_inv {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (w : Word 2) :
    britLen p q hp hq w⁻¹ = britLen p q hp hq w := by
  have hle : ∀ u : Word 2, britLen p q hp hq u⁻¹ ≤ britLen p q hp hq u := by
    intro u
    let nf := nfApply hp hq (nfId p q) u
    obtain ⟨L, hL, hx⟩ := segsWord_inv_xCount_le nf.segs nf.tail
    have hmk : bsMk p q u⁻¹ = bsMk p q (wordOfNF nf)⁻¹ := by
      rw [map_inv, ← bsMk_wordOfNF_apply hp hq u, map_inv]
    change (nfApply hp hq (nfId p q) u⁻¹).segs.length ≤ nf.segs.length
    rw [nfApply_eq_of_bsMk_eq hp hq hmk]
    change (nfApply hp hq (nfId p q) (segsWord nf.segs * FreeGroup.of 1 ^ nf.tail)⁻¹).segs.length ≤ _
    rw [← hL]
    have h1 := nfApply_mk_len_le hp hq L (nfId p q)
    exact le_trans h1 (by simpa [nfId] using hx)
  exact Nat.le_antisymm (hle w) (by simpa using hle w⁻¹)

/-! ## Section 3: Cyclic Pinch-Free Syllables & Collins' Lemma in `BS(p, q)` -/

abbrev CycWord := List (Bool × ℤ)

def cycAdjPinch (p q : ℕ) (s1 : Bool) (a : ℤ) (s2 : Bool) : Bool :=
  (!s1 && s2 && (a % (p : ℤ) == 0)) || (s1 && !s2 && (a % (q : ℤ) == 0))

def cycChainPinchFree (p q : ℕ) : CycWord → Bool
  | [] => true
  | [_] => true
  | (s1, a1) :: (s2, a2) :: rest =>
    !cycAdjPinch p q s1 a1 s2 && cycChainPinchFree p q ((s2, a2) :: rest)

def cycPinchFree (p q : ℕ) : CycWord → Bool
  | [] => true
  | (s0, a0) :: rest =>
    cycChainPinchFree p q ((s0, a0) :: rest) &&
    !cycAdjPinch p q (((s0, a0) :: rest).getLast (List.cons_ne_nil _ _)).1
      (((s0, a0) :: rest).getLast (List.cons_ne_nil _ _)).2 s0

def wordOfCyc : CycWord → Word 2
  | [] => 1
  | (s, a) :: rest =>
    (if s then FreeGroup.of 0 else (FreeGroup.of 0)⁻¹) * (FreeGroup.of 1) ^ a * wordOfCyc rest

private theorem nfApply_step_nonpinch {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (nf : BSNF p q) (s : Bool) (a : ℤ)
    (hgood : ∀ sPrev rPrev rest, nf.segs = (sPrev, rPrev) :: rest →
      cycAdjPinch p q sPrev nf.tail s = false) :
    let nf' := nfApply hp hq nf ((if s then FreeGroup.of 0 else (FreeGroup.of 0)⁻¹) * (FreeGroup.of 1) ^ a)
    nf'.segs.length = nf.segs.length + 1 ∧
    (∃ rNew rest, nf'.segs = (s, rNew) :: rest) ∧
    (if s then nf'.tail % (q : ℤ) = a % (q : ℤ) else nf'.tail % (p : ℤ) = a % (p : ℤ)) := by
  rcases nf with ⟨segs, tail, valid⟩
  dsimp only
  rw [nfApply_mul, nfApply_of1_zpow]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [nfApply_inv_of0]
    have hrm := int_toNat_emod_eq_self hq (t := tail)
    have hr0_case : (tail % (q : ℤ)).toNat = 0 → ∀ r' rest, segs = (true, r') :: rest → False := by
      intro hr0 r' rest hsegs
      have hbad := hgood true r' rest hsegs
      have hmod0 : tail % (q : ℤ) = 0 := by omega
      simp [cycAdjPinch, hmod0] at hbad
    cases segs with
    | nil =>
      by_cases hr0 : (tail % (q : ℤ)).toNat = 0
      · obtain ⟨hxs, hxt⟩ := actXinv_val_nil_zero hq ⟨[], tail, valid⟩ hr0 rfl
        simp only [actY]
        refine ⟨by rw [hxs]; rfl, ⟨0, [], hxs⟩, ?_⟩
        rw [hxt, Int.add_comm, Int.mul_comm _ (p : ℤ), Int.add_mul_emod_self_left]
      · obtain ⟨hxs, hxt⟩ := actXinv_val_nonzero hq ⟨[], tail, valid⟩ hr0
        simp only [actY]
        refine ⟨by rw [hxs]; rfl, ⟨(tail % (q : ℤ)).toNat, [], hxs⟩, ?_⟩
        rw [hxt, Int.add_comm, Int.mul_comm _ (p : ℤ), Int.add_mul_emod_self_left]
    | cons hd rest =>
      obtain ⟨sPrev, rPrev⟩ := hd
      cases sPrev
      · by_cases hr0 : (tail % (q : ℤ)).toNat = 0
        · obtain ⟨hxs, hxt⟩ := actXinv_val_cons_false_zero hq ⟨(false, rPrev) :: rest, tail, valid⟩ hr0 rfl
          simp only [actY]
          refine ⟨by rw [hxs]; simp, ⟨0, (false, rPrev) :: rest, hxs⟩, ?_⟩
          rw [hxt, Int.add_comm, Int.mul_comm _ (p : ℤ), Int.add_mul_emod_self_left]
        · obtain ⟨hxs, hxt⟩ := actXinv_val_nonzero hq ⟨(false, rPrev) :: rest, tail, valid⟩ hr0
          simp only [actY]
          refine ⟨by rw [hxs]; rfl, ⟨(tail % (q : ℤ)).toNat, (false, rPrev) :: rest, hxs⟩, ?_⟩
          rw [hxt, Int.add_comm, Int.mul_comm _ (p : ℤ), Int.add_mul_emod_self_left]
      · have hne0 : (tail % (q : ℤ)).toNat ≠ 0 := fun hr0 => hr0_case hr0 rPrev rest rfl
        obtain ⟨hxs, hxt⟩ := actXinv_val_nonzero hq ⟨(true, rPrev) :: rest, tail, valid⟩ hne0
        simp only [actY]
        refine ⟨by rw [hxs]; rfl, ⟨(tail % (q : ℤ)).toNat, (true, rPrev) :: rest, hxs⟩, ?_⟩
        rw [hxt, Int.add_comm, Int.mul_comm _ (p : ℤ), Int.add_mul_emod_self_left]
  · simp only [↓reduceIte]
    rw [nfApply_of0]
    have hrm := int_toNat_emod_eq_self hp (t := tail)
    have hr0_case : (tail % (p : ℤ)).toNat = 0 → ∀ r' rest, segs = (false, r') :: rest → False := by
      intro hr0 r' rest hsegs
      have hbad := hgood false r' rest hsegs
      have hmod0 : tail % (p : ℤ) = 0 := by omega
      simp [cycAdjPinch, hmod0] at hbad
    cases segs with
    | nil =>
      by_cases hr0 : (tail % (p : ℤ)).toNat = 0
      · obtain ⟨hxs, hxt⟩ := actX_val_nil_zero hp ⟨[], tail, valid⟩ hr0 rfl
        simp only [actY]
        refine ⟨by rw [hxs]; rfl, ⟨0, [], hxs⟩, ?_⟩
        rw [hxt, Int.add_comm, Int.mul_comm _ (q : ℤ), Int.add_mul_emod_self_left]
      · obtain ⟨hxs, hxt⟩ := actX_val_nonzero hp ⟨[], tail, valid⟩ hr0
        simp only [actY]
        refine ⟨by rw [hxs]; rfl, ⟨(tail % (p : ℤ)).toNat, [], hxs⟩, ?_⟩
        rw [hxt, Int.add_comm, Int.mul_comm _ (q : ℤ), Int.add_mul_emod_self_left]
    | cons hd rest =>
      obtain ⟨sPrev, rPrev⟩ := hd
      cases sPrev
      · have hne0 : (tail % (p : ℤ)).toNat ≠ 0 := fun hr0 => hr0_case hr0 rPrev rest rfl
        obtain ⟨hxs, hxt⟩ := actX_val_nonzero hp ⟨(false, rPrev) :: rest, tail, valid⟩ hne0
        simp only [actY]
        refine ⟨by rw [hxs]; rfl, ⟨(tail % (p : ℤ)).toNat, (false, rPrev) :: rest, hxs⟩, ?_⟩
        rw [hxt, Int.add_comm, Int.mul_comm _ (q : ℤ), Int.add_mul_emod_self_left]
      · by_cases hr0 : (tail % (p : ℤ)).toNat = 0
        · obtain ⟨hxs, hxt⟩ := actX_val_cons_true_zero hp ⟨(true, rPrev) :: rest, tail, valid⟩ hr0 rfl
          simp only [actY]
          refine ⟨by rw [hxs]; simp, ⟨0, (true, rPrev) :: rest, hxs⟩, ?_⟩
          rw [hxt, Int.add_comm, Int.mul_comm _ (q : ℤ), Int.add_mul_emod_self_left]
        · obtain ⟨hxs, hxt⟩ := actX_val_nonzero hp ⟨(true, rPrev) :: rest, tail, valid⟩ hr0
          simp only [actY]
          refine ⟨by rw [hxs]; rfl, ⟨(tail % (p : ℤ)).toNat, (true, rPrev) :: rest, hxs⟩, ?_⟩
          rw [hxt, Int.add_comm, Int.mul_comm _ (q : ℤ), Int.add_mul_emod_self_left]

private theorem nfApply_cycChain {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∀ (c : CycWord) (hc_ne : c ≠ []), cycChainPinchFree p q c = true → ∀ (nf : BSNF p q),
      (∀ sPrev rPrev rest, nf.segs = (sPrev, rPrev) :: rest →
        cycAdjPinch p q sPrev nf.tail (c.head hc_ne).1 = false) →
      let nf' := nfApply hp hq nf (wordOfCyc c)
      nf'.segs.length = nf.segs.length + c.length ∧
      (∃ rLast rest, nf'.segs = ((c.getLast hc_ne).1, rLast) :: rest) ∧
      (if (c.getLast hc_ne).1 then nf'.tail % (q : ℤ) = (c.getLast hc_ne).2 % (q : ℤ)
       else nf'.tail % (p : ℤ) = (c.getLast hc_ne).2 % (p : ℤ))
  | [], hne, _, _, _ => absurd rfl hne
  | [(s, a)], _, _, nf, hgood => by
    have hs := nfApply_step_nonpinch hp hq nf s a hgood
    simpa [wordOfCyc, nfApply_mul, nfApply_one] using hs
  | (s1, a1) :: (s2, a2) :: rest, _, hc, nf, hgood => by
    simp only [cycChainPinchFree, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨hnopinch12, hchain_tl⟩ := hc
    have hs1 := nfApply_step_nonpinch hp hq nf s1 a1 hgood
    rcases hs1 with ⟨hlen1, ⟨rNew, restSegs, hseg1⟩, hmod1⟩
    let nf1 := nfApply hp hq nf ((if s1 then FreeGroup.of 0 else (FreeGroup.of 0)⁻¹) * (FreeGroup.of 1) ^ a1)
    have hgood1 : ∀ sPrev rPrev rest0, nf1.segs = (sPrev, rPrev) :: rest0 →
        cycAdjPinch p q sPrev nf1.tail s2 = false := by
      intro sPrev rPrev rest0 hsp
      rw [hseg1] at hsp
      injection hsp with hhead _
      have hsEq : sPrev = s1 := (congrArg Prod.fst hhead).symm
      rw [hsEq]
      cases s1 <;> cases s2
      · simp [cycAdjPinch]
      · simp only [cycAdjPinch, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false] at hnopinch12 ⊢
        rw [← hmod1] at hnopinch12; exact hnopinch12
      · simp only [cycAdjPinch, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or] at hnopinch12 ⊢
        rw [← hmod1] at hnopinch12; exact hnopinch12
      · simp [cycAdjPinch]
    have hrec := nfApply_cycChain hp hq ((s2, a2) :: rest) (List.cons_ne_nil _ _) hchain_tl nf1 hgood1
    rcases hrec with ⟨hlen2, hlast2, hmod2⟩
    have hmul_w : wordOfCyc ((s1, a1) :: (s2, a2) :: rest) =
        ((if s1 then FreeGroup.of 0 else (FreeGroup.of 0)⁻¹) * (FreeGroup.of 1) ^ a1) *
          wordOfCyc ((s2, a2) :: rest) := rfl
    rw [hmul_w, nfApply_mul]
    have hlen_eq : (nfApply hp hq (nfApply hp hq nf ((if s1 then FreeGroup.of 0 else (FreeGroup.of 0)⁻¹) *
        FreeGroup.of 1 ^ a1)) (wordOfCyc ((s2, a2) :: rest))).segs.length =
        nf.segs.length + ((s1, a1) :: (s2, a2) :: rest).length := by
      dsimp only [nf1] at hlen2
      rw [hlen2, hlen1]
      simp only [List.length_cons]
      omega
    exact ⟨hlen_eq, hlast2, hmod2⟩

theorem britLen_pow_of_cycPinchFree {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (c : CycWord) (hne : c ≠ []) (hc : cycPinchFree p q c = true) (m : ℕ) :
    britLen p q hp hq ((wordOfCyc c) ^ m) = m * c.length := by
  cases hcd : c with
  | nil => exact absurd hcd hne
  | cons hd tl =>
    rcases hd with ⟨s0, a0⟩
    subst hcd
    simp only [cycPinchFree, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨hchain, hwrap⟩ := hc
    have hinv : ∀ k : ℕ,
        let nf := nfApply hp hq (nfId p q) ((wordOfCyc ((s0, a0) :: tl)) ^ k)
        nf.segs.length = k * ((s0, a0) :: tl).length ∧
        (k = 0 ∨
          ((∃ rLast rest, nf.segs = ((((s0, a0) :: tl).getLast (List.cons_ne_nil _ _)).1, rLast) :: rest) ∧
           (if (((s0, a0) :: tl).getLast (List.cons_ne_nil _ _)).1
            then nf.tail % (q : ℤ) = (((s0, a0) :: tl).getLast (List.cons_ne_nil _ _)).2 % (q : ℤ)
            else nf.tail % (p : ℤ) = (((s0, a0) :: tl).getLast (List.cons_ne_nil _ _)).2 % (p : ℤ)))) := by
      intro k
      induction k with
      | zero => simp [nfApply_one, nfId]
      | succ k ih =>
        dsimp only at ih ⊢
        rcases ih with ⟨hlen_k, hk0 | ⟨⟨rLast, rest, hseg_k⟩, hmod_k⟩⟩
        · have hk_zero : k = 0 := hk0
          subst hk_zero
          simp only [zero_add, pow_one]
          have hgood : ∀ sPrev rPrev rest0, (nfId p q).segs = (sPrev, rPrev) :: rest0 →
              cycAdjPinch p q sPrev (nfId p q).tail s0 = false := by
            intro _ _ _ hs; simp [nfId] at hs
          have hstep := nfApply_cycChain hp hq ((s0, a0) :: tl) (List.cons_ne_nil _ _) hchain (nfId p q) hgood
          exact ⟨by simpa [nfId] using hstep.1, Or.inr ⟨hstep.2.1, hstep.2.2⟩⟩
        · have hgood : ∀ sPrev rPrev rest0,
              (nfApply hp hq (nfId p q) ((wordOfCyc ((s0, a0) :: tl)) ^ k)).segs = (sPrev, rPrev) :: rest0 →
              cycAdjPinch p q sPrev (nfApply hp hq (nfId p q) ((wordOfCyc ((s0, a0) :: tl)) ^ k)).tail s0 = false := by
            intro sPrev rPrev rest0 hsp
            rw [hseg_k] at hsp
            injection hsp with hhd _
            have hsEq : sPrev = (((s0, a0) :: tl).getLast (List.cons_ne_nil (s0, a0) tl)).1 :=
              (congrArg Prod.fst hhd).symm
            rw [hsEq]
            cases hls : (((s0, a0) :: tl).getLast (List.cons_ne_nil (s0, a0) tl)).1 <;> cases s0
            · simp [cycAdjPinch]
            · simp only [hls, Bool.false_eq_true, ↓reduceIte] at hmod_k
              simp only [cycAdjPinch, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false]
              simp only [cycAdjPinch, hls, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false] at hwrap
              rw [← hmod_k] at hwrap; exact hwrap
            · simp only [hls, ↓reduceIte] at hmod_k
              simp only [cycAdjPinch, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or]
              simp only [cycAdjPinch, hls, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or] at hwrap
              rw [← hmod_k] at hwrap; exact hwrap
            · simp [cycAdjPinch]
          have hstep := nfApply_cycChain hp hq ((s0, a0) :: tl) (List.cons_ne_nil _ _) hchain _ hgood
          rw [pow_succ, nfApply_mul]
          refine ⟨?_, Or.inr ⟨hstep.2.1, hstep.2.2⟩⟩
          rw [hstep.1, hlen_k, Nat.succ_mul]
    exact (hinv m).1

/-- **Collins' Lemma for ALL `BS(p, q)` (`p, q ≥ 1`):**
Any two cyclically pinch-free words whose images in `BS(p, q)` are conjugate up to inversion
have the exact same cyclic Britton `x`-syllable count. -/
theorem collins_cycBritLen_eq_of_conj {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (c1 c2 : CycWord) (hne1 : c1 ≠ []) (hne2 : c2 ≠ [])
    (hc1 : cycPinchFree p q c1 = true) (hc2 : cycPinchFree p q c2 = true)
    (h : Word 2) (sgn : Bool)
    (hconj : bsMk p q (wordOfCyc c1) =
      bsMk p q (h * (if sgn then wordOfCyc c2 else (wordOfCyc c2)⁻¹) * h⁻¹)) :
    c1.length = c2.length := by
  have hineq : ∀ u1 u2 : CycWord, ∀ hu1 : u1 ≠ [], ∀ hu2 : u2 ≠ [],
      cycPinchFree p q u1 = true → cycPinchFree p q u2 = true →
      ∀ (g : Word 2) (σ : Bool),
      bsMk p q (wordOfCyc u1) = bsMk p q (g * (if σ then wordOfCyc u2 else (wordOfCyc u2)⁻¹) * g⁻¹) →
      u1.length ≤ u2.length := by
    intro u1 u2 hu1 hu2 hcu1 hcu2 g σ hg
    let m := 2 * britLen p q hp hq g + 1
    have hpow : bsMk p q ((wordOfCyc u1) ^ m) =
        bsMk p q (g * ((if σ then wordOfCyc u2 else (wordOfCyc u2)⁻¹) ^ m) * g⁻¹) := by
      have hm1 := congrArg (fun z => z ^ m) hg
      simpa only [map_pow, map_mul, map_inv, conj_pow] using hm1
    have hlen1 := britLen_pow_of_cycPinchFree hp hq u1 hu1 hcu1 m
    have hlen2 : britLen p q hp hq ((if σ then wordOfCyc u2 else (wordOfCyc u2)⁻¹) ^ m) = m * u2.length := by
      cases σ
      · simp only [Bool.false_eq_true, ↓reduceIte, inv_pow, britLen_inv]
        exact britLen_pow_of_cycPinchFree hp hq u2 hu2 hcu2 m
      · exact britLen_pow_of_cycPinchFree hp hq u2 hu2 hcu2 m
    have hbound : m * u1.length ≤ 2 * britLen p q hp hq g + m * u2.length := by
      rw [← hlen1, ← hlen2]
      have hbr_eq : britLen p q hp hq ((wordOfCyc u1) ^ m) =
          britLen p q hp hq (g * ((if σ then wordOfCyc u2 else (wordOfCyc u2)⁻¹) ^ m) * g⁻¹) := by
        simp only [britLen]; rw [nfApply_eq_of_bsMk_eq hp hq hpow]
      rw [hbr_eq]
      have hb1 := britLen_mul_le hp hq (g * ((if σ then wordOfCyc u2 else (wordOfCyc u2)⁻¹) ^ m)) g⁻¹
      have hb2 := britLen_mul_le hp hq g ((if σ then wordOfCyc u2 else (wordOfCyc u2)⁻¹) ^ m)
      rw [britLen_inv] at hb1
      omega
    have hm_gt : 2 * britLen p q hp hq g < m := by omega
    nlinarith
  have h12 := hineq c1 c2 hne1 hne2 hc1 hc2 h sgn hconj
  have hconj2 : bsMk p q (wordOfCyc c2) =
      bsMk p q (h⁻¹ * (if sgn then wordOfCyc c1 else (wordOfCyc c1)⁻¹) * (h⁻¹)⁻¹) := by
    have hh := congrArg (fun z => bsMk p q h⁻¹ * z * bsMk p q h) hconj
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte] at hh ⊢
      have hh2 := congrArg (fun z => z⁻¹) hh
      simp only [map_mul, map_inv] at hh2 ⊢
      group at hh2 ⊢
      exact hh2.symm
    · simp only [↓reduceIte] at hh ⊢
      simp only [map_mul, map_inv] at hh ⊢
      group at hh ⊢
      exact hh.symm
  have h21 := hineq c2 c1 hne2 hne1 hc2 hc1 h⁻¹ sgn hconj2
  omega

/-! ## Section 4: Unconditional `FL-17` Obstruction Theorem -/

private theorem isPrimitive_x_sgn_pow_y (sgn : Bool) (k : ℤ) :
    IsPrimitive ((if sgn then gx else gx⁻¹) * gy ^ k) := by
  have hprim_gy : IsPrimitive (gx * gy ^ k) := by
    let φ : F ≃* F := autOf (gx * gy ^ k) gy (gx * gy ^ (-k)) gy
      (by simp [gx, gy, map_mul, map_zpow])
      (by simp [gy])
      (by simp [gx, gy, map_mul, map_zpow])
      (by simp [gy])
    exact ⟨φ, by dsimp [φ]; exact autOf_gx _ _ _ _ _ _ _ _⟩
  cases sgn
  · refine ⟨autOf (gx⁻¹ * gy ^ k) gy (gy ^ k * gx⁻¹) gy
        (by
          simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
            Matrix.cons_val_one, gy]
          rw [mul_inv_rev, inv_inv, ← zpow_neg]; group)
        (by simp [gy])
        (by
          simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
            Matrix.cons_val_one, gy]
          rw [mul_inv_rev, inv_inv, ← zpow_neg]; group)
        (by simp [gy]), by simp [gx]⟩
  · exact hprim_gy

/-- **`FL-17` Algebraic Core Obstruction:**
In `BS(n, n + 1)` (`n ≥ 1`), if `|e_x(w)| = 1` and `w` is `BS`-conjugate to a cyclic pinch-free
word `c` with `c.length ≠ 1`, then NO primitive element `u ∈ F₂` can be `BS`-conjugate to `w^{±1}`. -/
theorem FL17_no_primitive_in_BS_class (n : ℕ) (hn : 1 ≤ n) (w : Word 2)
    (hex : Int.natAbs (Bluepug.expSum 0 w) = 1)
    (c : CycWord) (hne : c ≠ []) (hc : cycPinchFree n (n + 1) c = true) (hclen : c.length ≠ 1)
    (hcw : ∃ g : Word 2, bsMk n (n + 1) w = bsMk n (n + 1) (g * wordOfCyc c * g⁻¹)) :
    ∀ u : Word 2, IsPrimitive u →
      ¬ ∃ (h : Word 2) (σ : Bool),
        bsMk n (n + 1) u = bsMk n (n + 1) (h * (if σ then w else w⁻¹) * h⁻¹) := by
  intro u hu ⟨h, σ, huw⟩
  have hex_rel : Bluepug.expSum 0 (bsRel n (n + 1)) = 0 := by
    simp [bsRel, Bluepug.expSum_mul, Bluepug.expSum_inv, Bluepug.expSum_of,
      ShearDistance.expSum_pow]
  have hex_nc : ∀ z ∈ bsNC n (n + 1), Bluepug.expSum 0 z = 0 := by
    let K : Subgroup (Word 2) :=
      { carrier := { z | Bluepug.expSum 0 z = 0 }
        one_mem' := by simp
        mul_mem' := fun ha hb => by simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [Bluepug.expSum_mul, ha, hb, add_zero]
        inv_mem' := fun ha => by simp only [Set.mem_setOf_eq] at ha ⊢; rw [Bluepug.expSum_inv, ha, neg_zero] }
    have hKN : K.Normal := ⟨fun z hz g => by
      simp only [Subgroup.mem_mk, K] at hz ⊢
      change Bluepug.expSum 0 z = 0 at hz
      change Bluepug.expSum 0 (g * z * g⁻¹) = 0
      rw [Bluepug.expSum_mul, Bluepug.expSum_mul, Bluepug.expSum_inv, hz]; ring⟩
    have hsub : bsNC n (n + 1) ≤ K :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hex_rel)
    exact fun z hz => hsub hz
  have hex_eq : ∀ a b : Word 2, bsMk n (n + 1) a = bsMk n (n + 1) b →
      Bluepug.expSum 0 a = Bluepug.expSum 0 b := by
    intro a b hab
    have hmem : a⁻¹ * b ∈ bsNC n (n + 1) := QuotientGroup.eq.mp hab
    have h0 := hex_nc _ hmem
    rw [Bluepug.expSum_mul, Bluepug.expSum_inv] at h0
    omega
  have hex_u := hex_eq u _ huw
  rw [Bluepug.expSum_mul, Bluepug.expSum_mul, Bluepug.expSum_inv] at hex_u
  have hex_u_abs : Int.natAbs (Bluepug.expSum 0 u) = 1 := by
    cases σ <;> simp_all [Bluepug.expSum_inv, Int.natAbs_neg]
  have hsgn : ∃ sgn : Bool, Bluepug.expSum 0 u = if sgn then 1 else -1 := by
    rcases Int.natAbs_eq (Bluepug.expSum 0 u) with hp1 | hn1
    · exact ⟨true, by rw [hp1, hex_u_abs]; rfl⟩
    · exact ⟨false, by rw [hn1, hex_u_abs]; rfl⟩
  obtain ⟨sgn, hsgn⟩ := hsgn
  let q : ℤ := Bluepug.expSum 1 u
  let v : Word 2 := (if sgn then gx else gx⁻¹) * gy ^ q
  have hv_prim : IsPrimitive v := isPrimitive_x_sgn_pow_y sgn q
  have hv0 : Bluepug.expSum 0 v = Bluepug.expSum 0 u := by
    cases sgn <;>
      simp only [Bool.false_eq_true, ↓reduceIte, v, gx, gy, Bluepug.expSum_mul, Bluepug.expSum_inv,
        Bluepug.expSum_of, ShearDistance.expSum_zpow, hsgn] <;>
      simp
  have hv1 : Bluepug.expSum 1 v = Bluepug.expSum 1 u := by
    cases sgn <;>
      simp only [Bool.false_eq_true, ↓reduceIte, v, gx, gy, q, Bluepug.expSum_mul, Bluepug.expSum_inv,
        Bluepug.expSum_of, ShearDistance.expSum_zpow] <;>
      simp
  have hconj_F2 : IsConj u v := primitive_conj_of_expSum u v hu hv_prim hv0.symm hv1.symm
  obtain ⟨a, ha⟩ := isConj_iff.mp hconj_F2
  -- Now v = wordOfCyc [(sgn, q)] is BS-conjugate to c^{±1}
  let cv : CycWord := [(sgn, q)]
  have hv_cyc : v = wordOfCyc cv := by simp [wordOfCyc, cv, v, gx, gy]
  have hcv_pf : cycPinchFree n (n + 1) cv = true := by
    cases sgn <;>
      simp only [cv, cycPinchFree, cycChainPinchFree, cycAdjPinch, List.getLast_singleton] <;> rfl
  obtain ⟨g, hcw⟩ := hcw
  have hconj_BS : bsMk n (n + 1) (wordOfCyc cv) =
      bsMk n (n + 1) ((a * h * g) *
        (if σ then wordOfCyc c else (wordOfCyc c)⁻¹) *
        (a * h * g)⁻¹) := by
    have hau : v = a * u * a⁻¹ := ha.symm
    rw [← hv_cyc, hau]
    cases σ
    · simp only [Bool.false_eq_true, ↓reduceIte] at huw ⊢
      simp only [map_mul, map_inv] at huw ⊢
      rw [huw, hcw]
      simp only [map_mul, map_inv]
      group
    · simp only [↓reduceIte] at huw ⊢
      simp only [map_mul, map_inv] at huw ⊢
      rw [huw, hcw]
      simp only [map_mul, map_inv]
      group
  have hlen_eq := collins_cycBritLen_eq_of_conj (by omega) (by omega) cv c
    (List.cons_ne_nil _ _) hne hcv_pf hc (a * h * g) σ hconj_BS
  simp [cv] at hlen_eq
  exact hclen hlen_eq.symm

private theorem move_ge_14 (m : ℕ) (hm : 14 ≤ m) (S : Relators 2) : move m S = S := by
  simp only [move, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega,
    show m ≠ 3 by omega, show m ≠ 4 by omega, show m ≠ 5 by omega,
    show ¬ m < 10 by omega, show ¬ m < 14 by omega, ↓reduceIte]

/-- Frozen-slot invariance for plain AC steps preserving slot `b` modulo `F₂`-conjugacy/inversion. -/
theorem FL17_frozen_slot_plain_obstruction {n : ℕ} (hn : 1 ≤ n)
    (γ : Word 2 ≃* Word 2) (b : Fin 2)
    (R : Relators 2)
    (hbs : ∃ g : Word 2, ∃ δ : Bool,
      R b = g * γ (if δ then bsRel n (n + 1) else (bsRel n (n + 1))⁻¹) * g⁻¹)
    (hw_ex : Int.natAbs (Bluepug.expSum 0 (γ.symm (R (Fin.mk (1 - b.val) (by omega))))) = 1)
    (c : CycWord) (hne : c ≠ []) (hc : cycPinchFree n (n + 1) c = true) (hclen : c.length ≠ 1)
    (hcw : ∃ g : Word 2, bsMk n (n + 1) (γ.symm (R (Fin.mk (1 - b.val) (by omega)))) =
      bsMk n (n + 1) (g * wordOfCyc c * g⁻¹))
    {ms : List ℕ}
    (hfrozen : ∀ m ∈ ms,
      (b = 0 → m ≠ 2 ∧ m ≠ 3) ∧ (b = 1 → m ≠ 4 ∧ m ≠ 5)) :
    ¬ IsPrimitive (γ.symm (applyRoute R ms (Fin.mk (1 - b.val) (by omega)))) ∧
      applyRoute R ms ≠ AC.standard 2 := by
  let other : Fin 2 := Fin.mk (1 - b.val) (by omega)
  have hinv : ∀ (ms' : List ℕ) (S : Relators 2),
      (∀ m ∈ ms', (b = 0 → m ≠ 2 ∧ m ≠ 3) ∧ (b = 1 → m ≠ 4 ∧ m ≠ 5)) →
      (∃ g : Word 2, ∃ δ : Bool,
        S b = g * γ (if δ then bsRel n (n + 1) else (bsRel n (n + 1))⁻¹) * g⁻¹) →
      (∃ h : Word 2, ∃ σ : Bool,
        bsMk n (n + 1) (γ.symm (S other)) =
          bsMk n (n + 1) (h * (if σ then γ.symm (R other) else (γ.symm (R other))⁻¹) * h⁻¹)) →
      (∃ g : Word 2, ∃ δ : Bool,
        applyRoute S ms' b = g * γ (if δ then bsRel n (n + 1) else (bsRel n (n + 1))⁻¹) * g⁻¹) ∧
      (∃ h : Word 2, ∃ σ : Bool,
        bsMk n (n + 1) (γ.symm (applyRoute S ms' other)) =
          bsMk n (n + 1) (h * (if σ then γ.symm (R other) else (γ.symm (R other))⁻¹) * h⁻¹)) := by
    intro ms'
    induction ms' with
    | nil =>
      intro S _ hbsS ⟨h, σ, hoS⟩
      exact ⟨hbsS, ⟨h, σ, hoS⟩⟩
    | cons m tl ih =>
      intro S hmS hbsS hoS
      have hmf := hmS m List.mem_cons_self
      have htl := fun x hx => hmS x (List.mem_cons_of_mem m hx)
      apply ih (move m S) htl
      · rcases hbsS with ⟨g, δ, hgS⟩
        have hm14 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨
            m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ 14 ≤ m := by omega
        rcases b with ⟨bv, hbv⟩
        have hb01 : bv = 0 ∨ bv = 1 := by omega
        rcases hb01 with rfl | rfl
        · have hb23 := hmf.1 rfl
          have h0_eq : (⟨0, hbv⟩ : Fin 2) = 0 := rfl
          rw [h0_eq] at hgS ⊢
          rcases hm14 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hmge
          · refine ⟨g, !δ, ?_⟩
            rw [show move 0 S 0 = (S 0)⁻¹ from by simp [move], hgS]
            cases δ <;> simp <;> group
          · refine ⟨g, δ, by rw [show move 1 S 0 = S 0 from by simp [move], hgS]⟩
          · exact absurd rfl hb23.1
          · exact absurd rfl hb23.2
          · refine ⟨g, δ, by rw [show move 4 S 0 = S 0 from by simp [move], hgS]⟩
          · refine ⟨g, δ, by rw [show move 5 S 0 = S 0 from by simp [move], hgS]⟩
          · refine ⟨conjLetter 0 * g, δ, ?_⟩
            rw [show move 6 S 0 = conjLetter 0 * S 0 * (conjLetter 0)⁻¹ from by simp [move], hgS]; group
          · refine ⟨conjLetter 1 * g, δ, ?_⟩
            rw [show move 7 S 0 = conjLetter 1 * S 0 * (conjLetter 1)⁻¹ from by simp [move], hgS]; group
          · refine ⟨conjLetter 2 * g, δ, ?_⟩
            rw [show move 8 S 0 = conjLetter 2 * S 0 * (conjLetter 2)⁻¹ from by simp [move], hgS]; group
          · refine ⟨conjLetter 3 * g, δ, ?_⟩
            rw [show move 9 S 0 = conjLetter 3 * S 0 * (conjLetter 3)⁻¹ from by simp [move], hgS]; group
          · refine ⟨g, δ, by rw [show move 10 S 0 = S 0 from by simp [move], hgS]⟩
          · refine ⟨g, δ, by rw [show move 11 S 0 = S 0 from by simp [move], hgS]⟩
          · refine ⟨g, δ, by rw [show move 12 S 0 = S 0 from by simp [move], hgS]⟩
          · refine ⟨g, δ, by rw [show move 13 S 0 = S 0 from by simp [move], hgS]⟩
          · refine ⟨g, δ, ?_⟩
            rw [move_ge_14 m hmge S, hgS]
        · have hb45 := hmf.2 rfl
          have h1_eq : (⟨1, hbv⟩ : Fin 2) = 1 := rfl
          rw [h1_eq] at hgS ⊢
          rcases hm14 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hmge
          · refine ⟨g, δ, by rw [show move 0 S 1 = S 1 from by simp [move], hgS]⟩
          · refine ⟨g, !δ, ?_⟩
            rw [show move 1 S 1 = (S 1)⁻¹ from by simp [move], hgS]
            cases δ <;> simp <;> group
          · refine ⟨g, δ, by rw [show move 2 S 1 = S 1 from by simp [move], hgS]⟩
          · refine ⟨g, δ, by rw [show move 3 S 1 = S 1 from by simp [move], hgS]⟩
          · exact absurd rfl hb45.1
          · exact absurd rfl hb45.2
          · refine ⟨g, δ, by rw [show move 6 S 1 = S 1 from by simp [move], hgS]⟩
          · refine ⟨g, δ, by rw [show move 7 S 1 = S 1 from by simp [move], hgS]⟩
          · refine ⟨g, δ, by rw [show move 8 S 1 = S 1 from by simp [move], hgS]⟩
          · refine ⟨g, δ, by rw [show move 9 S 1 = S 1 from by simp [move], hgS]⟩
          · refine ⟨conjLetter 0 * g, δ, ?_⟩
            rw [show move 10 S 1 = conjLetter 0 * S 1 * (conjLetter 0)⁻¹ from by simp [move], hgS]; group
          · refine ⟨conjLetter 1 * g, δ, ?_⟩
            rw [show move 11 S 1 = conjLetter 1 * S 1 * (conjLetter 1)⁻¹ from by simp [move], hgS]; group
          · refine ⟨conjLetter 2 * g, δ, ?_⟩
            rw [show move 12 S 1 = conjLetter 2 * S 1 * (conjLetter 2)⁻¹ from by simp [move], hgS]; group
          · refine ⟨conjLetter 3 * g, δ, ?_⟩
            rw [show move 13 S 1 = conjLetter 3 * S 1 * (conjLetter 3)⁻¹ from by simp [move], hgS]; group
          · refine ⟨g, δ, ?_⟩
            rw [move_ge_14 m hmge S, hgS]
      · rcases hbsS with ⟨g, δ, hgS⟩
        rcases hoS with ⟨h, σ, ho⟩
        have hSb_bs : bsMk n (n + 1) (γ.symm (S b)) = 1 := by
          rw [hgS]
          simp only [map_mul, map_inv, γ.symm_apply_apply]
          have hrel1 : bsMk n (n + 1) (if δ then bsRel n (n + 1) else (bsRel n (n + 1))⁻¹) = 1 := by
            cases δ <;> simp [bsMk_rel_eq_one]
          simp only [hrel1, mul_one, mul_inv_cancel]
        have hm14 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨
            m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ 14 ≤ m := by omega
        rcases b with ⟨bv, hbv⟩
        have hb01 : bv = 0 ∨ bv = 1 := by omega
        rcases hb01 with rfl | rfl
        · have hb0 : (⟨0, hbv⟩ : Fin 2) = 0 := rfl
          rw [hb0] at hSb_bs
          have hother : other = 1 := by apply Fin.ext; simp [other]
          rw [hother] at ho ⊢
          rcases hm14 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hmge
          · exact ⟨h, σ, by rw [show move 0 S 1 = S 1 from by simp [move]]; exact ho⟩
          · refine ⟨h, !σ, ?_⟩
            rw [show move 1 S 1 = (S 1)⁻¹ from by simp [move], map_inv, map_inv]
            cases σ
            · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true] at ho ⊢
              rw [ho]; simp only [map_mul, map_inv]; group
            · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true] at ho ⊢
              rw [ho]; simp only [map_mul, map_inv]; group
          · exact ⟨h, σ, by rw [show move 2 S 1 = S 1 from by simp [move]]; exact ho⟩
          · exact ⟨h, σ, by rw [show move 3 S 1 = S 1 from by simp [move]]; exact ho⟩
          · refine ⟨h, σ, ?_⟩
            rw [show move 4 S 1 = S 1 * S 0 from by simp [move], map_mul, map_mul, hSb_bs, mul_one]
            exact ho
          · refine ⟨h, σ, ?_⟩
            rw [show move 5 S 1 = S 1 * (S 0)⁻¹ from by simp [move], map_mul, map_inv,
              map_mul, map_inv, hSb_bs, inv_one, mul_one]
            exact ho
          · exact ⟨h, σ, by rw [show move 6 S 1 = S 1 from by simp [move]]; exact ho⟩
          · exact ⟨h, σ, by rw [show move 7 S 1 = S 1 from by simp [move]]; exact ho⟩
          · exact ⟨h, σ, by rw [show move 8 S 1 = S 1 from by simp [move]]; exact ho⟩
          · exact ⟨h, σ, by rw [show move 9 S 1 = S 1 from by simp [move]]; exact ho⟩
          · refine ⟨γ.symm (conjLetter 0) * h, σ, ?_⟩
            rw [show move 10 S 1 = conjLetter 0 * S 1 * (conjLetter 0)⁻¹ from by simp [move]]
            simp only [map_mul, map_inv, ho, mul_assoc]; group
          · refine ⟨γ.symm (conjLetter 1) * h, σ, ?_⟩
            rw [show move 11 S 1 = conjLetter 1 * S 1 * (conjLetter 1)⁻¹ from by simp [move]]
            simp only [map_mul, map_inv, ho, mul_assoc]; group
          · refine ⟨γ.symm (conjLetter 2) * h, σ, ?_⟩
            rw [show move 12 S 1 = conjLetter 2 * S 1 * (conjLetter 2)⁻¹ from by simp [move]]
            simp only [map_mul, map_inv, ho, mul_assoc]; group
          · refine ⟨γ.symm (conjLetter 3) * h, σ, ?_⟩
            rw [show move 13 S 1 = conjLetter 3 * S 1 * (conjLetter 3)⁻¹ from by simp [move]]
            simp only [map_mul, map_inv, ho, mul_assoc]; group
          · refine ⟨h, σ, ?_⟩
            rw [move_ge_14 m hmge S]; exact ho
        · have hb1 : (⟨1, hbv⟩ : Fin 2) = 1 := rfl
          rw [hb1] at hSb_bs
          have hother : other = 0 := by apply Fin.ext; simp [other]
          rw [hother] at ho ⊢
          rcases hm14 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hmge
          · refine ⟨h, !σ, ?_⟩
            rw [show move 0 S 0 = (S 0)⁻¹ from by simp [move], map_inv, map_inv]
            cases σ
            · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true] at ho ⊢
              rw [ho]; simp only [map_mul, map_inv]; group
            · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true] at ho ⊢
              rw [ho]; simp only [map_mul, map_inv]; group
          · exact ⟨h, σ, by rw [show move 1 S 0 = S 0 from by simp [move]]; exact ho⟩
          · refine ⟨h, σ, ?_⟩
            rw [show move 2 S 0 = S 0 * S 1 from by simp [move], map_mul, map_mul, hSb_bs, mul_one]
            exact ho
          · refine ⟨h, σ, ?_⟩
            rw [show move 3 S 0 = S 0 * (S 1)⁻¹ from by simp [move], map_mul, map_inv,
              map_mul, map_inv, hSb_bs, inv_one, mul_one]
            exact ho
          · exact ⟨h, σ, by rw [show move 4 S 0 = S 0 from by simp [move]]; exact ho⟩
          · exact ⟨h, σ, by rw [show move 5 S 0 = S 0 from by simp [move]]; exact ho⟩
          · refine ⟨γ.symm (conjLetter 0) * h, σ, ?_⟩
            rw [show move 6 S 0 = conjLetter 0 * S 0 * (conjLetter 0)⁻¹ from by simp [move]]
            simp only [map_mul, map_inv, ho, mul_assoc]; group
          · refine ⟨γ.symm (conjLetter 1) * h, σ, ?_⟩
            rw [show move 7 S 0 = conjLetter 1 * S 0 * (conjLetter 1)⁻¹ from by simp [move]]
            simp only [map_mul, map_inv, ho, mul_assoc]; group
          · refine ⟨γ.symm (conjLetter 2) * h, σ, ?_⟩
            rw [show move 8 S 0 = conjLetter 2 * S 0 * (conjLetter 2)⁻¹ from by simp [move]]
            simp only [map_mul, map_inv, ho, mul_assoc]; group
          · refine ⟨γ.symm (conjLetter 3) * h, σ, ?_⟩
            rw [show move 9 S 0 = conjLetter 3 * S 0 * (conjLetter 3)⁻¹ from by simp [move]]
            simp only [map_mul, map_inv, ho, mul_assoc]; group
          · exact ⟨h, σ, by rw [show move 10 S 0 = S 0 from by simp [move]]; exact ho⟩
          · exact ⟨h, σ, by rw [show move 11 S 0 = S 0 from by simp [move]]; exact ho⟩
          · exact ⟨h, σ, by rw [show move 12 S 0 = S 0 from by simp [move]]; exact ho⟩
          · exact ⟨h, σ, by rw [show move 13 S 0 = S 0 from by simp [move]]; exact ho⟩
          · refine ⟨h, σ, ?_⟩
            rw [move_ge_14 m hmge S]; exact ho
  have hres := hinv ms R hfrozen hbs ⟨1, true, by simp⟩
  have hprim_neg : ¬ IsPrimitive (γ.symm (applyRoute R ms other)) := by
    intro hpr
    exact FL17_no_primitive_in_BS_class n hn (γ.symm (R other)) hw_ex c hne hc hclen hcw
      (γ.symm (applyRoute R ms other)) hpr hres.2
  refine ⟨hprim_neg, ?_⟩
  intro heq
  apply hprim_neg
  have hstd_prim : IsPrimitive (γ.symm (AC.standard 2 other)) := by
    have ho01 : other = 0 ∨ other = 1 := by
      rcases b with ⟨bv, hbv⟩
      have : bv = 0 ∨ bv = 1 := by omega
      rcases this with rfl | rfl
      · right; apply Fin.ext; simp [other]
      · left; apply Fin.ext; simp [other]
    rcases ho01 with h0 | h1
    · rw [h0]; exact ⟨γ.symm, by simp [AC.standard]⟩
    · rw [h1]; refine ⟨autSwap.trans γ.symm, ?_⟩
      simp [AC.standard, autSwap]
  simpa [heq] using hstd_prim

/-! ## Section 5: Computable Sound `Let2` Kernel Checker for `FL-17` -/

inductive Let2 : Type
  | x | X | y | Y
  deriving DecidableEq, Repr

def invLet : Let2 → Let2
  | .x => .X
  | .X => .x
  | .y => .Y
  | .Y => .y

def toAtom : Let2 → Fin 2 × Bool
  | .x => (0, true)
  | .X => (0, false)
  | .y => (1, true)
  | .Y => (1, false)

def toLW (w : List Let2) : LW := w.map toAtom

def toWord2 (w : List Let2) : Word 2 := FreeGroup.mk (toLW w)

def pushLet : List Let2 → List Let2 → List Let2
  | st, [] => st
  | [], a :: t => pushLet [a] t
  | h :: st, a :: t => if a == invLet h then pushLet st t else pushLet (a :: h :: st) t

def reduceL (w : List Let2) : List Let2 := (pushLet [] w).reverse

def mulL (a b : List Let2) : List Let2 := (pushLet a.reverse b).reverse

def invL (a : List Let2) : List Let2 := a.reverse.map invLet

def substL (gx gy : List Let2) (w : List Let2) : List Let2 :=
  let igx := invL gx
  let igy := invL gy
  (w.foldl (fun st a =>
    match a with
    | .x => pushLet st gx
    | .X => pushLet st igx
    | .y => pushLet st gy
    | .Y => pushLet st igy) []).reverse

def cycPeelFuel : ℕ → List Let2 → List Let2
  | 0, w => w
  | _ + 1, [] => []
  | _ + 1, [z] => [z]
  | k + 1, h :: a :: m =>
    if invLet h == (a :: m).getLast (List.cons_ne_nil a m) then
      cycPeelFuel k (a :: m).dropLast
    else h :: a :: m

def cycReduceL (w : List Let2) : List Let2 :=
  let r := reduceL w
  cycPeelFuel r.length r

def toWord2Let : Let2 → Word 2
  | .x => FreeGroup.of 0
  | .X => (FreeGroup.of 0)⁻¹
  | .y => FreeGroup.of 1
  | .Y => (FreeGroup.of 1)⁻¹

theorem toWord2_nil : toWord2 [] = 1 := rfl

theorem toWord2_singleton (a : Let2) : toWord2 [a] = toWord2Let a := by
  cases a <;> rfl

theorem toWord2_append (a b : List Let2) :
    toWord2 (a ++ b) = toWord2 a * toWord2 b := by
  simp only [toWord2, toLW, List.map_append]
  exact FreeGroup.mul_mk.symm

theorem toWord2_cons (a : Let2) (t : List Let2) :
    toWord2 (a :: t) = toWord2Let a * toWord2 t := by
  simpa [toWord2_singleton] using toWord2_append [a] t

theorem toWord2Let_invLet_mul (a : Let2) : toWord2Let a * toWord2Let (invLet a) = 1 := by
  cases a <;> simp [toWord2Let, invLet]

theorem toWord2Let_invLet (a : Let2) : toWord2Let (invLet a) = (toWord2Let a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (toWord2Let_invLet_mul a)

theorem toWord2_pushLet_rev (st t : List Let2) :
    toWord2 (pushLet st t).reverse = toWord2 st.reverse * toWord2 t := by
  induction t generalizing st with
  | nil => simp [pushLet, toWord2_nil]
  | cons a t ih =>
    cases st with
    | nil =>
      rw [pushLet, ih [a], toWord2_cons]
      simp [toWord2_nil, toWord2_singleton]
    | cons h st' =>
      by_cases hbeq : (a == invLet h) = true
      · have ha : a = invLet h := beq_iff_eq.mp hbeq
        subst ha
        simp only [pushLet, hbeq, ↓reduceIte]
        rw [ih st', List.reverse_cons, toWord2_append, toWord2_singleton,
          toWord2_cons (invLet h) t, mul_assoc, ← mul_assoc (toWord2Let h),
          toWord2Let_invLet_mul h, one_mul]
      · have hne : (a == invLet h) = false := Bool.eq_false_iff.mpr hbeq
        simp only [pushLet, hne, Bool.false_eq_true, ↓reduceIte]
        rw [ih (a :: h :: st'), List.reverse_cons, toWord2_append, toWord2_singleton,
          toWord2_cons a t, mul_assoc]

theorem toWord2_reduceL (w : List Let2) : toWord2 (reduceL w) = toWord2 w := by
  simpa [reduceL, toWord2_nil] using toWord2_pushLet_rev [] w

theorem toWord2_mulL (a b : List Let2) : toWord2 (mulL a b) = toWord2 a * toWord2 b := by
  simpa [mulL] using toWord2_pushLet_rev a.reverse b

theorem toWord2_invL (a : List Let2) : toWord2 (invL a) = (toWord2 a)⁻¹ := by
  induction a with
  | nil => simp [invL, toWord2_nil]
  | cons h t ih =>
    rw [invL, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      toWord2_append, show toWord2 (t.reverse.map invLet) = toWord2 (invL t) from rfl,
      ih, toWord2_singleton, toWord2_cons, mul_inv_rev, toWord2Let_invLet]

theorem toWord2_substL (gx gy w : List Let2) :
    toWord2 (substL gx gy w) =
      FreeGroup.lift ![toWord2 gx, toWord2 gy] (toWord2 w) := by
  have hfold : ∀ (u st : List Let2),
      toWord2 (u.foldl (fun st a =>
        match a with
        | .x => pushLet st gx
        | .X => pushLet st (invL gx)
        | .y => pushLet st gy
        | .Y => pushLet st (invL gy)) st).reverse =
      toWord2 st.reverse * FreeGroup.lift ![toWord2 gx, toWord2 gy] (toWord2 u) := by
    intro u
    induction u with
    | nil =>
      intro st
      simp [toWord2_nil]
    | cons a t ih =>
      intro st
      cases a
      · simp only [List.foldl_cons]
        rw [ih, toWord2_pushLet_rev, toWord2_cons, toWord2Let, map_mul,
          FreeGroup.lift_apply_of, Matrix.cons_val_zero, mul_assoc]
      · simp only [List.foldl_cons]
        rw [ih, toWord2_pushLet_rev, toWord2_invL, toWord2_cons, toWord2Let, map_mul, map_inv,
          FreeGroup.lift_apply_of, Matrix.cons_val_zero, mul_assoc]
      · simp only [List.foldl_cons]
        rw [ih, toWord2_pushLet_rev, toWord2_cons, toWord2Let, map_mul,
          FreeGroup.lift_apply_of, Matrix.cons_val_one, Matrix.cons_val_zero, mul_assoc]
      · simp only [List.foldl_cons]
        rw [ih, toWord2_pushLet_rev, toWord2_invL, toWord2_cons, toWord2Let, map_mul, map_inv,
          FreeGroup.lift_apply_of, Matrix.cons_val_one, Matrix.cons_val_zero, mul_assoc]
  simpa [substL, toWord2_nil] using hfold w []

theorem toWord2_cycPeelFuel_conj (k : ℕ) (w : List Let2) :
    ∃ g : Word 2, toWord2 (cycPeelFuel k w) = g * toWord2 w * g⁻¹ := by
  induction k generalizing w with
  | zero => exact ⟨1, by simp [cycPeelFuel]⟩
  | succ k ih =>
    cases w with
    | nil => exact ⟨1, by simp [cycPeelFuel]⟩
    | cons h tl =>
      cases tl with
      | nil => exact ⟨1, by simp [cycPeelFuel]⟩
      | cons a m =>
        by_cases hbeq : (invLet h == (a :: m).getLast (List.cons_ne_nil a m)) = true
        · have hlast : (a :: m).getLast (List.cons_ne_nil a m) = invLet h := (beq_iff_eq.mp hbeq).symm
          have happ := List.dropLast_append_getLast (List.cons_ne_nil a m)
          have hw : toWord2 (h :: a :: m) =
              toWord2Let h * toWord2 ((a :: m).dropLast) * (toWord2Let h)⁻¹ := by
            conv_lhs => rw [show h :: a :: m = [h] ++ (a :: m) from rfl, ← happ, hlast]
            rw [toWord2_append, toWord2_append, toWord2_singleton, toWord2_singleton,
              toWord2Let_invLet, mul_assoc]
          obtain ⟨g, hg⟩ := ih ((a :: m).dropLast)
          refine ⟨g * (toWord2Let h)⁻¹, ?_⟩
          simp only [cycPeelFuel, hbeq, ↓reduceIte]
          rw [hg, hw]; group
        · have hne : (invLet h == (a :: m).getLast (List.cons_ne_nil a m)) = false :=
            Bool.eq_false_iff.mpr hbeq
          refine ⟨1, ?_⟩
          simp [cycPeelFuel, hne]

theorem toWord2_cycReduceL_conj (w : List Let2) :
    ∃ g : Word 2, toWord2 (cycReduceL w) = g * toWord2 w * g⁻¹ := by
  obtain ⟨g, hg⟩ := toWord2_cycPeelFuel_conj (reduceL w).length (reduceL w)
  exact ⟨g, by simpa [cycReduceL, toWord2_reduceL] using hg⟩

def rot1L : List Let2 → List Let2
  | [] => []
  | h :: t => t ++ [h]

def rotNL : ℕ → List Let2 → List Let2
  | 0, w => w
  | k + 1, w => rotNL k (rot1L w)

def rotEq (a b : List Let2) : Bool :=
  (a.length == b.length) && (List.range (a.length + 1)).any (fun k => rotNL k a == b)

def isCycConjOrInvL (a b : List Let2) : Bool :=
  rotEq (cycReduceL a) (cycReduceL b) || rotEq (cycReduceL a) (cycReduceL (invL b))

theorem toWord2_rotNL_conj (k : ℕ) (w : List Let2) :
    ∃ g : Word 2, toWord2 (rotNL k w) = g * toWord2 w * g⁻¹ := by
  induction k generalizing w with
  | zero => exact ⟨1, by simp [rotNL]⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih (rot1L w)
    cases w with
    | nil => exact ⟨g, by simpa [rotNL, rot1L] using hg⟩
    | cons h t =>
      refine ⟨g * (toWord2Let h)⁻¹, ?_⟩
      simp only [rotNL]
      rw [hg, rot1L, toWord2_append, toWord2_singleton, toWord2_cons h t]
      group

theorem rotEq_sound {a b : List Let2} (h : rotEq a b = true) :
    ∃ g : Word 2, toWord2 a = g * toWord2 b * g⁻¹ := by
  simp only [rotEq, Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  rcases h with ⟨_, k, _, hk⟩
  obtain ⟨g, hg⟩ := toWord2_rotNL_conj k a
  rw [hk] at hg
  refine ⟨g⁻¹, ?_⟩
  rw [hg]; group

theorem isCycConjOrInvL_sound {a b : List Let2} (h : isCycConjOrInvL a b = true) :
    ∃ g : Word 2, ∃ δ : Bool,
      toWord2 a = g * (if δ then toWord2 b else (toWord2 b)⁻¹) * g⁻¹ := by
  obtain ⟨ga, hga⟩ := toWord2_cycReduceL_conj a
  simp only [isCycConjOrInvL, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · obtain ⟨gr, hgr⟩ := rotEq_sound h1
    obtain ⟨gb, hgb⟩ := toWord2_cycReduceL_conj b
    refine ⟨ga⁻¹ * gr * gb, true, ?_⟩
    simp only [↓reduceIte]
    have ha : toWord2 a = ga⁻¹ * toWord2 (cycReduceL a) * ga := by rw [hga]; group
    rw [ha, hgr, hgb]; group
  · obtain ⟨gr, hgr⟩ := rotEq_sound h2
    obtain ⟨gb, hgb⟩ := toWord2_cycReduceL_conj (invL b)
    refine ⟨ga⁻¹ * gr * gb, false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ha : toWord2 a = ga⁻¹ * toWord2 (cycReduceL a) * ga := by rw [hga]; group
    rw [ha, hgr, hgb, toWord2_invL]; group

def bsRelL (n : ℕ) : List Let2 :=
  List.replicate (n + 1) .Y ++ [.X] ++ List.replicate n .y ++ [.x]

theorem toWord2_bsRelL (n : ℕ) : toWord2 (bsRelL n) = bsRel n (n + 1) := by
  have hy : ∀ k : ℕ, toWord2 (List.replicate k .y) = (FreeGroup.of 1 : Word 2) ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, toWord2_cons, ih]
      change FreeGroup.of 1 * (FreeGroup.of 1) ^ k = (FreeGroup.of 1) ^ (k + 1)
      rw [pow_succ']
  have hY : ∀ k : ℕ, toWord2 (List.replicate k .Y) = ((FreeGroup.of 1 : Word 2)⁻¹) ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, toWord2_cons, ih]
      change (FreeGroup.of 1)⁻¹ * ((FreeGroup.of 1)⁻¹) ^ k = ((FreeGroup.of 1)⁻¹) ^ (k + 1)
      rw [pow_succ']
  simp only [bsRelL, toWord2_append, toWord2_singleton, hy, hY, bsRel, mul_assoc]
  rfl

def expSumXL (w : List Let2) : ℤ :=
  w.foldl (fun acc l =>
    match l with
    | .x => acc + 1
    | .X => acc - 1
    | _ => acc) 0

theorem expSumXL_eq (w : List Let2) : expSumXL w = Bluepug.expSum 0 (toWord2 w) := by
  have hfold : ∀ (u : List Let2) (acc : ℤ),
      u.foldl (fun a l => match l with | .x => a + 1 | .X => a - 1 | _ => a) acc =
        acc + Bluepug.expSum 0 (toWord2 u) := by
    intro u
    induction u with
    | nil => intro acc; simp [toWord2_nil]
    | cons h t ih =>
      intro acc
      cases h
      · simp only [List.foldl_cons]; rw [ih, toWord2_cons, toWord2Let, Bluepug.expSum_mul, Bluepug.expSum_of]; simp; omega
      · simp only [List.foldl_cons]; rw [ih, toWord2_cons, toWord2Let, Bluepug.expSum_mul, Bluepug.expSum_inv, Bluepug.expSum_of]; simp; omega
      · simp only [List.foldl_cons]; rw [ih, toWord2_cons, toWord2Let, Bluepug.expSum_mul, Bluepug.expSum_of]; simp
      · simp only [List.foldl_cons]; rw [ih, toWord2_cons, toWord2Let, Bluepug.expSum_mul, Bluepug.expSum_inv, Bluepug.expSum_of]; simp
  simpa [expSumXL] using hfold w 0

def toCycPair (w : List Let2) : ℤ × CycWord :=
  w.foldr (fun l acc =>
    match l with
    | .x => (0, (true, acc.1) :: acc.2)
    | .X => (0, (false, acc.1) :: acc.2)
    | .y => (acc.1 + 1, acc.2)
    | .Y => (acc.1 - 1, acc.2)) (0, [])

def addLast : CycWord → ℤ → CycWord
  | [], _ => []
  | [(s, k)], d => [(s, k + d)]
  | h :: tl, d => h :: addLast tl d

def toCycWordL (w : List Let2) : CycWord :=
  let p := toCycPair w
  addLast p.2 p.1

theorem addLast_length (c : CycWord) (d : ℤ) : (addLast c d).length = c.length := by
  induction c with
  | nil => rfl
  | cons h tl ih =>
    cases tl with
    | nil => rfl
    | cons _ _ => simp [addLast, ih]

theorem wordOfCyc_addLast (c : CycWord) (hne : c ≠ []) (d : ℤ) :
    wordOfCyc (addLast c d) = wordOfCyc c * FreeGroup.of 1 ^ d := by
  induction c with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    rcases hd with ⟨s, k⟩
    cases tl with
    | nil =>
      simp only [addLast, wordOfCyc, mul_one, mul_assoc, zpow_add]
    | cons h2 tl2 =>
      change (if s then FreeGroup.of 0 else (FreeGroup.of 0)⁻¹) * FreeGroup.of 1 ^ k *
          wordOfCyc (addLast (h2 :: tl2) d) =
        (if s then FreeGroup.of 0 else (FreeGroup.of 0)⁻¹) * FreeGroup.of 1 ^ k *
          wordOfCyc (h2 :: tl2) * FreeGroup.of 1 ^ d
      rw [ih (List.cons_ne_nil _ _)]; group

theorem toWord2_toCycPair (w : List Let2) :
    toWord2 w = FreeGroup.of 1 ^ (toCycPair w).1 * wordOfCyc (toCycPair w).2 := by
  induction w with
  | nil => simp [toCycPair, toWord2_nil, wordOfCyc]
  | cons h t ih =>
    rw [toWord2_cons, ih]
    cases h
    · change FreeGroup.of 0 * (FreeGroup.of 1 ^ (toCycPair t).1 * wordOfCyc (toCycPair t).2) = _
      simp only [toCycPair, List.foldr_cons, wordOfCyc, ↓reduceIte, zpow_zero, one_mul, mul_assoc]
    · change (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1 ^ (toCycPair t).1 * wordOfCyc (toCycPair t).2) = _
      simp only [toCycPair, List.foldr_cons, wordOfCyc, Bool.false_eq_true, ↓reduceIte, zpow_zero, one_mul, mul_assoc]
    · change FreeGroup.of 1 * (FreeGroup.of 1 ^ (toCycPair t).1 * wordOfCyc (toCycPair t).2) = _
      simp only [toCycPair, List.foldr_cons, ← mul_assoc]
      congr 1
      rw [add_comm _ 1]
      exact (zpow_one_add (FreeGroup.of 1 : Word 2) _).symm
    · change (FreeGroup.of 1)⁻¹ * (FreeGroup.of 1 ^ (toCycPair t).1 * wordOfCyc (toCycPair t).2) = _
      simp only [toCycPair, List.foldr_cons, ← mul_assoc]
      congr 1
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]

theorem toWord2_toCycWordL_conj (w : List Let2) (hne : toCycWordL w ≠ []) :
    ∃ g : Word 2, toWord2 w = g * wordOfCyc (toCycWordL w) * g⁻¹ := by
  have hpne : (toCycPair w).2 ≠ [] := by
    intro h0
    apply hne
    simp [toCycWordL, h0, addLast]
  refine ⟨FreeGroup.of 1 ^ (toCycPair w).1, ?_⟩
  simp only [toCycWordL]
  rw [wordOfCyc_addLast _ hpne, toWord2_toCycPair]
  group

def rot1C : CycWord → CycWord
  | [] => []
  | h :: t => t ++ [h]

theorem wordOfCyc_append (a b : CycWord) :
    wordOfCyc (a ++ b) = wordOfCyc a * wordOfCyc b := by
  induction a with
  | nil => simp [wordOfCyc]
  | cons hd tl ih =>
    rcases hd with ⟨s, k⟩
    simp only [List.cons_append, wordOfCyc, ih, mul_assoc]

theorem wordOfCyc_rot1C_conj (c : CycWord) :
    ∃ g : Word 2, wordOfCyc (rot1C c) = g * wordOfCyc c * g⁻¹ := by
  cases c with
  | nil => exact ⟨1, by simp [rot1C]⟩
  | cons hd tl =>
    refine ⟨(wordOfCyc [hd])⁻¹, ?_⟩
    simp only [rot1C, wordOfCyc_append]
    have hcons : wordOfCyc (hd :: tl) = wordOfCyc [hd] * wordOfCyc tl := by
      rcases hd with ⟨s, k⟩; simp [wordOfCyc, mul_assoc]
    rw [hcons]; group

def reduceFront (p q : ℕ) : CycWord → CycWord
  | (false, a1) :: (true, a2) :: r :: rs =>
    if a1 % (p : ℤ) == 0 then
      addLast (r :: rs) ((a1 / (p : ℤ)) * (q : ℤ) + a2)
    else (false, a1) :: (true, a2) :: r :: rs
  | (true, a1) :: (false, a2) :: r :: rs =>
    if a1 % (q : ℤ) == 0 then
      addLast (r :: rs) ((a1 / (q : ℤ)) * (p : ℤ) + a2)
    else (true, a1) :: (false, a2) :: r :: rs
  | c => c

theorem reduceFront_ne_nil {p q : ℕ} {c : CycWord} (hc : c ≠ []) :
    reduceFront p q c ≠ [] := by
  rcases c with _ | ⟨⟨s1, a1⟩, t1⟩
  · exact absurd rfl hc
  · cases t1 with
    | nil => simp [reduceFront]
    | cons hd2 t2 =>
      rcases hd2 with ⟨s2, a2⟩
      cases t2 with
      | nil => simp [reduceFront]
      | cons r rs =>
        cases s1 <;> cases s2 <;> simp [reduceFront] <;> split_ifs <;>
          simp [← List.length_pos_iff_ne_nil, addLast_length]

theorem reduceFront_sound {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (c : CycWord) :
    ∃ g : Word 2,
      bsMk p q (wordOfCyc (reduceFront p q c)) = bsMk p q (g * wordOfCyc c * g⁻¹) := by
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have hq0 : (q : ℤ) ≠ 0 := by omega
  rcases c with _ | ⟨⟨s1, a1⟩, t1⟩
  · exact ⟨1, by simp [reduceFront]⟩
  · cases t1 with
    | nil => exact ⟨1, by simp [reduceFront]⟩
    | cons hd2 t2 =>
      rcases hd2 with ⟨s2, a2⟩
      cases t2 with
      | nil => exact ⟨1, by simp [reduceFront]⟩
      | cons r rs =>
        cases s1 <;> cases s2
        · exact ⟨1, by simp [reduceFront]⟩
        · by_cases hmod : (a1 % (p : ℤ) == 0) = true
          · have hm0 : a1 % (p : ℤ) = 0 := beq_iff_eq.mp hmod
            have ha1 : a1 = (a1 / (p : ℤ)) * (p : ℤ) := by
              have hdiv := Int.mul_ediv_add_emod a1 (p : ℤ)
              rw [hm0, add_zero, Int.mul_comm] at hdiv
              exact hdiv.symm
            let d := a1 / (p : ℤ)
            have hconj := bsMk_BS_conj_x (p := p) (q := q) d
            have hbs_step : bsMk p q ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1 ^ a1 * FreeGroup.of 0) =
                bsMk p q (FreeGroup.of 1 ^ (d * (q : ℤ))) := by
              have hc' : bsMk p q (FreeGroup.of 1 ^ (d * (p : ℤ)) * FreeGroup.of 0) =
                  bsMk p q (FreeGroup.of 0 * FreeGroup.of 1 ^ (d * (q : ℤ))) := hconj
              have hl : bsMk p q ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1 ^ (d * (p : ℤ)) * FreeGroup.of 0)) =
                  bsMk p q (FreeGroup.of 1 ^ (d * (q : ℤ))) := by
                rw [map_mul, hc', ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
              simpa [d, ← ha1, mul_assoc] using hl
            refine ⟨(FreeGroup.of 1 ^ (d * (q : ℤ) + a2))⁻¹, ?_⟩
            simp only [reduceFront, hmod, ↓reduceIte]
            rw [wordOfCyc_addLast _ (List.cons_ne_nil _ _)]
            conv_rhs => rw [wordOfCyc, wordOfCyc]
            simp only [Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, map_zpow]
            have hrw : bsMk p q ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1 ^ a1 * FreeGroup.of 0) =
                bsMk p q (FreeGroup.of 1 ^ (d * (q : ℤ))) := hbs_step
            simp only [map_mul, map_inv, map_zpow] at hrw
            calc bsMk p q (wordOfCyc (r :: rs)) * (bsMk p q (FreeGroup.of 1)) ^ (d * (q : ℤ) + a2)
                = (bsMk p q (FreeGroup.of 1)) ^ (-(d * (q : ℤ) + a2)) *
                    (((bsMk p q (FreeGroup.of 1)) ^ (d * (q : ℤ)) * (bsMk p q (FreeGroup.of 1)) ^ a2) *
                    bsMk p q (wordOfCyc (r :: rs))) *
                    ((bsMk p q (FreeGroup.of 1)) ^ (-(d * (q : ℤ) + a2)))⁻¹ := by
                  rw [← zpow_add, zpow_neg]; group
              _ = _ := by
                  rw [← hrw]
                  simp only [zpow_neg, inv_inv]; group
          · have hmf : (a1 % (p : ℤ) == 0) = false := Bool.eq_false_iff.mpr hmod
            exact ⟨1, by simp [reduceFront, hmf]⟩
        · by_cases hmod : (a1 % (q : ℤ) == 0) = true
          · have hm0 : a1 % (q : ℤ) = 0 := beq_iff_eq.mp hmod
            have ha1 : a1 = (a1 / (q : ℤ)) * (q : ℤ) := by
              have hdiv := Int.mul_ediv_add_emod a1 (q : ℤ)
              rw [hm0, add_zero, Int.mul_comm] at hdiv
              exact hdiv.symm
            let d := a1 / (q : ℤ)
            have hconj := bsMk_BS_conj_X (p := p) (q := q) d
            have hbs_step : bsMk p q (FreeGroup.of 0 * FreeGroup.of 1 ^ a1 * (FreeGroup.of 0)⁻¹) =
                bsMk p q (FreeGroup.of 1 ^ (d * (p : ℤ))) := by
              have hl : bsMk p q (FreeGroup.of 0 * (FreeGroup.of 1 ^ (d * (q : ℤ)) * (FreeGroup.of 0)⁻¹)) =
                  bsMk p q (FreeGroup.of 1 ^ (d * (p : ℤ))) := by
                rw [map_mul, hconj, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
              simpa [d, ← ha1, mul_assoc] using hl
            refine ⟨(FreeGroup.of 1 ^ (d * (p : ℤ) + a2))⁻¹, ?_⟩
            simp only [reduceFront, hmod, ↓reduceIte]
            rw [wordOfCyc_addLast _ (List.cons_ne_nil _ _)]
            conv_rhs => rw [wordOfCyc, wordOfCyc]
            simp only [Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, map_zpow]
            have hrw : bsMk p q (FreeGroup.of 0 * FreeGroup.of 1 ^ a1 * (FreeGroup.of 0)⁻¹) =
                bsMk p q (FreeGroup.of 1 ^ (d * (p : ℤ))) := hbs_step
            simp only [map_mul, map_inv, map_zpow] at hrw
            calc bsMk p q (wordOfCyc (r :: rs)) * (bsMk p q (FreeGroup.of 1)) ^ (d * (p : ℤ) + a2)
                = (bsMk p q (FreeGroup.of 1)) ^ (-(d * (p : ℤ) + a2)) *
                    (((bsMk p q (FreeGroup.of 1)) ^ (d * (p : ℤ)) * (bsMk p q (FreeGroup.of 1)) ^ a2) *
                    bsMk p q (wordOfCyc (r :: rs))) *
                    ((bsMk p q (FreeGroup.of 1)) ^ (-(d * (p : ℤ) + a2)))⁻¹ := by
                  rw [← zpow_add, zpow_neg]; group
              _ = _ := by
                  rw [← hrw]
                  simp only [zpow_neg, inv_inv]; group
          · have hmf : (a1 % (q : ℤ) == 0) = false := Bool.eq_false_iff.mpr hmod
            exact ⟨1, by simp [reduceFront, hmf]⟩
        · exact ⟨1, by simp [reduceFront]⟩

def brittonLoop (p q : ℕ) : ℕ → ℕ → CycWord → CycWord
  | 0, _, c => c
  | fuel + 1, unchanged, c =>
    if c.length ≤ unchanged then c
    else
      let c' := reduceFront p q c
      if c'.length < c.length then brittonLoop p q fuel 0 c'
      else brittonLoop p q fuel (unchanged + 1) (rot1C c)

def brittonReduceCyc (p q : ℕ) (c : CycWord) : CycWord :=
  brittonLoop p q (c.length * (c.length + 2) + 4) 0 c

theorem brittonLoop_sound {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∀ fuel unchanged (c : CycWord), c ≠ [] →
      brittonLoop p q fuel unchanged c ≠ [] ∧
      ∃ g : Word 2,
        bsMk p q (wordOfCyc (brittonLoop p q fuel unchanged c)) =
          bsMk p q (g * wordOfCyc c * g⁻¹) := by
  intro fuel
  induction fuel with
  | zero =>
    intro unchanged c hne
    exact ⟨hne, 1, by simp [brittonLoop]⟩
  | succ fuel ih =>
    intro unchanged c hne
    simp only [brittonLoop]
    split_ifs with hstop hshrink
    · exact ⟨hne, 1, by simp⟩
    · obtain ⟨hne', g2, hg2⟩ := ih 0 (reduceFront p q c) (reduceFront_ne_nil hne)
      obtain ⟨g1, hg1⟩ := reduceFront_sound hp hq c
      refine ⟨hne', g2 * g1, ?_⟩
      rw [hg2, map_mul, map_mul, map_inv, hg1]
      simp only [map_mul, map_inv]; group
    · have hrot_ne : rot1C c ≠ [] := by
        cases c with
        | nil => exact absurd rfl hne
        | cons hd tl => simp [rot1C]
      obtain ⟨hne', g2, hg2⟩ := ih (unchanged + 1) (rot1C c) hrot_ne
      obtain ⟨g1, hg1⟩ := wordOfCyc_rot1C_conj c
      refine ⟨hne', g2 * g1, ?_⟩
      rw [hg2, hg1]
      simp only [map_mul, map_inv]; group

theorem brittonReduceCyc_sound {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (c : CycWord) (hne : c ≠ []) :
    brittonReduceCyc p q c ≠ [] ∧
    ∃ g : Word 2,
      bsMk p q (wordOfCyc (brittonReduceCyc p q c)) = bsMk p q (g * wordOfCyc c * g⁻¹) :=
  brittonLoop_sound hp hq _ 0 c hne

structure FL17Item where
  n : ℕ
  bsSlot : Bool
  r0 : List Let2
  r1 : List Let2
  gx : List Let2
  gy : List Let2
  tx : List Let2
  ty : List Let2
  deriving DecidableEq, Repr

def itemRelators (it : FL17Item) : Relators 2 :=
  fun i => if i = 0 then toWord2 it.r0 else toWord2 it.r1

def checkFL17Item (it : FL17Item) : Bool :=
  (1 ≤ it.n) &&
  (reduceL (substL it.tx it.ty it.gx) == [.x]) &&
  (reduceL (substL it.tx it.ty it.gy) == [.y]) &&
  (reduceL (substL it.gx it.gy it.tx) == [.x]) &&
  (reduceL (substL it.gx it.gy it.ty) == [.y]) &&
  (let rbs := if it.bsSlot then it.r1 else it.r0
   let roth := if it.bsSlot then it.r0 else it.r1
   let wbs := substL it.tx it.ty rbs
   let woth := substL it.tx it.ty roth
   let cyc0 := toCycWordL woth
   let cyc := brittonReduceCyc it.n (it.n + 1) cyc0
   isCycConjOrInvL wbs (bsRelL it.n) &&
   ((expSumXL woth).natAbs == 1) &&
   (1 < cyc.length) &&
   cycPinchFree it.n (it.n + 1) cyc)

def FL17Obstructed (it : FL17Item) : Prop :=
  1 ≤ it.n ∧
  ∃ γ : Word 2 ≃* Word 2,
    let b : Fin 2 := if it.bsSlot then 1 else 0
    let other : Fin 2 := Fin.mk (1 - b.val) (by omega)
    (γ (FreeGroup.of 0) = toWord2 it.gx ∧ γ (FreeGroup.of 1) = toWord2 it.gy) ∧
    (∀ ms : List ℕ,
      (∀ m ∈ ms, (b = 0 → m ≠ 2 ∧ m ≠ 3) ∧ (b = 1 → m ≠ 4 ∧ m ≠ 5)) →
      ¬ IsPrimitive (γ.symm (applyRoute (itemRelators it) ms other)) ∧
      applyRoute (itemRelators it) ms ≠ AC.standard 2)

theorem FL17_obstructed_of_check {it : FL17Item} (hchk : checkFL17Item it = true) :
    FL17Obstructed it := by
  simp only [checkFL17Item, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hn, h1⟩, h2⟩, h3⟩, h4⟩, ⟨⟨⟨hcbs, hex⟩, hlen⟩, hpf⟩⟩ := hchk
  have h1w : FreeGroup.lift ![toWord2 it.tx, toWord2 it.ty] (toWord2 it.gx) = gx := by
    rw [← toWord2_substL, ← toWord2_reduceL, h1]; rfl
  have h2w : FreeGroup.lift ![toWord2 it.tx, toWord2 it.ty] (toWord2 it.gy) = gy := by
    rw [← toWord2_substL, ← toWord2_reduceL, h2]; rfl
  have h3w : FreeGroup.lift ![toWord2 it.gx, toWord2 it.gy] (toWord2 it.tx) = gx := by
    rw [← toWord2_substL, ← toWord2_reduceL, h3]; rfl
  have h4w : FreeGroup.lift ![toWord2 it.gx, toWord2 it.gy] (toWord2 it.ty) = gy := by
    rw [← toWord2_substL, ← toWord2_reduceL, h4]; rfl
  let γ : Word 2 ≃* Word 2 := autOf (toWord2 it.gx) (toWord2 it.gy) (toWord2 it.tx) (toWord2 it.ty)
    h1w h2w h3w h4w
  have hgx : γ (FreeGroup.of 0) = toWord2 it.gx := autOf_gx _ _ _ _ _ _ _ _
  have hgy : γ (FreeGroup.of 1) = toWord2 it.gy := autOf_gy _ _ _ _ _ _ _ _
  let b : Fin 2 := if it.bsSlot then 1 else 0
  let other : Fin 2 := Fin.mk (1 - b.val) (by omega)
  let rbs := if it.bsSlot then it.r1 else it.r0
  let roth := if it.bsSlot then it.r0 else it.r1
  have hrbs : itemRelators it b = toWord2 rbs := by
    rcases Bool.eq_false_or_eq_true it.bsSlot with hslot | hslot <;>
      simp [b, rbs, itemRelators, hslot]
  have hroth : itemRelators it other = toWord2 roth := by
    rcases Bool.eq_false_or_eq_true it.bsSlot with hslot | hslot <;>
      simp [b, other, roth, itemRelators, hslot]
  have hgsymm : ∀ w : List Let2, γ.symm (toWord2 w) = toWord2 (substL it.tx it.ty w) := by
    intro w
    change FreeGroup.lift ![toWord2 it.tx, toWord2 it.ty] (toWord2 w) = toWord2 (substL it.tx it.ty w)
    exact (toWord2_substL it.tx it.ty w).symm
  obtain ⟨g0, δ, hg0⟩ := isCycConjOrInvL_sound hcbs
  rw [toWord2_bsRelL] at hg0
  have hbs : ∃ g : Word 2, ∃ δ' : Bool,
      itemRelators it b = g * γ (if δ' then bsRel it.n (it.n + 1) else (bsRel it.n (it.n + 1))⁻¹) * g⁻¹ := by
    refine ⟨γ g0, δ, ?_⟩
    rw [hrbs, ← γ.apply_symm_apply (toWord2 rbs), hgsymm, hg0]
    cases δ <;> simp [map_mul, map_inv]
  have hw_ex : Int.natAbs (Bluepug.expSum 0 (γ.symm (itemRelators it other))) = 1 := by
    rw [hroth, hgsymm, ← expSumXL_eq]; exact hex
  let cyc0 := toCycWordL (substL it.tx it.ty roth)
  let c := brittonReduceCyc it.n (it.n + 1) cyc0
  change 1 < c.length at hlen
  change cycPinchFree it.n (it.n + 1) c = true at hpf
  have hcyc0_ne : cyc0 ≠ [] := by
    intro hnil
    have hcl0 : c = [] := by simp [c, brittonReduceCyc, brittonLoop, hnil]
    rw [hcl0] at hlen; contradiction
  obtain ⟨hc_ne, gb, hgb⟩ := brittonReduceCyc_sound hn (by omega : 1 ≤ it.n + 1) cyc0 hcyc0_ne
  obtain ⟨gc, hgc⟩ := toWord2_toCycWordL_conj (substL it.tx it.ty roth) hcyc0_ne
  have hcw : ∃ g : Word 2,
      bsMk it.n (it.n + 1) (γ.symm (itemRelators it other)) =
        bsMk it.n (it.n + 1) (g * wordOfCyc c * g⁻¹) := by
    refine ⟨gc * gb⁻¹, ?_⟩
    rw [hroth, hgsymm, hgc]
    have hinv : bsMk it.n (it.n + 1) (wordOfCyc cyc0) =
        bsMk it.n (it.n + 1) (gb⁻¹ * wordOfCyc c * gb) := by
      rw [map_mul, map_mul, map_inv, hgb]
      simp only [map_mul, map_inv]; group
    simp only [map_mul, map_inv] at hinv ⊢
    rw [hinv]; group
  refine ⟨hn, γ, ⟨hgx, hgy⟩, fun ms hfr => ?_⟩
  exact FL17_frozen_slot_plain_obstruction hn γ b (itemRelators it) hbs hw_ex
    c hc_ne hpf (by omega) hcw hfr

def checkFL17Batch (items : List FL17Item) : Bool :=
  items.all checkFL17Item

theorem FL17_batch_obstructed {items : List FL17Item} (h : checkFL17Batch items = true) :
    ∀ it ∈ items, FL17Obstructed it := by
  intro it hit
  exact FL17_obstructed_of_check ((List.all_eq_true.mp h) it hit)

end Ext.BSCollinsFL17
