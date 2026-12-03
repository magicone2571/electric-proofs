import MillerSchupp

/-! A finite quotient and checked potential force three conjugations from MS(5) to the ordered basis. -/
namespace MS5Conjugations

open AC Bluepug Function Matrix

open MillerSchupp (MS)

private theorem move_0_p (a b : Word 2) : Bluepug.move 0 ![a, b] = ![a⁻¹, b] := by
  funext i; fin_cases i <;> rfl
private theorem move_1_p (a b : Word 2) : Bluepug.move 1 ![a, b] = ![a, b⁻¹] := by
  funext i; fin_cases i <;> rfl
private theorem move_2_p (a b : Word 2) : Bluepug.move 2 ![a, b] = ![a * b, b] := by
  funext i; fin_cases i <;> rfl
private theorem move_3_p (a b : Word 2) : Bluepug.move 3 ![a, b] = ![a * b⁻¹, b] := by
  funext i; fin_cases i <;> rfl
private theorem move_4_p (a b : Word 2) : Bluepug.move 4 ![a, b] = ![a, b * a] := by
  funext i; fin_cases i <;> rfl
private theorem move_5_p (a b : Word 2) : Bluepug.move 5 ![a, b] = ![a, b * a⁻¹] := by
  funext i; fin_cases i <;> rfl
private theorem move_6_p (a b : Word 2) : Bluepug.move 6 ![a, b] = ![gx * a * gx⁻¹, b] := by
  funext i; fin_cases i <;> rfl
private theorem move_7_p (a b : Word 2) : Bluepug.move 7 ![a, b] = ![gx⁻¹ * a * (gx⁻¹)⁻¹, b] := by
  funext i; fin_cases i <;> rfl
private theorem move_8_p (a b : Word 2) : Bluepug.move 8 ![a, b] = ![gy * a * gy⁻¹, b] := by
  funext i; fin_cases i <;> rfl
private theorem move_9_p (a b : Word 2) : Bluepug.move 9 ![a, b] = ![gy⁻¹ * a * (gy⁻¹)⁻¹, b] := by
  funext i; fin_cases i <;> rfl
private theorem move_10_p (a b : Word 2) : Bluepug.move 10 ![a, b] = ![a, gx * b * gx⁻¹] := by
  funext i; fin_cases i <;> rfl
private theorem move_11_p (a b : Word 2) : Bluepug.move 11 ![a, b] = ![a, gx⁻¹ * b * (gx⁻¹)⁻¹] := by
  funext i; fin_cases i <;> rfl
private theorem move_12_p (a b : Word 2) : Bluepug.move 12 ![a, b] = ![a, gy * b * gy⁻¹] := by
  funext i; fin_cases i <;> rfl
private theorem move_13_p (a b : Word 2) : Bluepug.move 13 ![a, b] = ![a, gy⁻¹ * b * (gy⁻¹)⁻¹] := by
  funext i; fin_cases i <;> rfl

private theorem ble_false_of_lt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hle : Nat.ble a b
  · rfl
  · exfalso; have := Nat.le_of_ble_eq_true hle; omega

def isConjMove (m : ℕ) : ℕ :=
  if 6 ≤ m ∧ m ≤ 13 then 1 else 0

def conjCount : List ℕ → ℕ
  | [] => 0
  | m :: ms => isConjMove m + conjCount ms

@[simp] theorem conjCount_nil : conjCount [] = 0 := rfl
@[simp] theorem conjCount_cons (m : ℕ) (ms : List ℕ) :
    conjCount (m :: ms) = isConjMove m + conjCount ms := rfl

theorem conjCount_append (xs ys : List ℕ) :
    conjCount (xs ++ ys) = conjCount xs + conjCount ys := by
  induction xs with
  | nil => simp
  | cons m xs ih => simp [ih, Nat.add_assoc]

inductive S3Grp where
  | e0 | e1 | e2 | e3 | e4 | e5
  deriving DecidableEq

def s3Mul : S3Grp → S3Grp → S3Grp
  | .e0, .e0 => .e0
  | .e0, .e1 => .e1
  | .e0, .e2 => .e2
  | .e0, .e3 => .e3
  | .e0, .e4 => .e4
  | .e0, .e5 => .e5
  | .e1, .e0 => .e1
  | .e1, .e1 => .e0
  | .e1, .e2 => .e4
  | .e1, .e3 => .e5
  | .e1, .e4 => .e2
  | .e1, .e5 => .e3
  | .e2, .e0 => .e2
  | .e2, .e1 => .e3
  | .e2, .e2 => .e0
  | .e2, .e3 => .e1
  | .e2, .e4 => .e5
  | .e2, .e5 => .e4
  | .e3, .e0 => .e3
  | .e3, .e1 => .e2
  | .e3, .e2 => .e5
  | .e3, .e3 => .e4
  | .e3, .e4 => .e0
  | .e3, .e5 => .e1
  | .e4, .e0 => .e4
  | .e4, .e1 => .e5
  | .e4, .e2 => .e1
  | .e4, .e3 => .e0
  | .e4, .e4 => .e3
  | .e4, .e5 => .e2
  | .e5, .e0 => .e5
  | .e5, .e1 => .e4
  | .e5, .e2 => .e3
  | .e5, .e3 => .e2
  | .e5, .e4 => .e1
  | .e5, .e5 => .e0

def s3Inv : S3Grp → S3Grp
  | .e0 => .e0
  | .e1 => .e1
  | .e2 => .e2
  | .e3 => .e4
  | .e4 => .e3
  | .e5 => .e5

instance : Group S3Grp where
  one := .e0
  mul := s3Mul
  inv := s3Inv
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

@[ext]
structure D22 where
  refl : Bool
  rot  : Nat
  hrot : rot < 11
  deriving DecidableEq

instance : One D22 := ⟨⟨false, 0, by omega⟩⟩

instance : Mul D22 :=
  ⟨fun a b =>
    match a.refl with
    | false => ⟨b.refl, (a.rot + b.rot) % 11, by omega⟩
    | true  => ⟨!b.refl, (a.rot + 11 - b.rot) % 11, by omega⟩⟩

instance : Inv D22 :=
  ⟨fun a =>
    match a.refl with
    | false => ⟨false, (11 - a.rot) % 11, by omega⟩
    | true  => ⟨true, a.rot, a.hrot⟩⟩

instance : Group D22 where
  mul_assoc a b c := by
    rcases a with ⟨ra, xa, ha⟩; rcases b with ⟨rb, xb, hb⟩; rcases c with ⟨rc, xc, hc⟩
    cases ra <;> cases rb <;> cases rc <;> ext <;> simp [HMul.hMul, Mul.mul] <;> omega
  one_mul a := by
    rcases a with ⟨ra, xa, ha⟩
    cases ra <;> ext <;> simp [HMul.hMul, Mul.mul, OfNat.ofNat, One.one] <;> omega
  mul_one a := by
    rcases a with ⟨ra, xa, ha⟩
    cases ra <;> ext <;> simp [HMul.hMul, Mul.mul, OfNat.ofNat, One.one] <;> omega
  inv_mul_cancel a := by
    rcases a with ⟨ra, xa, ha⟩
    cases ra
    · have hmod : ((11 - xa) % 11 + xa) % 11 = 0 := by
        rcases xa with _ | xa'
        · rfl
        · have h1 : (11 - (xa' + 1)) % 11 = 10 - xa' := by omega
          have h2 : 10 - xa' + (xa' + 1) = 11 := by omega
          rw [h1, h2]
      ext
      · rfl
      · exact hmod
    · ext <;> simp [HMul.hMul, Mul.mul, Inv.inv, OfNat.ofNat, One.one]

abbrev G132 := S3Grp × D22

def idxS3 : S3Grp → Nat
  | .e0 => 0 | .e1 => 1 | .e2 => 2 | .e3 => 3 | .e4 => 4 | .e5 => 5

def idxD22 (d : D22) : Nat :=
  (if d.refl then 11 else 0) + d.rot

def idxG132 (g : G132) : Nat :=
  idxS3 g.1 * 22 + idxD22 g.2

private def s3MulNat (a b : Nat) : Nat :=
  cond (Nat.ble a 2)
    (cond (Nat.beq a 0) (cond (Nat.ble b 2) (cond (Nat.beq b 0) 0 (cond (Nat.beq b 1) 1 2)) (cond (Nat.beq b 3) 3 (cond (Nat.beq b 4) 4 5))) (cond (Nat.beq a 1) (cond (Nat.ble b 2) (cond (Nat.beq b 0) 1 (cond (Nat.beq b 1) 0 4)) (cond (Nat.beq b 3) 5 (cond (Nat.beq b 4) 2 3))) (cond (Nat.ble b 2) (cond (Nat.beq b 0) 2 (cond (Nat.beq b 1) 3 0)) (cond (Nat.beq b 3) 1 (cond (Nat.beq b 4) 5 4)))))
    (cond (Nat.beq a 3) (cond (Nat.ble b 2) (cond (Nat.beq b 0) 3 (cond (Nat.beq b 1) 2 5)) (cond (Nat.beq b 3) 4 (cond (Nat.beq b 4) 0 1))) (cond (Nat.beq a 4) (cond (Nat.ble b 2) (cond (Nat.beq b 0) 4 (cond (Nat.beq b 1) 5 1)) (cond (Nat.beq b 3) 0 (cond (Nat.beq b 4) 3 2))) (cond (Nat.ble b 2) (cond (Nat.beq b 0) 5 (cond (Nat.beq b 1) 4 3)) (cond (Nat.beq b 3) 2 (cond (Nat.beq b 4) 1 0)))))

private def s3InvNat (a : Nat) : Nat :=
  cond (Nat.ble a 2) a (cond (Nat.beq a 3) 4 (cond (Nat.beq a 4) 3 5))

private def d22MulNat (a b : Nat) : Nat :=
  let ra := a / 11
  let xa := a % 11
  let rb := b / 11
  let xb := b % 11
  cond (Nat.beq ra 0) (rb * 11 + (xa + xb) % 11) ((1 - rb) * 11 + (xa + 11 - xb) % 11)

private def d22InvNat (a : Nat) : Nat :=
  cond (Nat.beq (a / 11) 0) ((11 - a % 11) % 11) a

def rawMul132 (u v : Nat) : Nat :=
  s3MulNat (u / 22) (v / 22) * 22 + d22MulNat (u % 22) (v % 22)

def rawInv132 (u : Nat) : Nat :=
  s3InvNat (u / 22) * 22 + d22InvNat (u % 22)

theorem idxS3_lt (σ : S3Grp) : idxS3 σ < 6 := by
  cases σ <;> simp [idxS3]

theorem idxS3_mul (σ τ : S3Grp) :
    idxS3 (σ * τ) = s3MulNat (idxS3 σ) (idxS3 τ) := by
  cases σ <;> cases τ <;> rfl

theorem idxS3_inv (σ : S3Grp) :
    idxS3 σ⁻¹ = s3InvNat (idxS3 σ) := by
  cases σ <;> rfl

theorem idxD22_lt (d : D22) : idxD22 d < 22 := by
  have hv : d.rot < 11 := d.hrot
  unfold idxD22
  cases d.refl <;> simp <;> omega

theorem idxD22_mul (a b : D22) :
    idxD22 (a * b) = d22MulNat (idxD22 a) (idxD22 b) := by
  rcases a with ⟨ra, xa, ha⟩; rcases b with ⟨rb, xb, hb⟩
  cases ra <;> cases rb
  · have hda : (0 + xa) / 11 = 0 := by omega
    have hma : (0 + xa) % 11 = xa := by omega
    have hdb : (0 + xb) / 11 = 0 := by omega
    have hmb : (0 + xb) % 11 = xb := by omega
    change (0 + (xa + xb) % 11) = d22MulNat (0 + xa) (0 + xb)
    unfold d22MulNat; rw [hda, hma, hdb, hmb]; rfl
  · have hda : (0 + xa) / 11 = 0 := by omega
    have hma : (0 + xa) % 11 = xa := by omega
    have hdb : (11 + xb) / 11 = 1 := by omega
    have hmb : (11 + xb) % 11 = xb := by omega
    change (11 + (xa + xb) % 11) = d22MulNat (0 + xa) (11 + xb)
    unfold d22MulNat; rw [hda, hma, hdb, hmb]; rfl
  · have hda : (11 + xa) / 11 = 1 := by omega
    have hma : (11 + xa) % 11 = xa := by omega
    have hdb : (0 + xb) / 11 = 0 := by omega
    have hmb : (0 + xb) % 11 = xb := by omega
    change (11 + (xa + 11 - xb) % 11) = d22MulNat (11 + xa) (0 + xb)
    unfold d22MulNat; rw [hda, hma, hdb, hmb]; rfl
  · have hda : (11 + xa) / 11 = 1 := by omega
    have hma : (11 + xa) % 11 = xa := by omega
    have hdb : (11 + xb) / 11 = 1 := by omega
    have hmb : (11 + xb) % 11 = xb := by omega
    change (0 + (xa + 11 - xb) % 11) = d22MulNat (11 + xa) (11 + xb)
    unfold d22MulNat; rw [hda, hma, hdb, hmb]; rfl

theorem idxD22_inv (a : D22) :
    idxD22 a⁻¹ = d22InvNat (idxD22 a) := by
  rcases a with ⟨ra, xa, ha⟩
  cases ra
  · have hda : (0 + xa) / 11 = 0 := by omega
    have hma : (0 + xa) % 11 = xa := by omega
    change (0 + (11 - xa) % 11) = d22InvNat (0 + xa)
    unfold d22InvNat; rw [hda, hma]; dsimp only [cond, Nat.beq]; omega
  · have hda : (11 + xa) / 11 = 1 := by omega
    change (11 + xa) = d22InvNat (11 + xa)
    unfold d22InvNat; rw [hda]; rfl

theorem idxG132_lt (g : G132) : idxG132 g < 132 := by
  have h1 := idxS3_lt g.1
  have h2 := idxD22_lt g.2
  unfold idxG132; omega

theorem idxG132_div (g : G132) : idxG132 g / 22 = idxS3 g.1 := by
  have h2 := idxD22_lt g.2
  unfold idxG132; omega

theorem idxG132_mod (g : G132) : idxG132 g % 22 = idxD22 g.2 := by
  have h2 := idxD22_lt g.2
  unfold idxG132; omega

theorem idxG132_mul (a b : G132) :
    idxG132 (a * b) = rawMul132 (idxG132 a) (idxG132 b) := by
  unfold rawMul132
  rw [idxG132_div, idxG132_div, idxG132_mod, idxG132_mod]
  unfold idxG132
  change idxS3 (a.1 * b.1) * 22 + idxD22 (a.2 * b.2) = _
  rw [idxS3_mul, idxD22_mul]

theorem idxG132_inv (a : G132) :
    idxG132 a⁻¹ = rawInv132 (idxG132 a) := by
  unfold rawInv132
  rw [idxG132_div, idxG132_mod]
  unfold idxG132
  change idxS3 a.1⁻¹ * 22 + idxD22 a.2⁻¹ = _
  rw [idxS3_inv, idxD22_inv]

theorem idxG132_pow (a : G132) : ∀ n : ℕ,
    idxG132 (a ^ n) = Nat.rec 0 (fun _ acc => rawMul132 acc (idxG132 a)) n
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ, idxG132_mul, idxG132_pow a n]

def rawStepPair (gx gy m st : Nat) : Nat :=
  let a := st / 132
  let b := st % 132
  let ixi := rawInv132 gx
  let iyi := rawInv132 gy
  cond (Nat.ble m 5)
    (cond (Nat.ble m 2)
      (cond (Nat.beq m 0) (rawInv132 a * 132 + b)
        (cond (Nat.beq m 1) (a * 132 + rawInv132 b) (rawMul132 a b * 132 + b)))
      (cond (Nat.beq m 3) (rawMul132 a (rawInv132 b) * 132 + b)
        (cond (Nat.beq m 4) (a * 132 + rawMul132 b a) (a * 132 + rawMul132 b (rawInv132 a)))))
    (cond (Nat.ble m 9)
      (cond (Nat.ble m 7)
        (cond (Nat.beq m 6) (rawMul132 (rawMul132 gx a) ixi * 132 + b)
          (rawMul132 (rawMul132 ixi a) gx * 132 + b))
        (cond (Nat.beq m 8) (rawMul132 (rawMul132 gy a) iyi * 132 + b)
          (rawMul132 (rawMul132 iyi a) gy * 132 + b)))
      (cond (Nat.ble m 13)
        (cond (Nat.ble m 11)
          (cond (Nat.beq m 10) (a * 132 + rawMul132 (rawMul132 gx b) ixi)
            (a * 132 + rawMul132 (rawMul132 ixi b) gx))
          (cond (Nat.beq m 12) (a * 132 + rawMul132 (rawMul132 gy b) iyi)
            (a * 132 + rawMul132 (rawMul132 iyi b) gy)))
        st))

def idxRelPair (ρ : Word 2 →* G132) (R : Relators 2) : Nat :=
  idxG132 (ρ (R 0)) * 132 + idxG132 (ρ (R 1))

theorem idxRelPair_move (ρ : Word 2 →* G132) (R : Relators 2) (m : ℕ) :
    idxRelPair ρ (Bluepug.move m R) =
      rawStepPair (idxG132 (ρ gx)) (idxG132 (ρ gy)) m (idxRelPair ρ R) := by
  have ha : idxG132 (ρ (R 0)) < 132 := idxG132_lt _
  have hb : idxG132 (ρ (R 1)) < 132 := idxG132_lt _
  have hdiv : idxRelPair ρ R / 132 = idxG132 (ρ (R 0)) := by unfold idxRelPair; omega
  have hmod : idxRelPair ρ R % 132 = idxG132 (ρ (R 1)) := by unfold idxRelPair; omega
  have h01 : R = ![R 0, R 1] := by funext i; fin_cases i <;> rfl
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m'
  · change idxRelPair ρ (Bluepug.move 0 R) = rawStepPair _ _ 0 (idxRelPair ρ R)
    unfold rawStepPair; dsimp only [cond, Nat.ble, Nat.beq]; rw [hdiv, hmod, h01, move_0_p]
    simp [idxRelPair, map_inv, idxG132_inv]
  · change idxRelPair ρ (Bluepug.move 1 R) = rawStepPair _ _ 1 (idxRelPair ρ R)
    unfold rawStepPair; dsimp only [cond, Nat.ble, Nat.beq]; rw [hdiv, hmod, h01, move_1_p]
    simp [idxRelPair, map_inv, idxG132_inv]
  · change idxRelPair ρ (Bluepug.move 2 R) = rawStepPair _ _ 2 (idxRelPair ρ R)
    unfold rawStepPair; dsimp only [cond, Nat.ble, Nat.beq]; rw [hdiv, hmod, h01, move_2_p]
    simp [idxRelPair, map_mul, idxG132_mul]
  · change idxRelPair ρ (Bluepug.move 3 R) = rawStepPair _ _ 3 (idxRelPair ρ R)
    unfold rawStepPair; dsimp only [cond, Nat.ble, Nat.beq]; rw [hdiv, hmod, h01, move_3_p]
    simp [idxRelPair, map_mul, map_inv, idxG132_mul, idxG132_inv]
  · change idxRelPair ρ (Bluepug.move 4 R) = rawStepPair _ _ 4 (idxRelPair ρ R)
    unfold rawStepPair; dsimp only [cond, Nat.ble, Nat.beq]; rw [hdiv, hmod, h01, move_4_p]
    simp [idxRelPair, map_mul, idxG132_mul]
  · change idxRelPair ρ (Bluepug.move 5 R) = rawStepPair _ _ 5 (idxRelPair ρ R)
    unfold rawStepPair; dsimp only [cond, Nat.ble, Nat.beq]; rw [hdiv, hmod, h01, move_5_p]
    simp [idxRelPair, map_mul, map_inv, idxG132_mul, idxG132_inv]
  · change idxRelPair ρ (Bluepug.move 6 R) = rawStepPair _ _ 6 (idxRelPair ρ R)
    unfold rawStepPair; dsimp only [cond, Nat.ble, Nat.beq]; rw [hdiv, hmod, h01, move_6_p]
    simp [idxRelPair, map_mul, map_inv, idxG132_mul, idxG132_inv]
  · change idxRelPair ρ (Bluepug.move 7 R) = rawStepPair _ _ 7 (idxRelPair ρ R)
    unfold rawStepPair; dsimp only [cond, Nat.ble, Nat.beq]; rw [hdiv, hmod, h01, move_7_p, inv_inv]
    simp [idxRelPair, map_mul, map_inv, idxG132_mul, idxG132_inv]
  · change idxRelPair ρ (Bluepug.move 8 R) = rawStepPair _ _ 8 (idxRelPair ρ R)
    unfold rawStepPair; dsimp only [cond, Nat.ble, Nat.beq]; rw [hdiv, hmod, h01, move_8_p]
    simp [idxRelPair, map_mul, map_inv, idxG132_mul, idxG132_inv]
  · change idxRelPair ρ (Bluepug.move 9 R) = rawStepPair _ _ 9 (idxRelPair ρ R)
    unfold rawStepPair; dsimp only [cond, Nat.ble, Nat.beq]; rw [hdiv, hmod, h01, move_9_p, inv_inv]
    simp [idxRelPair, map_mul, map_inv, idxG132_mul, idxG132_inv]
  · change idxRelPair ρ (Bluepug.move 10 R) = rawStepPair _ _ 10 (idxRelPair ρ R)
    unfold rawStepPair; dsimp only [cond, Nat.ble, Nat.beq]; rw [hdiv, hmod, h01, move_10_p]
    simp [idxRelPair, map_mul, map_inv, idxG132_mul, idxG132_inv]
  · change idxRelPair ρ (Bluepug.move 11 R) = rawStepPair _ _ 11 (idxRelPair ρ R)
    unfold rawStepPair; dsimp only [cond, Nat.ble, Nat.beq]; rw [hdiv, hmod, h01, move_11_p, inv_inv]
    simp [idxRelPair, map_mul, map_inv, idxG132_mul, idxG132_inv]
  · change idxRelPair ρ (Bluepug.move 12 R) = rawStepPair _ _ 12 (idxRelPair ρ R)
    unfold rawStepPair; dsimp only [cond, Nat.ble, Nat.beq]; rw [hdiv, hmod, h01, move_12_p]
    simp [idxRelPair, map_mul, map_inv, idxG132_mul, idxG132_inv]
  · change idxRelPair ρ (Bluepug.move 13 R) = rawStepPair _ _ 13 (idxRelPair ρ R)
    unfold rawStepPair; dsimp only [cond, Nat.ble, Nat.beq]; rw [hdiv, hmod, h01, move_13_p, inv_inv]
    simp [idxRelPair, map_mul, map_inv, idxG132_mul, idxG132_inv]
  · have hmove : Bluepug.move (m' + 14) R = R := by rfl
    have hraw : rawStepPair (idxG132 (ρ gx)) (idxG132 (ρ gy)) (m' + 14) (idxRelPair ρ R) = idxRelPair ρ R := by
      unfold rawStepPair
      have b1 : Nat.ble (m' + 14) 5 = false := ble_false_of_lt (by omega)
      have b2 : Nat.ble (m' + 14) 9 = false := ble_false_of_lt (by omega)
      have b3 : Nat.ble (m' + 14) 13 = false := ble_false_of_lt (by omega)
      rw [b1, b2, b3]; rfl
    rw [hmove, hraw]

def checkBellmanAt (oracle : Nat → Nat) (gx gy st : Nat) : Bool :=
  let du := oracle st
  cond (Nat.ble 3 du) true
    (Nat.ble (oracle (rawStepPair gx gy 0 st)) du &&
     Nat.ble (oracle (rawStepPair gx gy 1 st)) du &&
     Nat.ble (oracle (rawStepPair gx gy 2 st)) du &&
     Nat.ble (oracle (rawStepPair gx gy 3 st)) du &&
     Nat.ble (oracle (rawStepPair gx gy 4 st)) du &&
     Nat.ble (oracle (rawStepPair gx gy 5 st)) du &&
     Nat.ble (oracle (rawStepPair gx gy 6 st)) (du + 1) &&
     Nat.ble (oracle (rawStepPair gx gy 7 st)) (du + 1) &&
     Nat.ble (oracle (rawStepPair gx gy 8 st)) (du + 1) &&
     Nat.ble (oracle (rawStepPair gx gy 9 st)) (du + 1) &&
     Nat.ble (oracle (rawStepPair gx gy 10 st)) (du + 1) &&
     Nat.ble (oracle (rawStepPair gx gy 11 st)) (du + 1) &&
     Nat.ble (oracle (rawStepPair gx gy 12 st)) (du + 1) &&
     Nat.ble (oracle (rawStepPair gx gy 13 st)) (du + 1))

def checkTree (oracle : Nat → Nat) (gx gy : Nat) : Nat → Nat → Bool
  | lo, 0 => cond (Nat.ble 17424 lo) true (checkBellmanAt oracle gx gy lo)
  | lo, d + 1 =>
    checkTree oracle gx gy lo d && checkTree oracle gx gy (lo + (1 <<< d)) d

theorem checkTree_sound (oracle : Nat → Nat) (gx gy : Nat) :
    ∀ d lo st, checkTree oracle gx gy lo d = true →
      lo ≤ st → st < lo + (1 <<< d) → st < 17424 → checkBellmanAt oracle gx gy st = true
  | 0, lo, st, hchk, h1, h2, h17 => by
    have hshift : (1 <<< 0) = 1 := rfl
    rw [hshift] at h2
    have hst : st = lo := by omega
    subst hst
    unfold checkTree at hchk
    have hb : Nat.ble 17424 st = false := ble_false_of_lt h17
    rw [hb] at hchk
    exact hchk
  | d + 1, lo, st, hchk, h1, h2, h17 => by
    unfold checkTree at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hl, hr⟩
    have hdouble : (1 <<< (d + 1)) = (1 <<< d) + (1 <<< d) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    rcases Nat.lt_or_ge st (lo + (1 <<< d)) with hlt | hge
    · exact checkTree_sound oracle gx gy d lo st hl h1 hlt h17
    · exact checkTree_sound oracle gx gy d (lo + (1 <<< d)) st hr hge (by omega) h17

theorem bellman_route_bound (oracle : Nat → Nat) (ρ : Word 2 →* G132)
    (hle3 : ∀ st, oracle st ≤ 3)
    (hbell : ∀ st, st < 17424 → checkBellmanAt oracle (idxG132 (ρ gx)) (idxG132 (ρ gy)) st = true)
    (S T : Relators 2) (ms : List ℕ)
    (hS : oracle (idxRelPair ρ S) = 0)
    (hT : oracle (idxRelPair ρ T) = 3)
    (hroute : applyRoute S ms = T) :
    3 ≤ conjCount ms := by
  have hstep : ∀ (R : Relators 2) (m : ℕ),
      oracle (idxRelPair ρ (Bluepug.move m R)) ≤ oracle (idxRelPair ρ R) + isConjMove m := by
    intro R m
    have hst : idxRelPair ρ R < 17424 := by
      have ha := idxG132_lt (ρ (R 0))
      have hb := idxG132_lt (ρ (R 1))
      unfold idxRelPair; omega
    have hat := hbell (idxRelPair ρ R) hst
    rw [idxRelPair_move]
    rcases Nat.lt_or_ge (oracle (idxRelPair ρ R)) 3 with hdu | hdu
    · unfold checkBellmanAt at hat
      dsimp only at hat
      rw [ble_false_of_lt hdu] at hat
      dsimp only [cond] at hat
      simp only [Bool.and_eq_true, Nat.ble_eq] at hat
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m'
      · change oracle (rawStepPair _ _ 0 _) ≤ _ + isConjMove 0; simp [isConjMove]; omega
      · change oracle (rawStepPair _ _ 1 _) ≤ _ + isConjMove 1; simp [isConjMove]; omega
      · change oracle (rawStepPair _ _ 2 _) ≤ _ + isConjMove 2; simp [isConjMove]; omega
      · change oracle (rawStepPair _ _ 3 _) ≤ _ + isConjMove 3; simp [isConjMove]; omega
      · change oracle (rawStepPair _ _ 4 _) ≤ _ + isConjMove 4; simp [isConjMove]; omega
      · change oracle (rawStepPair _ _ 5 _) ≤ _ + isConjMove 5; simp [isConjMove]; omega
      · change oracle (rawStepPair _ _ 6 _) ≤ _ + isConjMove 6; simp [isConjMove]; omega
      · change oracle (rawStepPair _ _ 7 _) ≤ _ + isConjMove 7; simp [isConjMove]; omega
      · change oracle (rawStepPair _ _ 8 _) ≤ _ + isConjMove 8; simp [isConjMove]; omega
      · change oracle (rawStepPair _ _ 9 _) ≤ _ + isConjMove 9; simp [isConjMove]; omega
      · change oracle (rawStepPair _ _ 10 _) ≤ _ + isConjMove 10; simp [isConjMove]; omega
      · change oracle (rawStepPair _ _ 11 _) ≤ _ + isConjMove 11; simp [isConjMove]; omega
      · change oracle (rawStepPair _ _ 12 _) ≤ _ + isConjMove 12; simp [isConjMove]; omega
      · change oracle (rawStepPair _ _ 13 _) ≤ _ + isConjMove 13; simp [isConjMove]; omega
      · have hraw : rawStepPair (idxG132 (ρ gx)) (idxG132 (ρ gy)) (m' + 14) (idxRelPair ρ R) = idxRelPair ρ R := by
          unfold rawStepPair
          have c1 : Nat.ble (m' + 14) 5 = false := ble_false_of_lt (by omega)
          have c2 : Nat.ble (m' + 14) 9 = false := ble_false_of_lt (by omega)
          have c3 : Nat.ble (m' + 14) 13 = false := ble_false_of_lt (by omega)
          rw [c1, c2, c3]; rfl
        rw [hraw]; omega
    · have htop := hle3 (rawStepPair (idxG132 (ρ gx)) (idxG132 (ρ gy)) m (idxRelPair ρ R))
      omega
  have hind : ∀ (R : Relators 2) (L : List ℕ),
      oracle (idxRelPair ρ (applyRoute R L)) ≤ oracle (idxRelPair ρ R) + conjCount L := by
    intro R L
    induction L generalizing R with
    | nil => simp [applyRoute]
    | cons m L ih =>
      change oracle (idxRelPair ρ (applyRoute (Bluepug.move m R) L)) ≤
        oracle (idxRelPair ρ R) + (isConjMove m + conjCount L)
      have h1 := ih (Bluepug.move m R)
      have h2 := hstep R m
      omega
  have hle := hind S ms
  rw [hroute, hS, hT] at hle
  omega

private def ms5OraBlk_0 (w : Nat) : Nat := (cond (Nat.blt w 32) (cond (Nat.blt w 16) (cond (Nat.blt w 8) (cond (Nat.blt w 4) (cond (Nat.blt w 2) (cond (Nat.blt w 1) 4294967295 4294967295) (cond (Nat.blt w 3) 4294967295 4294967295)) (cond (Nat.blt w 6) (cond (Nat.blt w 5) 4294967295 4294967295) (cond (Nat.blt w 7) 4294967295 4294967295))) (cond (Nat.blt w 12) (cond (Nat.blt w 10) (cond (Nat.blt w 9) 4294967295 4294967295) (cond (Nat.blt w 11) 4294967295 4294967295)) (cond (Nat.blt w 14) (cond (Nat.blt w 13) 4294967295 4294967295) (cond (Nat.blt w 15) 4294967295 4294967295)))) (cond (Nat.blt w 24) (cond (Nat.blt w 20) (cond (Nat.blt w 18) (cond (Nat.blt w 17) 4294967295 4294967295) (cond (Nat.blt w 19) 4294967295 4294967295)) (cond (Nat.blt w 22) (cond (Nat.blt w 21) 4294967295 4294967295) (cond (Nat.blt w 23) 4294967295 4294967295))) (cond (Nat.blt w 28) (cond (Nat.blt w 26) (cond (Nat.blt w 25) 4294967295 4294967295) (cond (Nat.blt w 27) 4294967295 4294967295)) (cond (Nat.blt w 30) (cond (Nat.blt w 29) 4294967295 4294967295) (cond (Nat.blt w 31) 4294967295 4294967295))))) (cond (Nat.blt w 48) (cond (Nat.blt w 40) (cond (Nat.blt w 36) (cond (Nat.blt w 34) (cond (Nat.blt w 33) 4294967295 4294967295) (cond (Nat.blt w 35) 4294967295 4294967295)) (cond (Nat.blt w 38) (cond (Nat.blt w 37) 4294967295 4294967295) (cond (Nat.blt w 39) 4294967295 4294967295))) (cond (Nat.blt w 44) (cond (Nat.blt w 42) (cond (Nat.blt w 41) 4294967295 4294967295) (cond (Nat.blt w 43) 4294967295 4294967295)) (cond (Nat.blt w 46) (cond (Nat.blt w 45) 4294967295 4294967295) (cond (Nat.blt w 47) 4294967295 4294967295)))) (cond (Nat.blt w 56) (cond (Nat.blt w 52) (cond (Nat.blt w 50) (cond (Nat.blt w 49) 4294967295 4294967295) (cond (Nat.blt w 51) 4294967295 4294967295)) (cond (Nat.blt w 54) (cond (Nat.blt w 53) 4294967295 4294967295) (cond (Nat.blt w 55) 4294967295 4294967295))) (cond (Nat.blt w 60) (cond (Nat.blt w 58) (cond (Nat.blt w 57) 4294967295 4294967295) (cond (Nat.blt w 59) 4294967295 4294967295)) (cond (Nat.blt w 62) (cond (Nat.blt w 61) 4294967295 4294967295) (cond (Nat.blt w 63) 4294967295 4294967295))))))
private def ms5OraBlk_1 (w : Nat) : Nat := (cond (Nat.blt w 96) (cond (Nat.blt w 80) (cond (Nat.blt w 72) (cond (Nat.blt w 68) (cond (Nat.blt w 66) (cond (Nat.blt w 65) 4294967295 4294967295) (cond (Nat.blt w 67) 4294967295 4294967295)) (cond (Nat.blt w 70) (cond (Nat.blt w 69) 4294967295 4294967295) (cond (Nat.blt w 71) 4294967295 4294967295))) (cond (Nat.blt w 76) (cond (Nat.blt w 74) (cond (Nat.blt w 73) 4294967295 4294967295) (cond (Nat.blt w 75) 4294967295 4294967295)) (cond (Nat.blt w 78) (cond (Nat.blt w 77) 4294967295 4294967295) (cond (Nat.blt w 79) 4294967295 4294967295)))) (cond (Nat.blt w 88) (cond (Nat.blt w 84) (cond (Nat.blt w 82) (cond (Nat.blt w 81) 4294967295 4294967295) (cond (Nat.blt w 83) 4294967295 4294967295)) (cond (Nat.blt w 86) (cond (Nat.blt w 85) 4294967295 4294967295) (cond (Nat.blt w 87) 4294967295 4294967295))) (cond (Nat.blt w 92) (cond (Nat.blt w 90) (cond (Nat.blt w 89) 4294967295 4294967295) (cond (Nat.blt w 91) 4294967295 4294967295)) (cond (Nat.blt w 94) (cond (Nat.blt w 93) 1785375151 2862258858) (cond (Nat.blt w 95) 4188710566 4294967295))))) (cond (Nat.blt w 112) (cond (Nat.blt w 104) (cond (Nat.blt w 100) (cond (Nat.blt w 98) (cond (Nat.blt w 97) 4294967295 2846883839) (cond (Nat.blt w 99) 2594859626 4294967295)) (cond (Nat.blt w 102) (cond (Nat.blt w 101) 1789505535 2573904298) (cond (Nat.blt w 103) 2862196394 4294967286))) (cond (Nat.blt w 108) (cond (Nat.blt w 106) (cond (Nat.blt w 105) 4294967295 2952790015) (cond (Nat.blt w 107) 2846517929 4294967146)) (cond (Nat.blt w 110) (cond (Nat.blt w 109) 2846883839 2863048298) (cond (Nat.blt w 111) 1785113242 4294965930)))) (cond (Nat.blt w 120) (cond (Nat.blt w 116) (cond (Nat.blt w 114) (cond (Nat.blt w 113) 4294967295 4294967295) (cond (Nat.blt w 115) 2792008111 4294945446)) (cond (Nat.blt w 118) (cond (Nat.blt w 117) 2952790015 2593811113) (cond (Nat.blt w 119) 2796198570 4294617513))) (cond (Nat.blt w 124) (cond (Nat.blt w 122) (cond (Nat.blt w 121) 4294967295 4294967295) (cond (Nat.blt w 123) 1789505535 4289370778)) (cond (Nat.blt w 126) (cond (Nat.blt w 125) 4294967295 1785375151) (cond (Nat.blt w 127) 2862262890 4205225638))))))
private def ms5OraBlk_2 (w : Nat) : Nat := (cond (Nat.blt w 160) (cond (Nat.blt w 144) (cond (Nat.blt w 136) (cond (Nat.blt w 132) (cond (Nat.blt w 130) (cond (Nat.blt w 129) 4294967295 4294967295) (cond (Nat.blt w 131) 2846883839 2859100778)) (cond (Nat.blt w 134) (cond (Nat.blt w 133) 4294967295 1789505535) (cond (Nat.blt w 135) 2594810282 2593826474))) (cond (Nat.blt w 140) (cond (Nat.blt w 138) (cond (Nat.blt w 137) 4294967290 4294967295) (cond (Nat.blt w 139) 2952790015 2846517929)) (cond (Nat.blt w 142) (cond (Nat.blt w 141) 4294967209 2846883839) (cond (Nat.blt w 143) 2795940458 1789307546)))) (cond (Nat.blt w 152) (cond (Nat.blt w 148) (cond (Nat.blt w 146) (cond (Nat.blt w 145) 4294965866 4294967295) (cond (Nat.blt w 147) 4294967295 2859116975)) (cond (Nat.blt w 150) (cond (Nat.blt w 149) 4294944422 2952790015) (cond (Nat.blt w 151) 2594859689 2796198554))) (cond (Nat.blt w 156) (cond (Nat.blt w 154) (cond (Nat.blt w 153) 4294551978 4294967295) (cond (Nat.blt w 155) 4294967295 1789505535)) (cond (Nat.blt w 158) (cond (Nat.blt w 157) 4288322218 4294967295) (cond (Nat.blt w 159) 2859116975 2862180970))))) (cond (Nat.blt w 176) (cond (Nat.blt w 168) (cond (Nat.blt w 164) (cond (Nat.blt w 162) (cond (Nat.blt w 161) 4133923494 4294967295) (cond (Nat.blt w 163) 4294967295 2846883839)) (cond (Nat.blt w 166) (cond (Nat.blt w 165) 1785375338 4294967295) (cond (Nat.blt w 167) 1789505535 2594810534))) (cond (Nat.blt w 172) (cond (Nat.blt w 170) (cond (Nat.blt w 169) 2594858666 4294967290) (cond (Nat.blt w 171) 4294967295 2952790015)) (cond (Nat.blt w 174) (cond (Nat.blt w 173) 2863033001 4294967209) (cond (Nat.blt w 175) 2845835263 1722456682)))) (cond (Nat.blt w 184) (cond (Nat.blt w 180) (cond (Nat.blt w 178) (cond (Nat.blt w 177) 2846272152 4294963818) (cond (Nat.blt w 179) 4294967295 4294967295)) (cond (Nat.blt w 182) (cond (Nat.blt w 181) 2590681503 4294928042) (cond (Nat.blt w 183) 4138379967 2863398911))) (cond (Nat.blt w 188) (cond (Nat.blt w 186) (cond (Nat.blt w 185) 4294967146 4294409197) (cond (Nat.blt w 187) 2008997887 3992977407)) (cond (Nat.blt w 190) (cond (Nat.blt w 189) 4294965115 4286037727) (cond (Nat.blt w 191) 2863316991 2885681146))))))
private def ms5OraBlk_3 (w : Nat) : Nat := (cond (Nat.blt w 224) (cond (Nat.blt w 208) (cond (Nat.blt w 200) (cond (Nat.blt w 196) (cond (Nat.blt w 194) (cond (Nat.blt w 193) 4294945450 4294967295) (cond (Nat.blt w 195) 4294967295 4294967295)) (cond (Nat.blt w 198) (cond (Nat.blt w 197) 4294967295 4294967295) (cond (Nat.blt w 199) 1434451967 4294964565))) (cond (Nat.blt w 204) (cond (Nat.blt w 202) (cond (Nat.blt w 201) 4283782487 2863316991) (cond (Nat.blt w 203) 2885681146 4294945450)) (cond (Nat.blt w 206) (cond (Nat.blt w 205) 4205488831 2863398911) (cond (Nat.blt w 207) 3221225386 4294617770)))) (cond (Nat.blt w 216) (cond (Nat.blt w 212) (cond (Nat.blt w 210) (cond (Nat.blt w 209) 2863311871 4294967295) (cond (Nat.blt w 211) 4294967295 4294967295)) (cond (Nat.blt w 214) (cond (Nat.blt w 213) 4294967295 4294967295) (cond (Nat.blt w 215) 4294967295 4205488831))) (cond (Nat.blt w 220) (cond (Nat.blt w 218) (cond (Nat.blt w 217) 2863398911 4294967210) (cond (Nat.blt w 219) 4294967295 4294967295)) (cond (Nat.blt w 222) (cond (Nat.blt w 221) 4294967295 4294967295) (cond (Nat.blt w 223) 4294967295 2863316991))))) (cond (Nat.blt w 240) (cond (Nat.blt w 232) (cond (Nat.blt w 228) (cond (Nat.blt w 226) (cond (Nat.blt w 225) 2885681146 4294945450) (cond (Nat.blt w 227) 4205488831 2863398911)) (cond (Nat.blt w 230) (cond (Nat.blt w 229) 3221225386 4294617770) (cond (Nat.blt w 231) 2863311871 2864709631))) (cond (Nat.blt w 236) (cond (Nat.blt w 234) (cond (Nat.blt w 233) 4294965930 4289374891) (cond (Nat.blt w 235) 2863316991 2885681146)) (cond (Nat.blt w 238) (cond (Nat.blt w 237) 4294945450 4205488831) (cond (Nat.blt w 239) 2863398911 3221225386)))) (cond (Nat.blt w 248) (cond (Nat.blt w 244) (cond (Nat.blt w 242) (cond (Nat.blt w 241) 4294617770 2863311871) (cond (Nat.blt w 243) 4294967295 4294967295)) (cond (Nat.blt w 246) (cond (Nat.blt w 245) 4294967295 4294967295) (cond (Nat.blt w 247) 4294967295 4294967295))) (cond (Nat.blt w 252) (cond (Nat.blt w 250) (cond (Nat.blt w 249) 4205488831 2863398911) (cond (Nat.blt w 251) 4294967210 4294967295)) (cond (Nat.blt w 254) (cond (Nat.blt w 253) 4294967295 4294967295) (cond (Nat.blt w 255) 4294967295 4294967295))))))
private def ms5OraBlk_4 (w : Nat) : Nat := (cond (Nat.blt w 288) (cond (Nat.blt w 272) (cond (Nat.blt w 264) (cond (Nat.blt w 260) (cond (Nat.blt w 258) (cond (Nat.blt w 257) 1431666687 1476394997) (cond (Nat.blt w 259) 4294923605 4205488831)) (cond (Nat.blt w 262) (cond (Nat.blt w 261) 2863398911 3221225386) (cond (Nat.blt w 263) 4294617770 2863311871))) (cond (Nat.blt w 268) (cond (Nat.blt w 266) (cond (Nat.blt w 265) 2864709631 4294965930) (cond (Nat.blt w 267) 4289374891 4294967295)) (cond (Nat.blt w 270) (cond (Nat.blt w 269) 4294967295 4294967295) (cond (Nat.blt w 271) 4294967295 4294967295)))) (cond (Nat.blt w 280) (cond (Nat.blt w 276) (cond (Nat.blt w 274) (cond (Nat.blt w 273) 3221225471 2846468774) (cond (Nat.blt w 275) 4294966890 4294700015)) (cond (Nat.blt w 278) (cond (Nat.blt w 277) 4294967295 4293898175) (cond (Nat.blt w 279) 4210819071 4290690814))) (cond (Nat.blt w 284) (cond (Nat.blt w 282) (cond (Nat.blt w 281) 4294967295 2796198591) (cond (Nat.blt w 283) 4294863529 4226543103)) (cond (Nat.blt w 286) (cond (Nat.blt w 285) 4294967295 3200180223) (cond (Nat.blt w 287) 3992977407 3200179179))))) (cond (Nat.blt w 304) (cond (Nat.blt w 296) (cond (Nat.blt w 292) (cond (Nat.blt w 290) (cond (Nat.blt w 289) 4294967295 2859106303) (cond (Nat.blt w 291) 4268403114 3958374399)) (cond (Nat.blt w 294) (cond (Nat.blt w 293) 4294967291 4227596287) (cond (Nat.blt w 295) 3221225466 3204427711))) (cond (Nat.blt w 300) (cond (Nat.blt w 298) (cond (Nat.blt w 297) 4294967230 2847932415) (cond (Nat.blt w 299) 1789504169 4009754622)) (cond (Nat.blt w 302) (cond (Nat.blt w 301) 4294966251 4026531839) (cond (Nat.blt w 303) 4294962158 4005490431)))) (cond (Nat.blt w 312) (cond (Nat.blt w 308) (cond (Nat.blt w 306) (cond (Nat.blt w 305) 4294950590 3221225471) (cond (Nat.blt w 307) 2846533286 4294966890)) (cond (Nat.blt w 310) (cond (Nat.blt w 309) 4294700015 4294967295) (cond (Nat.blt w 311) 4289707967 4227596287))) (cond (Nat.blt w 316) (cond (Nat.blt w 314) (cond (Nat.blt w 313) 4290690810 4294967295) (cond (Nat.blt w 315) 2862258879 4294863529)) (cond (Nat.blt w 318) (cond (Nat.blt w 317) 4226543615 4294967295) (cond (Nat.blt w 319) 3204381695 4022337535))))))
private def ms5OraBlk_5 (w : Nat) : Nat := (cond (Nat.blt w 352) (cond (Nat.blt w 336) (cond (Nat.blt w 328) (cond (Nat.blt w 324) (cond (Nat.blt w 322) (cond (Nat.blt w 321) 3200187375 4294967295) (cond (Nat.blt w 323) 1785380863 4268403114)) (cond (Nat.blt w 326) (cond (Nat.blt w 325) 3958308863 4294967291) (cond (Nat.blt w 327) 3152805887 3221225467))) (cond (Nat.blt w 332) (cond (Nat.blt w 330) (cond (Nat.blt w 329) 3203382206 4294967230) (cond (Nat.blt w 331) 2864709631 1789503913)) (cond (Nat.blt w 334) (cond (Nat.blt w 333) 4026531838 4294966251) (cond (Nat.blt w 335) 2952790015 4294963183)))) (cond (Nat.blt w 344) (cond (Nat.blt w 340) (cond (Nat.blt w 338) (cond (Nat.blt w 337) 4278123263 4294950590) (cond (Nat.blt w 339) 3221225471 2846271146)) (cond (Nat.blt w 342) (cond (Nat.blt w 341) 4294966890 4294700013) (cond (Nat.blt w 343) 4294967295 4290231999))) (cond (Nat.blt w 348) (cond (Nat.blt w 346) (cond (Nat.blt w 345) 2079064063 4290690779) (cond (Nat.blt w 347) 4294967295 2862262911)) (cond (Nat.blt w 350) (cond (Nat.blt w 349) 4294863529 4226543615) (cond (Nat.blt w 351) 4294967295 4277861375))))) (cond (Nat.blt w 368) (cond (Nat.blt w 360) (cond (Nat.blt w 356) (cond (Nat.blt w 354) (cond (Nat.blt w 353) 2948595711 3200188399) (cond (Nat.blt w 355) 4294967295 1789509631)) (cond (Nat.blt w 358) (cond (Nat.blt w 357) 4268403094 3958243327) (cond (Nat.blt w 359) 4294967291 3958374399))) (cond (Nat.blt w 364) (cond (Nat.blt w 362) (cond (Nat.blt w 361) 4294967163 3201810110) (cond (Nat.blt w 363) 4294967230 2847932415)) (cond (Nat.blt w 366) (cond (Nat.blt w 365) 4294963818 4286037727) (cond (Nat.blt w 367) 1789509631 3758096370)))) (cond (Nat.blt w 376) (cond (Nat.blt w 372) (cond (Nat.blt w 370) (cond (Nat.blt w 369) 4294932414 4152094207) (cond (Nat.blt w 371) 3202351103 3221225335)) (cond (Nat.blt w 374) (cond (Nat.blt w 373) 4294617770 4294967295) (cond (Nat.blt w 375) 2864709631 4294965930))) (cond (Nat.blt w 380) (cond (Nat.blt w 378) (cond (Nat.blt w 377) 4294967295 4294967295) (cond (Nat.blt w 379) 4294967295 4294967295)) (cond (Nat.blt w 382) (cond (Nat.blt w 381) 4116010367 2863398911) (cond (Nat.blt w 383) 2147483562 4294268245))))))
private def ms5OraBlk_6 (w : Nat) : Nat := (cond (Nat.blt w 416) (cond (Nat.blt w 400) (cond (Nat.blt w 392) (cond (Nat.blt w 388) (cond (Nat.blt w 386) (cond (Nat.blt w 385) 2863311871 2864709631) (cond (Nat.blt w 387) 4294965930 4289374891)) (cond (Nat.blt w 390) (cond (Nat.blt w 389) 2863316991 4294967290) (cond (Nat.blt w 391) 4294967295 4205488831))) (cond (Nat.blt w 396) (cond (Nat.blt w 394) (cond (Nat.blt w 393) 4294967295 4294967295) (cond (Nat.blt w 395) 4294967295 4294967295)) (cond (Nat.blt w 398) (cond (Nat.blt w 397) 2864709631 4294965930) (cond (Nat.blt w 399) 4294967295 2863316991)))) (cond (Nat.blt w 408) (cond (Nat.blt w 404) (cond (Nat.blt w 402) (cond (Nat.blt w 401) 4294967290 4294967295) (cond (Nat.blt w 403) 4294967295 4294967295)) (cond (Nat.blt w 406) (cond (Nat.blt w 405) 3221225471 4294617770) (cond (Nat.blt w 407) 2863311871 2864709631))) (cond (Nat.blt w 412) (cond (Nat.blt w 410) (cond (Nat.blt w 409) 4294965930 4289374891) (cond (Nat.blt w 411) 2863316991 2885681146)) (cond (Nat.blt w 414) (cond (Nat.blt w 413) 4294945450 4205488831) (cond (Nat.blt w 415) 2863398911 3221225386))))) (cond (Nat.blt w 432) (cond (Nat.blt w 424) (cond (Nat.blt w 420) (cond (Nat.blt w 418) (cond (Nat.blt w 417) 4294617770 2863311871) (cond (Nat.blt w 419) 2864709631 4294965930)) (cond (Nat.blt w 422) (cond (Nat.blt w 421) 4289374891 2863316991) (cond (Nat.blt w 423) 4294967290 4294967295))) (cond (Nat.blt w 428) (cond (Nat.blt w 426) (cond (Nat.blt w 425) 4205488831 4294967295) (cond (Nat.blt w 427) 4294967295 4294967295)) (cond (Nat.blt w 430) (cond (Nat.blt w 429) 4294967295 2864709631) (cond (Nat.blt w 431) 4294965930 4294967295)))) (cond (Nat.blt w 440) (cond (Nat.blt w 436) (cond (Nat.blt w 434) (cond (Nat.blt w 433) 2863316991 4294967290) (cond (Nat.blt w 435) 4294967295 4294967295)) (cond (Nat.blt w 438) (cond (Nat.blt w 437) 4294967295 2147483647) (cond (Nat.blt w 439) 4294268245 2863311871))) (cond (Nat.blt w 444) (cond (Nat.blt w 442) (cond (Nat.blt w 441) 1434451967 4294964565) (cond (Nat.blt w 443) 4289374891 2863316991)) (cond (Nat.blt w 446) (cond (Nat.blt w 445) 2885681146 4294945450) (cond (Nat.blt w 447) 4205488831 4294967295))))))
private def ms5OraBlk_7 (w : Nat) : Nat := (cond (Nat.blt w 480) (cond (Nat.blt w 464) (cond (Nat.blt w 456) (cond (Nat.blt w 452) (cond (Nat.blt w 450) (cond (Nat.blt w 449) 3221225471 4294617770) (cond (Nat.blt w 451) 4294967295 4294967295)) (cond (Nat.blt w 454) (cond (Nat.blt w 453) 4294967295 4294967295) (cond (Nat.blt w 455) 2863054847 4290690809))) (cond (Nat.blt w 460) (cond (Nat.blt w 458) (cond (Nat.blt w 457) 2862284799 4294967270) (cond (Nat.blt w 459) 2948595711 4294967279)) (cond (Nat.blt w 462) (cond (Nat.blt w 461) 3204381435 4294967230) (cond (Nat.blt w 463) 2579496959 3200177834)))) (cond (Nat.blt w 472) (cond (Nat.blt w 468) (cond (Nat.blt w 466) (cond (Nat.blt w 465) 2583691263 4294960810) (cond (Nat.blt w 467) 3758096383 4294950590)) (cond (Nat.blt w 470) (cond (Nat.blt w 469) 3689672191 4294950590) (cond (Nat.blt w 471) 2147483647 3204098666))) (cond (Nat.blt w 476) (cond (Nat.blt w 474) (cond (Nat.blt w 473) 4294967230 4293307034) (cond (Nat.blt w 475) 4294967295 4294638587)) (cond (Nat.blt w 478) (cond (Nat.blt w 477) 2948579327 4290690815) (cond (Nat.blt w 479) 4294967295 3936987583))))) (cond (Nat.blt w 496) (cond (Nat.blt w 488) (cond (Nat.blt w 484) (cond (Nat.blt w 482) (cond (Nat.blt w 481) 4294950590 3869940479) (cond (Nat.blt w 483) 4294967295 3958304767)) (cond (Nat.blt w 486) (cond (Nat.blt w 485) 4009754623 3200183998) (cond (Nat.blt w 487) 4294967295 2795945983))) (cond (Nat.blt w 492) (cond (Nat.blt w 490) (cond (Nat.blt w 489) 4290690810 2862284799) (cond (Nat.blt w 491) 4294967270 3217031167)) (cond (Nat.blt w 494) (cond (Nat.blt w 493) 4294967215 3204119547) (cond (Nat.blt w 495) 4294967230 2596274175)))) (cond (Nat.blt w 504) (cond (Nat.blt w 500) (cond (Nat.blt w 498) (cond (Nat.blt w 497) 3200187034 2600468479) (cond (Nat.blt w 499) 4294960810 4227858431)) (cond (Nat.blt w 502) (cond (Nat.blt w 501) 4294950654 4226805695) (cond (Nat.blt w 503) 4294950590 3221225471))) (cond (Nat.blt w 508) (cond (Nat.blt w 506) (cond (Nat.blt w 505) 3203033706 4294967230) (cond (Nat.blt w 507) 4293307034 4294967295)) (cond (Nat.blt w 510) (cond (Nat.blt w 509) 4294687723 3149840383) (cond (Nat.blt w 511) 4290690799 4294967295))))))
private def ms5OraBlk_8 (w : Nat) : Nat := (cond (Nat.blt w 544) (cond (Nat.blt w 528) (cond (Nat.blt w 520) (cond (Nat.blt w 516) (cond (Nat.blt w 514) (cond (Nat.blt w 513) 4188646079 4294950590) (cond (Nat.blt w 515) 3869940479 4294967295)) (cond (Nat.blt w 518) (cond (Nat.blt w 517) 4025462783 4211081215) (cond (Nat.blt w 519) 3200188158 4294967295))) (cond (Nat.blt w 524) (cond (Nat.blt w 522) (cond (Nat.blt w 521) 1722466303 4290690774) (cond (Nat.blt w 523) 2862219263 4294967270)) (cond (Nat.blt w 526) (cond (Nat.blt w 525) 3200253951 4294967223) (cond (Nat.blt w 527) 3202055147 4294967230)))) (cond (Nat.blt w 536) (cond (Nat.blt w 532) (cond (Nat.blt w 530) (cond (Nat.blt w 529) 2860515327 3200187034) (cond (Nat.blt w 531) 2600468479 4294960810)) (cond (Nat.blt w 534) (cond (Nat.blt w 533) 4227858431 4294967034) (cond (Nat.blt w 535) 4293898175 4294950590))) (cond (Nat.blt w 540) (cond (Nat.blt w 538) (cond (Nat.blt w 537) 3221225471 3201460905) (cond (Nat.blt w 539) 4294967230 4293307032)) (cond (Nat.blt w 542) (cond (Nat.blt w 541) 4294967295 4286311407) (cond (Nat.blt w 543) 3200188415 4290690775))))) (cond (Nat.blt w 560) (cond (Nat.blt w 552) (cond (Nat.blt w 548) (cond (Nat.blt w 546) (cond (Nat.blt w 545) 4294967295 4294967295) (cond (Nat.blt w 547) 4294967295 4294967295)) (cond (Nat.blt w 550) (cond (Nat.blt w 549) 4294967295 4294967295) (cond (Nat.blt w 551) 4294967295 4294967295))) (cond (Nat.blt w 556) (cond (Nat.blt w 554) (cond (Nat.blt w 553) 4294967295 4294967295) (cond (Nat.blt w 555) 4294967295 4294967295)) (cond (Nat.blt w 558) (cond (Nat.blt w 557) 4294967295 4294967295) (cond (Nat.blt w 559) 4294967295 4294967295)))) (cond (Nat.blt w 568) (cond (Nat.blt w 564) (cond (Nat.blt w 562) (cond (Nat.blt w 561) 4294967295 4294967295) (cond (Nat.blt w 563) 4294967295 4294967295)) (cond (Nat.blt w 566) (cond (Nat.blt w 565) 4294967295 4294967295) (cond (Nat.blt w 567) 4294967295 4294967295))) (cond (Nat.blt w 572) (cond (Nat.blt w 570) (cond (Nat.blt w 569) 4294967295 4294967295) (cond (Nat.blt w 571) 4294967295 4294967295)) (cond (Nat.blt w 574) (cond (Nat.blt w 573) 4294967295 4294967295) (cond (Nat.blt w 575) 4294967295 4294967295))))))
private def ms5OraBlk_9 (w : Nat) : Nat := (cond (Nat.blt w 608) (cond (Nat.blt w 592) (cond (Nat.blt w 584) (cond (Nat.blt w 580) (cond (Nat.blt w 578) (cond (Nat.blt w 577) 4294967295 4294967295) (cond (Nat.blt w 579) 4294967295 4294967295)) (cond (Nat.blt w 582) (cond (Nat.blt w 581) 4294967295 4294967295) (cond (Nat.blt w 583) 4294967295 4294967295))) (cond (Nat.blt w 588) (cond (Nat.blt w 586) (cond (Nat.blt w 585) 4294967295 4294967295) (cond (Nat.blt w 587) 4294967295 4294967295)) (cond (Nat.blt w 590) (cond (Nat.blt w 589) 4294967295 4294967295) (cond (Nat.blt w 591) 4294967295 4294967295)))) (cond (Nat.blt w 600) (cond (Nat.blt w 596) (cond (Nat.blt w 594) (cond (Nat.blt w 593) 4294967295 4294967295) (cond (Nat.blt w 595) 4294967295 4294967295)) (cond (Nat.blt w 598) (cond (Nat.blt w 597) 4294967295 4294967295) (cond (Nat.blt w 599) 4294967295 4294967295))) (cond (Nat.blt w 604) (cond (Nat.blt w 602) (cond (Nat.blt w 601) 4294967295 4294967295) (cond (Nat.blt w 603) 4294967295 4294967295)) (cond (Nat.blt w 606) (cond (Nat.blt w 605) 4294967295 4294967295) (cond (Nat.blt w 607) 4294967295 4294967295))))) (cond (Nat.blt w 624) (cond (Nat.blt w 616) (cond (Nat.blt w 612) (cond (Nat.blt w 610) (cond (Nat.blt w 609) 4294967295 4294967295) (cond (Nat.blt w 611) 4294967295 4294967295)) (cond (Nat.blt w 614) (cond (Nat.blt w 613) 4294967295 4294967295) (cond (Nat.blt w 615) 4294967295 4294967295))) (cond (Nat.blt w 620) (cond (Nat.blt w 618) (cond (Nat.blt w 617) 4294967295 4294967295) (cond (Nat.blt w 619) 4294967295 4294967295)) (cond (Nat.blt w 622) (cond (Nat.blt w 621) 4294967295 4294967295) (cond (Nat.blt w 623) 4294967295 4294967295)))) (cond (Nat.blt w 632) (cond (Nat.blt w 628) (cond (Nat.blt w 626) (cond (Nat.blt w 625) 4294967295 4294967295) (cond (Nat.blt w 627) 4294967295 4294967295)) (cond (Nat.blt w 630) (cond (Nat.blt w 629) 4294967295 4294967295) (cond (Nat.blt w 631) 4294967295 4294967295))) (cond (Nat.blt w 636) (cond (Nat.blt w 634) (cond (Nat.blt w 633) 4294967295 4294967295) (cond (Nat.blt w 635) 4294967295 4294967295)) (cond (Nat.blt w 638) (cond (Nat.blt w 637) 3204448255 4021272510) (cond (Nat.blt w 639) 4227591151 4294967034))))))
private def ms5OraBlk_10 (w : Nat) : Nat := (cond (Nat.blt w 672) (cond (Nat.blt w 656) (cond (Nat.blt w 648) (cond (Nat.blt w 644) (cond (Nat.blt w 642) (cond (Nat.blt w 641) 4294967295 4294967295) (cond (Nat.blt w 643) 3216948991 4294963119)) (cond (Nat.blt w 646) (cond (Nat.blt w 645) 3758096383 3202334398) (cond (Nat.blt w 647) 4226543038 4294700013))) (cond (Nat.blt w 652) (cond (Nat.blt w 650) (cond (Nat.blt w 649) 4294967295 4294967295) (cond (Nat.blt w 651) 3200180223 4290690783)) (cond (Nat.blt w 654) (cond (Nat.blt w 653) 4294967295 4223581951) (cond (Nat.blt w 655) 3958373115 4289707963)))) (cond (Nat.blt w 664) (cond (Nat.blt w 660) (cond (Nat.blt w 658) (cond (Nat.blt w 657) 4294967295 4294967295) (cond (Nat.blt w 659) 3204448255 4210817982)) (cond (Nat.blt w 662) (cond (Nat.blt w 661) 4294967295 3200184319) (cond (Nat.blt w 663) 4008439535 3203333099))) (cond (Nat.blt w 668) (cond (Nat.blt w 666) (cond (Nat.blt w 665) 4294967294 4294967295) (cond (Nat.blt w 667) 4026531839 4008689342)) (cond (Nat.blt w 670) (cond (Nat.blt w 669) 4294967275 3204448255) (cond (Nat.blt w 671) 2948579262 4227591151))))) (cond (Nat.blt w 688) (cond (Nat.blt w 680) (cond (Nat.blt w 676) (cond (Nat.blt w 674) (cond (Nat.blt w 673) 4294966011 4294967295) (cond (Nat.blt w 675) 4294967295 3216948991)) (cond (Nat.blt w 678) (cond (Nat.blt w 677) 4294946751 4294967295) (cond (Nat.blt w 679) 4277911230 3152801726))) (cond (Nat.blt w 684) (cond (Nat.blt w 682) (cond (Nat.blt w 681) 4294701039 4294967295) (cond (Nat.blt w 683) 4294967295 3200188415)) (cond (Nat.blt w 686) (cond (Nat.blt w 685) 4290707195 4294967295) (cond (Nat.blt w 687) 3955146479 3958307771)))) (cond (Nat.blt w 696) (cond (Nat.blt w 692) (cond (Nat.blt w 690) (cond (Nat.blt w 689) 4290494139 4294967295) (cond (Nat.blt w 691) 4294967295 3203399679)) (cond (Nat.blt w 694) (cond (Nat.blt w 693) 4223396798 4294967295) (cond (Nat.blt w 695) 3200188415 4025479087))) (cond (Nat.blt w 700) (cond (Nat.blt w 698) (cond (Nat.blt w 697) 4277861355 4294967294) (cond (Nat.blt w 699) 4294967295 4294967295)) (cond (Nat.blt w 702) (cond (Nat.blt w 701) 4021272254 4294967279) (cond (Nat.blt w 703) 3202351103 3082731454))))))
private def ms5OraBlk_11 (w : Nat) : Nat := (cond (Nat.blt w 736) (cond (Nat.blt w 720) (cond (Nat.blt w 712) (cond (Nat.blt w 708) (cond (Nat.blt w 706) (cond (Nat.blt w 705) 3959155693 4294966139) (cond (Nat.blt w 707) 4294967295 4294967295)) (cond (Nat.blt w 710) (cond (Nat.blt w 709) 3216948959 4294948798) (cond (Nat.blt w 711) 4294967295 4210802366))) (cond (Nat.blt w 716) (cond (Nat.blt w 714) (cond (Nat.blt w 713) 3152801790 4294963119) (cond (Nat.blt w 715) 4294967295 4294967295)) (cond (Nat.blt w 718) (cond (Nat.blt w 717) 3200188415 4294900475) (cond (Nat.blt w 719) 4294967295 4022255327)))) (cond (Nat.blt w 728) (cond (Nat.blt w 724) (cond (Nat.blt w 722) (cond (Nat.blt w 721) 3958209515 4156473083) (cond (Nat.blt w 723) 4294967295 4294967295)) (cond (Nat.blt w 726) (cond (Nat.blt w 725) 3202351103 2079059902) (cond (Nat.blt w 727) 4294967295 4294967295))) (cond (Nat.blt w 732) (cond (Nat.blt w 730) (cond (Nat.blt w 729) 4294967295 4294967295) (cond (Nat.blt w 731) 4294967295 4294967295)) (cond (Nat.blt w 734) (cond (Nat.blt w 733) 4294967295 4294967295) (cond (Nat.blt w 735) 4294967295 4294967295))))) (cond (Nat.blt w 752) (cond (Nat.blt w 744) (cond (Nat.blt w 740) (cond (Nat.blt w 738) (cond (Nat.blt w 737) 4294967295 4294967295) (cond (Nat.blt w 739) 4294967295 4294967295)) (cond (Nat.blt w 742) (cond (Nat.blt w 741) 4294967295 4294967295) (cond (Nat.blt w 743) 4294967295 4294967295))) (cond (Nat.blt w 748) (cond (Nat.blt w 746) (cond (Nat.blt w 745) 4294967295 4294967295) (cond (Nat.blt w 747) 4294967295 4294967295)) (cond (Nat.blt w 750) (cond (Nat.blt w 749) 4294967295 4294967295) (cond (Nat.blt w 751) 4294967295 4294967295)))) (cond (Nat.blt w 760) (cond (Nat.blt w 756) (cond (Nat.blt w 754) (cond (Nat.blt w 753) 4294967295 4294967295) (cond (Nat.blt w 755) 4294967295 4294967295)) (cond (Nat.blt w 758) (cond (Nat.blt w 757) 4294967295 4294967295) (cond (Nat.blt w 759) 4294967295 4294967295))) (cond (Nat.blt w 764) (cond (Nat.blt w 762) (cond (Nat.blt w 761) 4294967295 4294967295) (cond (Nat.blt w 763) 4294967295 4294967295)) (cond (Nat.blt w 766) (cond (Nat.blt w 765) 4294967295 4294967295) (cond (Nat.blt w 767) 4294967295 4294967295))))))
private def ms5OraBlk_12 (w : Nat) : Nat := (cond (Nat.blt w 800) (cond (Nat.blt w 784) (cond (Nat.blt w 776) (cond (Nat.blt w 772) (cond (Nat.blt w 770) (cond (Nat.blt w 769) 4294967295 4294967295) (cond (Nat.blt w 771) 4294967295 4294967295)) (cond (Nat.blt w 774) (cond (Nat.blt w 773) 4294967295 4294967295) (cond (Nat.blt w 775) 4294967295 4294967295))) (cond (Nat.blt w 780) (cond (Nat.blt w 778) (cond (Nat.blt w 777) 4294967295 4294967295) (cond (Nat.blt w 779) 4294967295 4294967295)) (cond (Nat.blt w 782) (cond (Nat.blt w 781) 4294967295 4294967295) (cond (Nat.blt w 783) 4294967295 4294967295)))) (cond (Nat.blt w 792) (cond (Nat.blt w 788) (cond (Nat.blt w 786) (cond (Nat.blt w 785) 4294967295 4294967295) (cond (Nat.blt w 787) 4294967295 4294967295)) (cond (Nat.blt w 790) (cond (Nat.blt w 789) 4294967295 4294967295) (cond (Nat.blt w 791) 4294967295 4294967295))) (cond (Nat.blt w 796) (cond (Nat.blt w 794) (cond (Nat.blt w 793) 4294967295 4294967295) (cond (Nat.blt w 795) 4294967295 4294967295)) (cond (Nat.blt w 798) (cond (Nat.blt w 797) 4294967295 4294967295) (cond (Nat.blt w 799) 4294967295 4294967295))))) (cond (Nat.blt w 816) (cond (Nat.blt w 808) (cond (Nat.blt w 804) (cond (Nat.blt w 802) (cond (Nat.blt w 801) 4294967295 4294967295) (cond (Nat.blt w 803) 4294967295 4294967295)) (cond (Nat.blt w 806) (cond (Nat.blt w 805) 4294967295 4294967295) (cond (Nat.blt w 807) 4294967295 4294967295))) (cond (Nat.blt w 812) (cond (Nat.blt w 810) (cond (Nat.blt w 809) 4294967295 4294967295) (cond (Nat.blt w 811) 4294967295 4294967295)) (cond (Nat.blt w 814) (cond (Nat.blt w 813) 4294967295 4294967295) (cond (Nat.blt w 815) 4294967295 4294967295)))) (cond (Nat.blt w 824) (cond (Nat.blt w 820) (cond (Nat.blt w 818) (cond (Nat.blt w 817) 4294967295 4294967295) (cond (Nat.blt w 819) 3216948991 3958370223)) (cond (Nat.blt w 822) (cond (Nat.blt w 821) 4277861371 4294967295) (cond (Nat.blt w 823) 4294967295 3204448255))) (cond (Nat.blt w 828) (cond (Nat.blt w 826) (cond (Nat.blt w 825) 4021272510 4294967295) (cond (Nat.blt w 827) 3200180223 3988700895)) (cond (Nat.blt w 830) (cond (Nat.blt w 829) 3958242283 4294967291) (cond (Nat.blt w 831) 4294967295 3758096383))))))
private def ms5OraBlk_13 (w : Nat) : Nat := (cond (Nat.blt w 864) (cond (Nat.blt w 848) (cond (Nat.blt w 840) (cond (Nat.blt w 836) (cond (Nat.blt w 834) (cond (Nat.blt w 833) 3202334398 4294967230) (cond (Nat.blt w 835) 3204448255 4210817982)) (cond (Nat.blt w 838) (cond (Nat.blt w 837) 3216763887 4294967215) (cond (Nat.blt w 839) 4294967295 4294967295))) (cond (Nat.blt w 844) (cond (Nat.blt w 842) (cond (Nat.blt w 841) 4223581951 4294966011) (cond (Nat.blt w 843) 4026531839 4008689342)) (cond (Nat.blt w 846) (cond (Nat.blt w 845) 4226543339 4294885102) (cond (Nat.blt w 847) 4294967295 4294967295)))) (cond (Nat.blt w 856) (cond (Nat.blt w 852) (cond (Nat.blt w 850) (cond (Nat.blt w 849) 3200184319 4293652207) (cond (Nat.blt w 851) 4294967295 3216948991)) (cond (Nat.blt w 854) (cond (Nat.blt w 853) 3958353855 4210818043) (cond (Nat.blt w 855) 4294967295 4294967295))) (cond (Nat.blt w 860) (cond (Nat.blt w 858) (cond (Nat.blt w 857) 3204448255 2948579262) (cond (Nat.blt w 859) 4294967295 3200188415)) (cond (Nat.blt w 862) (cond (Nat.blt w 861) 4022271739 4025465835) (cond (Nat.blt w 863) 4294967291 4294967295))))) (cond (Nat.blt w 880) (cond (Nat.blt w 872) (cond (Nat.blt w 868) (cond (Nat.blt w 866) (cond (Nat.blt w 865) 4294967295 4277911230) (cond (Nat.blt w 867) 4294967230 3203399679)) (cond (Nat.blt w 870) (cond (Nat.blt w 869) 4223396798 3199986670) (cond (Nat.blt w 871) 4294967227 4294967295))) (cond (Nat.blt w 876) (cond (Nat.blt w 874) (cond (Nat.blt w 873) 4294967295 3955146479) (cond (Nat.blt w 875) 4294966203 4294967295)) (cond (Nat.blt w 878) (cond (Nat.blt w 877) 4021272254 4226543599) (cond (Nat.blt w 879) 4294901498 4294967295)))) (cond (Nat.blt w 888) (cond (Nat.blt w 884) (cond (Nat.blt w 882) (cond (Nat.blt w 881) 4294967295 3200188415) (cond (Nat.blt w 883) 4293914543 4294967295)) (cond (Nat.blt w 886) (cond (Nat.blt w 885) 3216948959 3958224830) (cond (Nat.blt w 887) 4219202555 4294967295))) (cond (Nat.blt w 892) (cond (Nat.blt w 890) (cond (Nat.blt w 889) 4294967295 3202351103) (cond (Nat.blt w 891) 3082731454 4294967295)) (cond (Nat.blt w 894) (cond (Nat.blt w 893) 3200188415 4026465019) (cond (Nat.blt w 895) 4021271531 4294967295))))))
private def ms5OraBlk_14 (w : Nat) : Nat := (cond (Nat.blt w 928) (cond (Nat.blt w 912) (cond (Nat.blt w 904) (cond (Nat.blt w 900) (cond (Nat.blt w 898) (cond (Nat.blt w 897) 4294967295 4294967295) (cond (Nat.blt w 899) 4210802366 4294967294)) (cond (Nat.blt w 902) (cond (Nat.blt w 901) 3202351103 2079059902) (cond (Nat.blt w 903) 3204180973 4294965182))) (cond (Nat.blt w 908) (cond (Nat.blt w 906) (cond (Nat.blt w 905) 4294967295 4294967295) (cond (Nat.blt w 907) 4022255327 4294933483)) (cond (Nat.blt w 910) (cond (Nat.blt w 909) 4138379967 3202351103) (cond (Nat.blt w 911) 4294967159 4294409197)))) (cond (Nat.blt w 920) (cond (Nat.blt w 916) (cond (Nat.blt w 914) (cond (Nat.blt w 913) 2008997887 3992977407) (cond (Nat.blt w 915) 4294965115 4285180587)) (cond (Nat.blt w 918) (cond (Nat.blt w 917) 2863316991 4294967290) (cond (Nat.blt w 919) 4294967295 4294967295))) (cond (Nat.blt w 924) (cond (Nat.blt w 922) (cond (Nat.blt w 921) 4294967295 4294967295) (cond (Nat.blt w 923) 4294967295 2863311871)) (cond (Nat.blt w 926) (cond (Nat.blt w 925) 1434451967 4294964565) (cond (Nat.blt w 927) 4289374891 2863316991))))) (cond (Nat.blt w 944) (cond (Nat.blt w 936) (cond (Nat.blt w 932) (cond (Nat.blt w 930) (cond (Nat.blt w 929) 2885681146 4294945450) (cond (Nat.blt w 931) 4205488831 1431830527)) (cond (Nat.blt w 934) (cond (Nat.blt w 933) 3221225301 4294617770) (cond (Nat.blt w 935) 4294967295 4294967295))) (cond (Nat.blt w 940) (cond (Nat.blt w 938) (cond (Nat.blt w 937) 4294967295 4294967295) (cond (Nat.blt w 939) 4294967295 2885681151)) (cond (Nat.blt w 942) (cond (Nat.blt w 941) 4294945450 4205488831) (cond (Nat.blt w 943) 4294967295 4294967295)))) (cond (Nat.blt w 952) (cond (Nat.blt w 948) (cond (Nat.blt w 946) (cond (Nat.blt w 945) 4294967295 4294967295) (cond (Nat.blt w 947) 4294967295 4294967295)) (cond (Nat.blt w 950) (cond (Nat.blt w 949) 4289374891 2863316991) (cond (Nat.blt w 951) 2885681146 4294945450))) (cond (Nat.blt w 956) (cond (Nat.blt w 954) (cond (Nat.blt w 953) 4205488831 2863398911) (cond (Nat.blt w 955) 3221225386 4294617770)) (cond (Nat.blt w 958) (cond (Nat.blt w 957) 2863311871 2864709631) (cond (Nat.blt w 959) 4294965930 4289374891))))))
private def ms5OraBlk_15 (w : Nat) : Nat := (cond (Nat.blt w 992) (cond (Nat.blt w 976) (cond (Nat.blt w 968) (cond (Nat.blt w 964) (cond (Nat.blt w 962) (cond (Nat.blt w 961) 2863316991 2885681146) (cond (Nat.blt w 963) 4294945450 4205488831)) (cond (Nat.blt w 966) (cond (Nat.blt w 965) 2863398911 3221225386) (cond (Nat.blt w 967) 4294617770 4294967295))) (cond (Nat.blt w 972) (cond (Nat.blt w 970) (cond (Nat.blt w 969) 4294967295 4294967295) (cond (Nat.blt w 971) 4294967295 4294967295)) (cond (Nat.blt w 974) (cond (Nat.blt w 973) 2885681151 4294945450) (cond (Nat.blt w 975) 4205488831 4294967295)))) (cond (Nat.blt w 984) (cond (Nat.blt w 980) (cond (Nat.blt w 978) (cond (Nat.blt w 977) 4294967295 4294967295) (cond (Nat.blt w 979) 4294967295 4294967295)) (cond (Nat.blt w 982) (cond (Nat.blt w 981) 4294967295 4289374891) (cond (Nat.blt w 983) 1431666687 2885681141))) (cond (Nat.blt w 988) (cond (Nat.blt w 986) (cond (Nat.blt w 985) 4294945450 4205488831) (cond (Nat.blt w 987) 2863398911 3221225386)) (cond (Nat.blt w 990) (cond (Nat.blt w 989) 4294617770 1431656447) (cond (Nat.blt w 991) 2864709631 4294965930))))) (cond (Nat.blt w 1008) (cond (Nat.blt w 1000) (cond (Nat.blt w 996) (cond (Nat.blt w 994) (cond (Nat.blt w 993) 4294967295 4294967295) (cond (Nat.blt w 995) 4294967295 4294967295)) (cond (Nat.blt w 998) (cond (Nat.blt w 997) 4294967295 2863398911) (cond (Nat.blt w 999) 3221225386 3204033190))) (cond (Nat.blt w 1004) (cond (Nat.blt w 1002) (cond (Nat.blt w 1001) 4294967230 4294700015) (cond (Nat.blt w 1003) 4294967295 4293898175)) (cond (Nat.blt w 1006) (cond (Nat.blt w 1005) 4210819071 4268403118) (cond (Nat.blt w 1007) 4294967295 3601504959)))) (cond (Nat.blt w 1016) (cond (Nat.blt w 1012) (cond (Nat.blt w 1010) (cond (Nat.blt w 1009) 4294950590 4226543103) (cond (Nat.blt w 1011) 4294967295 3200180223)) (cond (Nat.blt w 1014) (cond (Nat.blt w 1013) 3992977407 1789504491) (cond (Nat.blt w 1015) 4294967294 2859106303))) (cond (Nat.blt w 1020) (cond (Nat.blt w 1018) (cond (Nat.blt w 1017) 4290690810 3958374399) (cond (Nat.blt w 1019) 4294967291 4227596287)) (cond (Nat.blt w 1022) (cond (Nat.blt w 1021) 3221225466 2846863295) (cond (Nat.blt w 1023) 4294966890 2847932415))))))
private def ms5OraBlk_16 (w : Nat) : Nat := (cond (Nat.blt w 1056) (cond (Nat.blt w 1040) (cond (Nat.blt w 1032) (cond (Nat.blt w 1028) (cond (Nat.blt w 1026) (cond (Nat.blt w 1025) 3200182953 4009754623) (cond (Nat.blt w 1027) 4294966251 4026531839)) (cond (Nat.blt w 1030) (cond (Nat.blt w 1029) 4294962158 2931748607) (cond (Nat.blt w 1031) 4294863529 3221225471))) (cond (Nat.blt w 1036) (cond (Nat.blt w 1034) (cond (Nat.blt w 1033) 3204097702 4294967230) (cond (Nat.blt w 1035) 4294700015 4294967295)) (cond (Nat.blt w 1038) (cond (Nat.blt w 1037) 4289707967 4227596287) (cond (Nat.blt w 1039) 4268403114 4294967295)))) (cond (Nat.blt w 1048) (cond (Nat.blt w 1044) (cond (Nat.blt w 1042) (cond (Nat.blt w 1041) 4204436159 4294950590) (cond (Nat.blt w 1043) 4226543615 4294967295)) (cond (Nat.blt w 1046) (cond (Nat.blt w 1045) 3204381695 4022337535) (cond (Nat.blt w 1047) 1789504495 4294967294))) (cond (Nat.blt w 1052) (cond (Nat.blt w 1050) (cond (Nat.blt w 1049) 1785380863 4290690794) (cond (Nat.blt w 1051) 3958308863 4294967291)) (cond (Nat.blt w 1054) (cond (Nat.blt w 1053) 3152805887 3221225467) (cond (Nat.blt w 1055) 2846866366 4294966890))))) (cond (Nat.blt w 1072) (cond (Nat.blt w 1064) (cond (Nat.blt w 1060) (cond (Nat.blt w 1058) (cond (Nat.blt w 1057) 2864709631 3200186793) (cond (Nat.blt w 1059) 4026531839 4294966251)) (cond (Nat.blt w 1062) (cond (Nat.blt w 1061) 2952790015 4294963183) (cond (Nat.blt w 1063) 2935945983 4294863529))) (cond (Nat.blt w 1068) (cond (Nat.blt w 1066) (cond (Nat.blt w 1065) 3221225471 3201738410) (cond (Nat.blt w 1067) 4294967230 4294700013)) (cond (Nat.blt w 1070) (cond (Nat.blt w 1069) 4294967295 4290231999) (cond (Nat.blt w 1071) 2079064063 4268403115)))) (cond (Nat.blt w 1080) (cond (Nat.blt w 1076) (cond (Nat.blt w 1074) (cond (Nat.blt w 1073) 4294967295 4204440191) (cond (Nat.blt w 1075) 4294950590 4226543615)) (cond (Nat.blt w 1078) (cond (Nat.blt w 1077) 4294967295 4277861375) (cond (Nat.blt w 1079) 2948595711 1789505519))) (cond (Nat.blt w 1084) (cond (Nat.blt w 1082) (cond (Nat.blt w 1081) 4294967294 1789509631) (cond (Nat.blt w 1083) 4290690774 3958243327)) (cond (Nat.blt w 1086) (cond (Nat.blt w 1085) 4294967291 3958374399) (cond (Nat.blt w 1087) 4294967163 2845294270))))))
private def ms5OraBlk_17 (w : Nat) : Nat := (cond (Nat.blt w 1120) (cond (Nat.blt w 1104) (cond (Nat.blt w 1096) (cond (Nat.blt w 1092) (cond (Nat.blt w 1090) (cond (Nat.blt w 1089) 4294966890 4294967295) (cond (Nat.blt w 1091) 4294967295 4294967295)) (cond (Nat.blt w 1094) (cond (Nat.blt w 1093) 4294967295 4294967295) (cond (Nat.blt w 1095) 4294967295 4294967295))) (cond (Nat.blt w 1100) (cond (Nat.blt w 1098) (cond (Nat.blt w 1097) 4294967295 4294967295) (cond (Nat.blt w 1099) 4294967295 4294967295)) (cond (Nat.blt w 1102) (cond (Nat.blt w 1101) 4294967295 4294967295) (cond (Nat.blt w 1103) 4294967295 4294967295)))) (cond (Nat.blt w 1112) (cond (Nat.blt w 1108) (cond (Nat.blt w 1106) (cond (Nat.blt w 1105) 4294967295 4294967295) (cond (Nat.blt w 1107) 4294967295 4294967295)) (cond (Nat.blt w 1110) (cond (Nat.blt w 1109) 4294967295 4294967295) (cond (Nat.blt w 1111) 4294967295 4294967295))) (cond (Nat.blt w 1116) (cond (Nat.blt w 1114) (cond (Nat.blt w 1113) 4294967295 4294967295) (cond (Nat.blt w 1115) 4294967295 4294967295)) (cond (Nat.blt w 1118) (cond (Nat.blt w 1117) 4294967295 4294967295) (cond (Nat.blt w 1119) 4294967295 4294967295))))) (cond (Nat.blt w 1136) (cond (Nat.blt w 1128) (cond (Nat.blt w 1124) (cond (Nat.blt w 1122) (cond (Nat.blt w 1121) 4294967295 4294967295) (cond (Nat.blt w 1123) 4294967295 4294967295)) (cond (Nat.blt w 1126) (cond (Nat.blt w 1125) 4294967295 4294967295) (cond (Nat.blt w 1127) 4294967295 4294967295))) (cond (Nat.blt w 1132) (cond (Nat.blt w 1130) (cond (Nat.blt w 1129) 4294967295 4294967295) (cond (Nat.blt w 1131) 4294967295 4294967295)) (cond (Nat.blt w 1134) (cond (Nat.blt w 1133) 4294967295 4294967295) (cond (Nat.blt w 1135) 4294967295 4294967295)))) (cond (Nat.blt w 1144) (cond (Nat.blt w 1140) (cond (Nat.blt w 1138) (cond (Nat.blt w 1137) 4294967295 4294967295) (cond (Nat.blt w 1139) 4294967295 4294967295)) (cond (Nat.blt w 1142) (cond (Nat.blt w 1141) 4294967295 4294967295) (cond (Nat.blt w 1143) 4294967295 4294967295))) (cond (Nat.blt w 1148) (cond (Nat.blt w 1146) (cond (Nat.blt w 1145) 4294967295 4294967295) (cond (Nat.blt w 1147) 4294967295 4294967295)) (cond (Nat.blt w 1150) (cond (Nat.blt w 1149) 4294967295 4294967295) (cond (Nat.blt w 1151) 4294967295 4294967295))))))
private def ms5OraWord (w : Nat) : Nat := (cond (Nat.blt w 576) (cond (Nat.blt w 256) (cond (Nat.blt w 128) (cond (Nat.blt w 64) (ms5OraBlk_0 w) (ms5OraBlk_1 w)) (cond (Nat.blt w 192) (ms5OraBlk_2 w) (ms5OraBlk_3 w))) (cond (Nat.blt w 384) (cond (Nat.blt w 320) (ms5OraBlk_4 w) (ms5OraBlk_5 w)) (cond (Nat.blt w 448) (ms5OraBlk_6 w) (cond (Nat.blt w 512) (ms5OraBlk_7 w) (ms5OraBlk_8 w))))) (cond (Nat.blt w 832) (cond (Nat.blt w 704) (cond (Nat.blt w 640) (ms5OraBlk_9 w) (ms5OraBlk_10 w)) (cond (Nat.blt w 768) (ms5OraBlk_11 w) (ms5OraBlk_12 w))) (cond (Nat.blt w 960) (cond (Nat.blt w 896) (ms5OraBlk_13 w) (ms5OraBlk_14 w)) (cond (Nat.blt w 1024) (ms5OraBlk_15 w) (cond (Nat.blt w 1088) (ms5OraBlk_16 w) (ms5OraBlk_17 w))))))
def ms5Ora (st : Nat) : Nat := (ms5OraWord (st >>> 4) >>> (2 * (st &&& 15))) &&& 3
theorem ms5Ora_le_three (st : Nat) : ms5Ora st ≤ 3 := Nat.and_le_right

private theorem ms5_chk_0 : checkTree ms5Ora 33 111 0 8 = true := rfl
private theorem ms5_chk_1 : checkTree ms5Ora 33 111 256 8 = true := rfl
private theorem ms5_chk_2 : checkTree ms5Ora 33 111 512 8 = true := rfl
private theorem ms5_chk_3 : checkTree ms5Ora 33 111 768 8 = true := rfl
private theorem ms5_chk_4 : checkTree ms5Ora 33 111 1024 8 = true := rfl
private theorem ms5_chk_5 : checkTree ms5Ora 33 111 1280 8 = true := rfl
private theorem ms5_chk_6 : checkTree ms5Ora 33 111 1536 8 = true := rfl
private theorem ms5_chk_7 : checkTree ms5Ora 33 111 1792 8 = true := rfl
private theorem ms5_chk_8 : checkTree ms5Ora 33 111 2048 8 = true := rfl
private theorem ms5_chk_9 : checkTree ms5Ora 33 111 2304 8 = true := rfl
private theorem ms5_chk_10 : checkTree ms5Ora 33 111 2560 8 = true := rfl
private theorem ms5_chk_11 : checkTree ms5Ora 33 111 2816 8 = true := rfl
private theorem ms5_chk_12 : checkTree ms5Ora 33 111 3072 8 = true := rfl
private theorem ms5_chk_13 : checkTree ms5Ora 33 111 3328 8 = true := rfl
private theorem ms5_chk_14 : checkTree ms5Ora 33 111 3584 8 = true := rfl
private theorem ms5_chk_15 : checkTree ms5Ora 33 111 3840 8 = true := rfl
private theorem ms5_chk_16 : checkTree ms5Ora 33 111 4096 8 = true := rfl
private theorem ms5_chk_17 : checkTree ms5Ora 33 111 4352 8 = true := rfl
private theorem ms5_chk_18 : checkTree ms5Ora 33 111 4608 8 = true := rfl
private theorem ms5_chk_19 : checkTree ms5Ora 33 111 4864 8 = true := rfl
private theorem ms5_chk_20 : checkTree ms5Ora 33 111 5120 8 = true := rfl
private theorem ms5_chk_21 : checkTree ms5Ora 33 111 5376 8 = true := rfl
private theorem ms5_chk_22 : checkTree ms5Ora 33 111 5632 8 = true := rfl
private theorem ms5_chk_23 : checkTree ms5Ora 33 111 5888 8 = true := rfl
private theorem ms5_chk_24 : checkTree ms5Ora 33 111 6144 8 = true := rfl
private theorem ms5_chk_25 : checkTree ms5Ora 33 111 6400 8 = true := rfl
private theorem ms5_chk_26 : checkTree ms5Ora 33 111 6656 8 = true := rfl
private theorem ms5_chk_27 : checkTree ms5Ora 33 111 6912 8 = true := rfl
private theorem ms5_chk_28 : checkTree ms5Ora 33 111 7168 8 = true := rfl
private theorem ms5_chk_29 : checkTree ms5Ora 33 111 7424 8 = true := rfl
private theorem ms5_chk_30 : checkTree ms5Ora 33 111 7680 8 = true := rfl
private theorem ms5_chk_31 : checkTree ms5Ora 33 111 7936 8 = true := rfl
private theorem ms5_chk_32 : checkTree ms5Ora 33 111 8192 8 = true := rfl
private theorem ms5_chk_33 : checkTree ms5Ora 33 111 8448 8 = true := rfl
private theorem ms5_chk_34 : checkTree ms5Ora 33 111 8704 8 = true := rfl
private theorem ms5_chk_35 : checkTree ms5Ora 33 111 8960 8 = true := rfl
private theorem ms5_chk_36 : checkTree ms5Ora 33 111 9216 8 = true := rfl
private theorem ms5_chk_37 : checkTree ms5Ora 33 111 9472 8 = true := rfl
private theorem ms5_chk_38 : checkTree ms5Ora 33 111 9728 8 = true := rfl
private theorem ms5_chk_39 : checkTree ms5Ora 33 111 9984 8 = true := rfl
private theorem ms5_chk_40 : checkTree ms5Ora 33 111 10240 8 = true := rfl
private theorem ms5_chk_41 : checkTree ms5Ora 33 111 10496 8 = true := rfl
private theorem ms5_chk_42 : checkTree ms5Ora 33 111 10752 8 = true := rfl
private theorem ms5_chk_43 : checkTree ms5Ora 33 111 11008 8 = true := rfl
private theorem ms5_chk_44 : checkTree ms5Ora 33 111 11264 8 = true := rfl
private theorem ms5_chk_45 : checkTree ms5Ora 33 111 11520 8 = true := rfl
private theorem ms5_chk_46 : checkTree ms5Ora 33 111 11776 8 = true := rfl
private theorem ms5_chk_47 : checkTree ms5Ora 33 111 12032 8 = true := rfl
private theorem ms5_chk_48 : checkTree ms5Ora 33 111 12288 8 = true := rfl
private theorem ms5_chk_49 : checkTree ms5Ora 33 111 12544 8 = true := rfl
private theorem ms5_chk_50 : checkTree ms5Ora 33 111 12800 8 = true := rfl
private theorem ms5_chk_51 : checkTree ms5Ora 33 111 13056 8 = true := rfl
private theorem ms5_chk_52 : checkTree ms5Ora 33 111 13312 8 = true := rfl
private theorem ms5_chk_53 : checkTree ms5Ora 33 111 13568 8 = true := rfl
private theorem ms5_chk_54 : checkTree ms5Ora 33 111 13824 8 = true := rfl
private theorem ms5_chk_55 : checkTree ms5Ora 33 111 14080 8 = true := rfl
private theorem ms5_chk_56 : checkTree ms5Ora 33 111 14336 8 = true := rfl
private theorem ms5_chk_57 : checkTree ms5Ora 33 111 14592 8 = true := rfl
private theorem ms5_chk_58 : checkTree ms5Ora 33 111 14848 8 = true := rfl
private theorem ms5_chk_59 : checkTree ms5Ora 33 111 15104 8 = true := rfl
private theorem ms5_chk_60 : checkTree ms5Ora 33 111 15360 8 = true := rfl
private theorem ms5_chk_61 : checkTree ms5Ora 33 111 15616 8 = true := rfl
private theorem ms5_chk_62 : checkTree ms5Ora 33 111 15872 8 = true := rfl
private theorem ms5_chk_63 : checkTree ms5Ora 33 111 16128 8 = true := rfl
private theorem ms5_chk_64 : checkTree ms5Ora 33 111 16384 8 = true := rfl
private theorem ms5_chk_65 : checkTree ms5Ora 33 111 16640 8 = true := rfl
private theorem ms5_chk_66 : checkTree ms5Ora 33 111 16896 8 = true := rfl
private theorem ms5_chk_67 : checkTree ms5Ora 33 111 17152 8 = true := rfl
private theorem ms5_chk_68 : checkTree ms5Ora 33 111 17408 8 = true := rfl
private theorem ms5_bellman_all (st : Nat) (hst : st < 17424) :
    checkBellmanAt ms5Ora 33 111 st = true := by
  have hp8 : (1 <<< 8) = 256 := rfl
  by_cases h_0_68 : st < 8704
  · by_cases h_0_33 : st < 4352
    · by_cases h_0_16 : st < 2048
      · by_cases h_0_7 : st < 1024
        · by_cases h_0_3 : st < 512
          · by_cases h_0_1 : st < 256
            · exact checkTree_sound ms5Ora 33 111 8 0 st ms5_chk_0 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 256 st ms5_chk_1 (by omega) (by omega) hst
          · by_cases h_2_3 : st < 768
            · exact checkTree_sound ms5Ora 33 111 8 512 st ms5_chk_2 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 768 st ms5_chk_3 (by omega) (by omega) hst
        · by_cases h_4_7 : st < 1536
          · by_cases h_4_5 : st < 1280
            · exact checkTree_sound ms5Ora 33 111 8 1024 st ms5_chk_4 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 1280 st ms5_chk_5 (by omega) (by omega) hst
          · by_cases h_6_7 : st < 1792
            · exact checkTree_sound ms5Ora 33 111 8 1536 st ms5_chk_6 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 1792 st ms5_chk_7 (by omega) (by omega) hst
      · by_cases h_8_16 : st < 3072
        · by_cases h_8_11 : st < 2560
          · by_cases h_8_9 : st < 2304
            · exact checkTree_sound ms5Ora 33 111 8 2048 st ms5_chk_8 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 2304 st ms5_chk_9 (by omega) (by omega) hst
          · by_cases h_10_11 : st < 2816
            · exact checkTree_sound ms5Ora 33 111 8 2560 st ms5_chk_10 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 2816 st ms5_chk_11 (by omega) (by omega) hst
        · by_cases h_12_16 : st < 3584
          · by_cases h_12_13 : st < 3328
            · exact checkTree_sound ms5Ora 33 111 8 3072 st ms5_chk_12 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 3328 st ms5_chk_13 (by omega) (by omega) hst
          · by_cases h_14_16 : st < 3840
            · exact checkTree_sound ms5Ora 33 111 8 3584 st ms5_chk_14 (by omega) (by omega) hst
            · by_cases h_15_16 : st < 4096
              · exact checkTree_sound ms5Ora 33 111 8 3840 st ms5_chk_15 (by omega) (by omega) hst
              · exact checkTree_sound ms5Ora 33 111 8 4096 st ms5_chk_16 (by omega) (by omega) hst
    · by_cases h_17_33 : st < 6400
      · by_cases h_17_24 : st < 5376
        · by_cases h_17_20 : st < 4864
          · by_cases h_17_18 : st < 4608
            · exact checkTree_sound ms5Ora 33 111 8 4352 st ms5_chk_17 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 4608 st ms5_chk_18 (by omega) (by omega) hst
          · by_cases h_19_20 : st < 5120
            · exact checkTree_sound ms5Ora 33 111 8 4864 st ms5_chk_19 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 5120 st ms5_chk_20 (by omega) (by omega) hst
        · by_cases h_21_24 : st < 5888
          · by_cases h_21_22 : st < 5632
            · exact checkTree_sound ms5Ora 33 111 8 5376 st ms5_chk_21 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 5632 st ms5_chk_22 (by omega) (by omega) hst
          · by_cases h_23_24 : st < 6144
            · exact checkTree_sound ms5Ora 33 111 8 5888 st ms5_chk_23 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 6144 st ms5_chk_24 (by omega) (by omega) hst
      · by_cases h_25_33 : st < 7424
        · by_cases h_25_28 : st < 6912
          · by_cases h_25_26 : st < 6656
            · exact checkTree_sound ms5Ora 33 111 8 6400 st ms5_chk_25 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 6656 st ms5_chk_26 (by omega) (by omega) hst
          · by_cases h_27_28 : st < 7168
            · exact checkTree_sound ms5Ora 33 111 8 6912 st ms5_chk_27 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 7168 st ms5_chk_28 (by omega) (by omega) hst
        · by_cases h_29_33 : st < 7936
          · by_cases h_29_30 : st < 7680
            · exact checkTree_sound ms5Ora 33 111 8 7424 st ms5_chk_29 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 7680 st ms5_chk_30 (by omega) (by omega) hst
          · by_cases h_31_33 : st < 8192
            · exact checkTree_sound ms5Ora 33 111 8 7936 st ms5_chk_31 (by omega) (by omega) hst
            · by_cases h_32_33 : st < 8448
              · exact checkTree_sound ms5Ora 33 111 8 8192 st ms5_chk_32 (by omega) (by omega) hst
              · exact checkTree_sound ms5Ora 33 111 8 8448 st ms5_chk_33 (by omega) (by omega) hst
  · by_cases h_34_68 : st < 13056
    · by_cases h_34_50 : st < 10752
      · by_cases h_34_41 : st < 9728
        · by_cases h_34_37 : st < 9216
          · by_cases h_34_35 : st < 8960
            · exact checkTree_sound ms5Ora 33 111 8 8704 st ms5_chk_34 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 8960 st ms5_chk_35 (by omega) (by omega) hst
          · by_cases h_36_37 : st < 9472
            · exact checkTree_sound ms5Ora 33 111 8 9216 st ms5_chk_36 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 9472 st ms5_chk_37 (by omega) (by omega) hst
        · by_cases h_38_41 : st < 10240
          · by_cases h_38_39 : st < 9984
            · exact checkTree_sound ms5Ora 33 111 8 9728 st ms5_chk_38 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 9984 st ms5_chk_39 (by omega) (by omega) hst
          · by_cases h_40_41 : st < 10496
            · exact checkTree_sound ms5Ora 33 111 8 10240 st ms5_chk_40 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 10496 st ms5_chk_41 (by omega) (by omega) hst
      · by_cases h_42_50 : st < 11776
        · by_cases h_42_45 : st < 11264
          · by_cases h_42_43 : st < 11008
            · exact checkTree_sound ms5Ora 33 111 8 10752 st ms5_chk_42 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 11008 st ms5_chk_43 (by omega) (by omega) hst
          · by_cases h_44_45 : st < 11520
            · exact checkTree_sound ms5Ora 33 111 8 11264 st ms5_chk_44 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 11520 st ms5_chk_45 (by omega) (by omega) hst
        · by_cases h_46_50 : st < 12288
          · by_cases h_46_47 : st < 12032
            · exact checkTree_sound ms5Ora 33 111 8 11776 st ms5_chk_46 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 12032 st ms5_chk_47 (by omega) (by omega) hst
          · by_cases h_48_50 : st < 12544
            · exact checkTree_sound ms5Ora 33 111 8 12288 st ms5_chk_48 (by omega) (by omega) hst
            · by_cases h_49_50 : st < 12800
              · exact checkTree_sound ms5Ora 33 111 8 12544 st ms5_chk_49 (by omega) (by omega) hst
              · exact checkTree_sound ms5Ora 33 111 8 12800 st ms5_chk_50 (by omega) (by omega) hst
    · by_cases h_51_68 : st < 15360
      · by_cases h_51_59 : st < 14080
        · by_cases h_51_54 : st < 13568
          · by_cases h_51_52 : st < 13312
            · exact checkTree_sound ms5Ora 33 111 8 13056 st ms5_chk_51 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 13312 st ms5_chk_52 (by omega) (by omega) hst
          · by_cases h_53_54 : st < 13824
            · exact checkTree_sound ms5Ora 33 111 8 13568 st ms5_chk_53 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 13824 st ms5_chk_54 (by omega) (by omega) hst
        · by_cases h_55_59 : st < 14592
          · by_cases h_55_56 : st < 14336
            · exact checkTree_sound ms5Ora 33 111 8 14080 st ms5_chk_55 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 14336 st ms5_chk_56 (by omega) (by omega) hst
          · by_cases h_57_59 : st < 14848
            · exact checkTree_sound ms5Ora 33 111 8 14592 st ms5_chk_57 (by omega) (by omega) hst
            · by_cases h_58_59 : st < 15104
              · exact checkTree_sound ms5Ora 33 111 8 14848 st ms5_chk_58 (by omega) (by omega) hst
              · exact checkTree_sound ms5Ora 33 111 8 15104 st ms5_chk_59 (by omega) (by omega) hst
      · by_cases h_60_68 : st < 16384
        · by_cases h_60_63 : st < 15872
          · by_cases h_60_61 : st < 15616
            · exact checkTree_sound ms5Ora 33 111 8 15360 st ms5_chk_60 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 15616 st ms5_chk_61 (by omega) (by omega) hst
          · by_cases h_62_63 : st < 16128
            · exact checkTree_sound ms5Ora 33 111 8 15872 st ms5_chk_62 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 16128 st ms5_chk_63 (by omega) (by omega) hst
        · by_cases h_64_68 : st < 16896
          · by_cases h_64_65 : st < 16640
            · exact checkTree_sound ms5Ora 33 111 8 16384 st ms5_chk_64 (by omega) (by omega) hst
            · exact checkTree_sound ms5Ora 33 111 8 16640 st ms5_chk_65 (by omega) (by omega) hst
          · by_cases h_66_68 : st < 17152
            · exact checkTree_sound ms5Ora 33 111 8 16896 st ms5_chk_66 (by omega) (by omega) hst
            · by_cases h_67_68 : st < 17408
              · exact checkTree_sound ms5Ora 33 111 8 17152 st ms5_chk_67 (by omega) (by omega) hst
              · exact checkTree_sound ms5Ora 33 111 8 17408 st ms5_chk_68 (by omega) (by omega) hst

def rhoMS5 : Word 2 →* G132 :=
  FreeGroup.lift fun i : Fin 2 =>
    if i = 0 then (.e1, ⟨true, 0, by decide⟩) else (.e5, ⟨false, 1, by decide⟩)

theorem idx_rhoMS5_gx : idxG132 (rhoMS5 gx) = 33 := rfl
theorem idx_rhoMS5_gy : idxG132 (rhoMS5 gy) = 111 := rfl

private theorem ms5_idx_start : idxRelPair rhoMS5 (MS 5) = 2816 := by
  unfold idxRelPair MS
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    map_mul, map_inv, map_pow, idxG132_mul, idxG132_inv, idxG132_pow, idx_rhoMS5_gx, idx_rhoMS5_gy]
  rfl

private theorem ms5_idx_std : idxRelPair rhoMS5 (standard 2) = 4467 := by
  have h0 : standard 2 0 = gx := rfl
  have h1 : standard 2 1 = gy := rfl
  unfold idxRelPair; rw [h0, h1, idx_rhoMS5_gx, idx_rhoMS5_gy]

theorem ms41_ms5_to_standard_ge_3 (ms : List ℕ) (h : applyRoute (MS 5) ms = standard 2) :
    3 ≤ conjCount ms :=
  bellman_route_bound ms5Ora rhoMS5 ms5Ora_le_three
    (by rw [idx_rhoMS5_gx, idx_rhoMS5_gy]; exact ms5_bellman_all)
    (MS 5) (standard 2) ms
    (by rw [ms5_idx_start]; rfl)
    (by rw [ms5_idx_std]; rfl) h

end MS5Conjugations
