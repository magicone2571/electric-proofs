/-!
# The dyadic boundary operator and a counterexample to the proposed cell count
At k = −1026 the tilted example has A(k) = 1024, two below the prediction.
Zero external dependencies (pure Lean 4.29.1 core).
-/

namespace FL22

def iabs (x : Int) : Int := if 0 ≤ x then x else -x

/-- Boundary of a 2-chain `c : Int → Int` along a single `2ℤ`-progression (`u = 2 * j`). -/
def boundaryT (c : Int → Int) (j : Int) : Int :=
  c j - c (j - 1)

/-- Uniqueness of left-vanishing (hence finitely-supported) solutions to `boundaryT c = g`. -/
theorem boundaryT_unique {c₁ c₂ : Int → Int}
    (h_supp₁ : ∃ B : Int, ∀ j < B, c₁ j = 0)
    (h_supp₂ : ∃ B : Int, ∀ j < B, c₂ j = 0)
    (h_eq : ∀ j : Int, boundaryT c₁ j = boundaryT c₂ j) :
    ∀ j : Int, c₁ j = c₂ j := by
  obtain ⟨B₁, h₁⟩ := h_supp₁
  obtain ⟨B₂, h₂⟩ := h_supp₂
  let B := if B₁ ≤ B₂ then B₁ else B₂
  have hB₁_le : B ≤ B₁ := by dsimp [B]; split <;> omega
  have hB₂_le : B ≤ B₂ := by dsimp [B]; split <;> omega
  have h_const : ∀ d : Nat, ∀ j : Int, c₁ j - c₂ j = c₁ (j - d) - c₂ (j - d) := by
    intro d
    induction d with
    | zero => intro j; simp
    | succ d ih =>
      intro j
      have hstep := h_eq (j - d)
      simp only [boundaryT] at hstep
      have hsub : j - ((d + 1 : Nat) : Int) = (j - (d : Int)) - 1 := by omega
      rw [hsub]
      have := ih j
      omega
  intro j
  by_cases hBj : B ≤ j
  · have hd_lt : j - ((j - B + 1).toNat : Int) < B := by omega
    have hcd := h_const (j - B + 1).toNat j
    rw [h₁ _ (Int.lt_of_lt_of_le hd_lt hB₁_le),
        h₂ _ (Int.lt_of_lt_of_le hd_lt hB₂_le)] at hcd
    omega
  · have hlt : j < B := by omega
    rw [h₁ _ (Int.lt_of_lt_of_le hlt hB₁_le),
        h₂ _ (Int.lt_of_lt_of_le hlt hB₂_le)]

/-- Shift added to `c_{-1}` to pass from `P_{-1} = T` to `P_k = z^(k+1) T` on `2ℤ`
    (`u = 2 * j`, where `P_k` has target `-2*(k+1)`, i.e. `j = -(k+1)`). -/
def shiftDelta (k j : Int) : Int :=
  if 0 ≤ k then
    if -(k + 1) ≤ j ∧ j ≤ -1 then 1 else 0
  else if k ≤ -2 then
    if 0 ≤ j ∧ j ≤ -(k + 2) then -1 else 0
  else 0

theorem shiftDelta_boundary (k j : Int) :
    boundaryT (shiftDelta k) j =
      (if j = -(k + 1) then 1 else 0) - (if j = 0 then 1 else 0) := by
  simp only [boundaryT, shiftDelta]
  split <;> split <;> split <;> omega

/-- Given `c₀` solving `boundaryT c₀ j = f j + [j = 0]`, `c_k := c₀ + shiftDelta k`
    solves `boundaryT c_k j = f j + [j = -(k+1)]` for every `k, j : Int`. -/
theorem shifted_chain_solves {c₀ f : Int → Int}
    (h₀ : ∀ j : Int, boundaryT c₀ j = f j + if j = 0 then 1 else 0) (k j : Int) :
    boundaryT (fun i => c₀ i + shiftDelta k i) j =
      f j + if j = -(k + 1) then 1 else 0 := by
  have h1 := h₀ j
  have h2 := shiftDelta_boundary k j
  simp only [boundaryT] at h1 h2 ⊢
  omega

/-- Right tail growth: if `c₀ (-(k+2)) = 0` and `k ≥ 0`, stepping `k → k + 1` adds `1`. -/
theorem tail_step_right {c₀ : Int → Int} {k : Int} (hk : 0 ≤ k)
    (hzero : c₀ (-(k + 2)) = 0) :
    iabs (c₀ (-(k + 2)) + shiftDelta (k + 1) (-(k + 2))) -
      iabs (c₀ (-(k + 2)) + shiftDelta k (-(k + 2))) = 1 := by
  rw [hzero]
  simp only [shiftDelta, iabs]
  split <;> split <;> omega

/-- Left tail growth: if `c₀ (-(k+1)) = 0` and `k ≤ -2`, stepping `k → k - 1` adds `1`. -/
theorem tail_step_left {c₀ : Int → Int} {k : Int} (hk : k ≤ -2)
    (hzero : c₀ (-(k + 1)) = 0) :
    iabs (c₀ (-(k + 1)) + shiftDelta (k - 1) (-(k + 1))) -
      iabs (c₀ (-(k + 1)) + shiftDelta k (-(k + 1))) = 1 := by
  rw [hzero]
  simp only [shiftDelta, iabs]
  split <;> split <;> omega

/-- Crossing a positive cell `c₀ j ≥ 1` at `j ≥ 0` changes local mass by `-1` instead of `+1`
    (net drop of `2` relative to the `+1` slope). -/
theorem drop_two_at_positive_cell {c₀ : Int → Int} {j : Int} (hj : 0 ≤ j) (hpos : 1 ≤ c₀ j) :
    iabs (c₀ j + shiftDelta (-j - 2) j) - iabs (c₀ j + shiftDelta (-j - 1) j) = -1 := by
  simp only [shiftDelta, iabs]
  split <;> split <;> omega

/-! ### Exact dyadic replay of the tilted example and full all-`k` formula -/

inductive Gen where
  | z | Z | t | T
  deriving DecidableEq

/-- `w_Tilt` in the fixed frame (`yXyyyXyXyyXyXyyXyXyxYYxYYxYxYYxYxYYYxx`), inverted so `t`-exp = -1:
    `XXyyyXyXyyXyXyyXyyXYxYxYYxYxYYxYxYYYxY`. -/
def wTilt : List Gen :=
  [.Z, .Z, .t, .t, .t, .Z, .t, .Z, .t, .t, .Z, .t, .Z, .t, .t, .Z, .t, .t,
   .Z, .T, .z, .T, .z, .T, .T, .z, .T, .z, .T, .T, .z, .T, .z, .T, .T, .T, .z, .T]

/-- Exact dyadic rational `num / 2^shift`, normalized by removing trailing factors of 2. -/
structure Dyadic where
  num : Int
  shift : Nat
  deriving DecidableEq

def Dyadic.norm (n : Int) : Nat → Dyadic
  | 0 => ⟨n, 0⟩
  | s + 1 =>
    if n == 0 then ⟨0, 0⟩
    else if n % 2 == 0 then Dyadic.norm (n / 2) s
    else ⟨n, s + 1⟩

def Dyadic.ofInt (n : Int) : Dyadic := ⟨n, 0⟩

def Dyadic.addInt (u : Dyadic) (d : Int) : Dyadic :=
  Dyadic.norm (u.num + d * ((2 : Int) ^ u.shift)) u.shift

def Dyadic.half (u : Dyadic) : Dyadic :=
  Dyadic.norm u.num (u.shift + 1)

def Dyadic.dbl (u : Dyadic) : Dyadic :=
  if u.shift == 0 then ⟨u.num * 2, 0⟩
  else Dyadic.norm u.num (u.shift - 1)

def stepD (u : Dyadic) : Gen → Dyadic
  | .z => u.addInt 1
  | .Z => u.addInt (-1)
  | .t => u.half
  | .T => u.dbl

def actWordD (w : List Gen) (u : Dyadic) : Dyadic :=
  w.foldl stepD u

def collectFlowsD : List Gen → Dyadic → List (Dyadic × Int)
  | [], _ => []
  | g :: gs, u =>
    let u' := stepD u g
    match g with
    | .t => (u, 1) :: collectFlowsD gs u'
    | .T => (u', -1) :: collectFlowsD gs u'
    | _ => collectFlowsD gs u'

def flowSumD (edges : List (Dyadic × Int)) (u : Dyadic) : Int :=
  (edges.filter (fun p => p.1 == u)).foldl (fun acc p => acc + p.2) 0

theorem wTilt_fixed_point : actWordD wTilt (Dyadic.ofInt 2050) = Dyadic.ofInt 2050 := by
  decide

theorem wTilt_even_flow_at_pts :
    let edges := collectFlowsD wTilt (Dyadic.ofInt 2050)
    flowSumD edges (Dyadic.ofInt 256) = -1 ∧
    flowSumD edges (Dyadic.ofInt 2048) = 1 ∧
    flowSumD edges (Dyadic.ofInt 2050) = -1 := by
  decide

theorem wTilt_all_even_edges_zero_elsewhere :
    let edges := collectFlowsD wTilt (Dyadic.ofInt 2050)
    edges.all (fun p =>
      if p.1.shift == 0 ∧ p.1.num % 2 == 0 then
        p.1 == Dyadic.ofInt 256 || p.1 == Dyadic.ofInt 2048 || p.1 == Dyadic.ofInt 2050 ||
        flowSumD edges p.1 == 0
      else true) = true := by
  decide

/-- Exact `t`-edge flow of `wTilt` on `2ℤ` (`u = 2 * j`). -/
def fTiltEven (j : Int) : Int :=
  (if j = 128 then -1 else 0) + (if j = 1024 then 1 else 0) + (if j = 1025 then -1 else 0)

/-- Exact `c_{-1}` on `2ℤ` for the tilted example. -/
def cTiltEven (j : Int) : Int :=
  if (0 ≤ j ∧ j ≤ 127) ∨ j = 1024 then 1 else 0

theorem cTiltEven_boundary (j : Int) :
    boundaryT cTiltEven j = fTiltEven j + (if j = 0 then 1 else 0) := by
  simp only [boundaryT, cTiltEven, fTiltEven]
  split <;> split <;> omega

/-- Finite sum `∑_{i=0}^{len-1} g (lo + i)`. -/
def sumRange (g : Int → Int) (lo : Int) : Nat → Int
  | 0 => 0
  | n + 1 => g lo + sumRange g (lo + 1) n

theorem sumRange_add (g : Int → Int) (lo : Int) (m n : Nat) :
    sumRange g lo (m + n) = sumRange g lo m + sumRange g (lo + (m : Int)) n := by
  induction m generalizing lo with
  | zero => simp [sumRange]
  | succ m ih =>
    have h1 : lo + ((m + 1 : Nat) : Int) = (lo + 1) + (m : Int) := by omega
    have h2 : m + 1 + n = (m + n) + 1 := by omega
    rw [h2, sumRange, sumRange, ih (lo + 1), h1]
    omega

theorem sumRange_const_one (g : Int → Int) (lo : Int) (n : Nat)
    (h : ∀ i : Nat, i < n → g (lo + i) = 1) :
    sumRange g lo n = n := by
  induction n generalizing lo with
  | zero => simp [sumRange]
  | succ n ih =>
    have h0 : g lo = 1 := by simpa using h 0 (Nat.zero_lt_succ n)
    have hrest : ∀ i : Nat, i < n → g (lo + 1 + i) = 1 := by
      intro i hi
      have := h (i + 1) (Nat.succ_lt_succ hi)
      have hidx : lo + ((i + 1 : Nat) : Int) = lo + 1 + i := by omega
      rw [hidx] at this
      exact this
    rw [sumRange, h0, ih (lo + 1) hrest]
    omega

theorem sumRange_const_zero (g : Int → Int) (lo : Int) (n : Nat)
    (h : ∀ i : Nat, i < n → g (lo + i) = 0) :
    sumRange g lo n = 0 := by
  induction n generalizing lo with
  | zero => simp [sumRange]
  | succ n ih =>
    have h0 : g lo = 0 := by simpa using h 0 (Nat.zero_lt_succ n)
    have hrest : ∀ i : Nat, i < n → g (lo + 1 + i) = 0 := by
      intro i hi
      have := h (i + 1) (Nat.succ_lt_succ hi)
      have hidx : lo + ((i + 1 : Nat) : Int) = lo + 1 + i := by omega
      rw [hidx] at this
      exact this
    rw [sumRange, h0, ih (lo + 1) hrest]
    omega

def termTilt (k j : Int) : Int :=
  iabs (cTiltEven j + shiftDelta k j)

/-- Exact L1 mass of `c_k` on `2ℤ` for the tilted example, summed over `[lo, hi]` covering support. -/
def massEven (k : Int) : Int :=
  let lo := if 0 ≤ -(k + 1) then 0 else -(k + 1)
  let hi := if 1024 ≤ -(k + 2) then -(k + 2) else 1024
  sumRange (termTilt k) lo (hi - lo + 1).toNat

def closedEven (k : Int) : Int :=
  if -129 ≤ k then k + 130
  else if -1025 ≤ k then -k - 128
  else -k - 130

theorem massEven_eq_closedEven (k : Int) : massEven k = closedEven k := by
  dsimp only [massEven, closedEven]
  by_cases hk0 : 0 ≤ k
  · -- `k ≥ 0`: `lo = -(k+1)`, `hi = 1024`, split at `0, 128, 1024`.
    have hlo : (if (0 : Int) ≤ -(k + 1) then 0 else -(k + 1)) = -(k + 1) := by split <;> omega
    have hhi : (if (1024 : Int) ≤ -(k + 2) then -(k + 2) else 1024) = 1024 := by split <;> omega
    rw [hlo, hhi]
    have hlen : (1024 - -(k + 1) + 1).toNat = ((k + 1).toNat + 128 + 896) + 1 := by omega
    rw [hlen, sumRange_add, sumRange_add, sumRange_add]
    have s1 : sumRange (termTilt k) (-(k + 1)) (k + 1).toNat = (k + 1).toNat := by
      apply sumRange_const_one; intro i hi
      simp only [termTilt, cTiltEven, shiftDelta, iabs]
      split <;> split <;> omega
    have s2 : sumRange (termTilt k) (-(k + 1) + (k + 1).toNat) 128 = 128 := by
      have hz : -(k + 1) + ((k + 1).toNat : Int) = 0 := by omega
      rw [hz]; apply sumRange_const_one; intro i hi
      simp only [termTilt, cTiltEven, shiftDelta, iabs]
      split <;> split <;> omega
    have s3 : sumRange (termTilt k) (-(k + 1) + (((k + 1).toNat + 128 : Nat) : Int)) 896 = 0 := by
      have hz : -(k + 1) + (((k + 1).toNat + 128 : Nat) : Int) = 128 := by omega
      rw [hz]; apply sumRange_const_zero; intro i hi
      simp only [termTilt, cTiltEven, shiftDelta, iabs]
      split <;> split <;> omega
    have s4 : sumRange (termTilt k) (-(k + 1) + (((k + 1).toNat + 128 + 896 : Nat) : Int)) 1 = 1 := by
      have hz : -(k + 1) + (((k + 1).toNat + 128 + 896 : Nat) : Int) = 1024 := by omega
      rw [hz]; simp [sumRange, termTilt, cTiltEven, shiftDelta, iabs]; split <;> omega
    rw [s1, s2, s3, s4]; split <;> omega
  · have hk_neg1 : k ≤ -1 := by omega
    have hlo : (if (0 : Int) ≤ -(k + 1) then 0 else -(k + 1)) = 0 := by split <;> omega
    rw [hlo]
    by_cases hk129 : -129 ≤ k
    · -- `-129 ≤ k ≤ -1`
      have hhi : (if (1024 : Int) ≤ -(k + 2) then -(k + 2) else 1024) = 1024 := by split <;> omega
      rw [hhi]
      by_cases hk_eq_neg1 : k = -1
      · subst hk_eq_neg1
        have hlen : ((1024 : Int) - 0 + 1).toNat = (128 + 896) + 1 := by decide
        rw [hlen, sumRange_add, sumRange_add]
        have s1 : sumRange (termTilt (-1)) 0 128 = 128 := by
          apply sumRange_const_one; intro i hi
          simp only [termTilt, cTiltEven, shiftDelta, iabs]; split <;> omega
        have s2 : sumRange (termTilt (-1)) (0 + ((128 : Nat) : Int)) 896 = 0 := by
          apply sumRange_const_zero; intro i hi
          simp only [termTilt, cTiltEven, shiftDelta, iabs]; split <;> omega
        have s3 : sumRange (termTilt (-1)) (0 + ((128 + 896 : Nat) : Int)) 1 = 1 := by
          simp [sumRange, termTilt, cTiltEven, shiftDelta, iabs]
        rw [s1, s2, s3]; decide
      · have hk_le2 : k ≤ -2 := by omega
        have hlen : ((1024 : Int) - 0 + 1).toNat = ((-k - 1).toNat + (k + 129).toNat + 896) + 1 := by omega
        rw [hlen, sumRange_add, sumRange_add, sumRange_add]
        have s1 : sumRange (termTilt k) 0 (-k - 1).toNat = 0 := by
          apply sumRange_const_zero; intro i hi
          simp only [termTilt, cTiltEven, shiftDelta, iabs]
          split <;> split <;> omega
        have s2 : sumRange (termTilt k) (0 + ((-k - 1).toNat : Int)) (k + 129).toNat = (k + 129).toNat := by
          apply sumRange_const_one; intro i hi
          simp only [termTilt, cTiltEven, shiftDelta, iabs]
          split <;> split <;> omega
        have s3 : sumRange (termTilt k) (0 + (((-k - 1).toNat + (k + 129).toNat : Nat) : Int)) 896 = 0 := by
          have hz : (0 : Int) + (((-k - 1).toNat + (k + 129).toNat : Nat) : Int) = 128 := by omega
          rw [hz]; apply sumRange_const_zero; intro i hi
          simp only [termTilt, cTiltEven, shiftDelta, iabs]
          split <;> split <;> omega
        have s4 : sumRange (termTilt k) (0 + (((-k - 1).toNat + (k + 129).toNat + 896 : Nat) : Int)) 1 = 1 := by
          have hz : (0 : Int) + (((-k - 1).toNat + (k + 129).toNat + 896 : Nat) : Int) = 1024 := by omega
          rw [hz]; simp [sumRange, termTilt, cTiltEven, shiftDelta, iabs]; split <;> omega
        rw [s1, s2, s3, s4]; (repeat' split) <;> omega
    · by_cases hk1025 : -1025 ≤ k
      · -- `-1025 ≤ k ≤ -130`
        have hhi : (if (1024 : Int) ≤ -(k + 2) then -(k + 2) else 1024) = 1024 := by split <;> omega
        rw [hhi]
        have hlen : ((1024 : Int) - 0 + 1).toNat = (128 + (-k - 129).toNat + (k + 1025).toNat) + 1 := by omega
        rw [hlen, sumRange_add, sumRange_add, sumRange_add]
        have s1 : sumRange (termTilt k) 0 128 = 0 := by
          apply sumRange_const_zero; intro i hi
          simp only [termTilt, cTiltEven, shiftDelta, iabs]; split <;> split <;> omega
        have s2 : sumRange (termTilt k) (0 + ((128 : Nat) : Int)) (-k - 129).toNat = (-k - 129).toNat := by
          apply sumRange_const_one; intro i hi
          simp only [termTilt, cTiltEven, shiftDelta, iabs]; split <;> split <;> omega
        have s3 : sumRange (termTilt k) (0 + ((128 + (-k - 129).toNat : Nat) : Int)) (k + 1025).toNat = 0 := by
          apply sumRange_const_zero; intro i hi
          simp only [termTilt, cTiltEven, shiftDelta, iabs]; split <;> split <;> omega
        have s4 : sumRange (termTilt k) (0 + ((128 + (-k - 129).toNat + (k + 1025).toNat : Nat) : Int)) 1 = 1 := by
          have hz : (0 : Int) + ((128 + (-k - 129).toNat + (k + 1025).toNat : Nat) : Int) = 1024 := by omega
          rw [hz]; simp [sumRange, termTilt, cTiltEven, shiftDelta, iabs]; split <;> omega
        rw [s1, s2, s3, s4]; (repeat' split) <;> omega
      · -- `k ≤ -1026`
        have hhi : (if (1024 : Int) ≤ -(k + 2) then -(k + 2) else 1024) = -(k + 2) := by split <;> omega
        rw [hhi]
        have hlen : (-(k + 2) - 0 + 1).toNat = (128 + 896 + 1) + (-k - 1026).toNat := by omega
        rw [hlen, sumRange_add, sumRange_add, sumRange_add]
        have s1 : sumRange (termTilt k) 0 128 = 0 := by
          apply sumRange_const_zero; intro i hi
          simp only [termTilt, cTiltEven, shiftDelta, iabs]; split <;> split <;> omega
        have s2 : sumRange (termTilt k) (0 + ((128 : Nat) : Int)) 896 = 896 := by
          apply sumRange_const_one; intro i hi
          simp only [termTilt, cTiltEven, shiftDelta, iabs]; split <;> split <;> omega
        have s3 : sumRange (termTilt k) (0 + ((128 + 896 : Nat) : Int)) 1 = 0 := by
          simp [sumRange, termTilt, cTiltEven, shiftDelta, iabs]; split <;> omega
        have s4 : sumRange (termTilt k) (0 + ((128 + 896 + 1 : Nat) : Int)) (-k - 1026).toNat = (-k - 1026).toNat := by
          apply sumRange_const_one; intro i hi
          simp only [termTilt, cTiltEven, shiftDelta, iabs]; split <;> split <;> omega
        rw [s1, s2, s3, s4]; (repeat' split) <;> omega

/-- Total cell count `A(k)` for the tilted example (adding the invariant non-`2ℤ` mass `128`). -/
def ATilt (k : Int) : Int := massEven k + 128

theorem ATilt_formula (k : Int) :
    ATilt k = 129 + iabs (k + 129) - (if k ≤ -1026 then 2 else 0) := by
  unfold ATilt
  rw [massEven_eq_closedEven]
  unfold closedEven iabs
  (repeat' split) <;> omega

theorem ATilt_counterexample_neg1026 :
    ATilt (-1026) = 1024 ∧ 129 + iabs ((-1026 : Int) + 129) = 1026 := by
  rw [ATilt_formula]
  decide

theorem ATilt_minimum_all_k (k : Int) : 129 ≤ ATilt k ∧ ATilt (-129) = 129 := by
  rw [ATilt_formula, ATilt_formula]
  simp only [iabs]
  repeat' split <;> omega

end FL22
