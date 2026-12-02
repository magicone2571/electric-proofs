import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise

/-!
# `T2.13` Core Soundness: Hypercube Snakes, Coils, Snakepits & GMP-Primitive Kernel Oracles

Defines `AdjacentQn`, `IsSnakeInQn`, `IsCoilInQn`, and `IsSnakepitInQn` over the `n`-dimensional
hypercube `Q_n` (`{0, …, 2^n - 1}` under bitwise single-bit XOR `u ^^^ (1 <<< b) = v`), proves
exact equivalence between `u ^^^ (1 <<< b)` and the pure GMP kernel-primitive bit-flip `flipPow (2^b) u`,
and proves full mathematical soundness of:
1. Chunked left-inverse oracle chains (`ValidChain` -> `IsSnakeInQn` / `IsCoilInQn`), and
2. Packed left-inverse component-forest verification (`validPackedPit8` -> `IsSnakepitInQn`).
-/

namespace Dec01.SnakeCore

/-! ## Section 1: Textbook Hypercube Definitions (`Q_n`) -/

/-- Two vertices `u, v < 2^n` are adjacent in the `n`-cube `Q_n` iff they differ in a single bit `b < n`. -/
def AdjacentQn (n u v : ℕ) : Prop :=
  ∃ b < n, u ^^^ (1 <<< b) = v

/-- An induced path (snake) in `Q_n`: all vertices distinct and `< 2^n`, consecutive vertices
adjacent in `Q_n`, and any two adjacent vertices occur at consecutive indices (`|i - j| = 1`). -/
structure IsSnakeInQn (n : ℕ) (vs : List ℕ) : Prop where
  len_ge_two : 2 ≤ vs.length
  nodup : vs.Nodup
  in_cube : ∀ u ∈ vs, u < 2 ^ n
  step_adj : ∀ (i : ℕ) (h : i + 1 < vs.length), AdjacentQn n (vs[i]) (vs[i + 1])
  chordless : ∀ (i j : ℕ) (hi : i < vs.length) (hj : j < vs.length),
    AdjacentQn n (vs[i]) (vs[j]) → i + 1 = j ∨ j + 1 = i

/-- An induced cycle (coil) in `Q_n`: `≥ 4` distinct vertices `< 2^n`, cyclically consecutive
vertices adjacent in `Q_n`, and any two adjacent vertices are cyclically consecutive. -/
structure IsCoilInQn (n : ℕ) (vs : List ℕ) : Prop where
  len_ge_four : 4 ≤ vs.length
  nodup : vs.Nodup
  in_cube : ∀ u ∈ vs, u < 2 ^ n
  cyc_adj : ∀ (i : ℕ) (hi : i < vs.length),
    AdjacentQn n (vs[i]) (vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega)))
  chordless : ∀ (i j : ℕ) (hi : i < vs.length) (hj : j < vs.length),
    AdjacentQn n (vs[i]) (vs[j]) →
      (i + 1) % vs.length = j ∨ (j + 1) % vs.length = i

/-- A `k`-component, `L`-edge snakepit (induced linear forest) in `Q_n`, represented as `k`
nonempty vertex-disjoint induced paths with zero hypercube edges between distinct components. -/
structure IsSnakepitInQn (n k L : ℕ) (comps : List (List ℕ)) : Prop where
  num_comps : comps.length = k
  nonempty_comps : ∀ P ∈ comps, P ≠ []
  edge_sum : comps.foldl (fun s P => s + (P.length - 1)) 0 = L
  nodup_all : comps.flatten.Nodup
  in_cube : ∀ u ∈ comps.flatten, u < 2 ^ n
  comp_step_adj : ∀ (c : ℕ) (hc : c < comps.length) (p : ℕ) (hp : p + 1 < (comps[c]).length),
    AdjacentQn n ((comps[c])[p]) ((comps[c])[p + 1])
  induced_linear_forest :
    ∀ (c1 p1 c2 p2 : ℕ) (hc1 : c1 < comps.length) (hp1 : p1 < (comps[c1]).length)
      (hc2 : c2 < comps.length) (hp2 : p2 < (comps[c2]).length),
      AdjacentQn n ((comps[c1])[p1]) ((comps[c2])[p2]) →
        c1 = c2 ∧ (p1 + 1 = p2 ∨ p2 + 1 = p1)

/-! ## Section 2: GMP Kernel-Primitive Bit Flip Equivalence (`flipPow (2^b) u = u ^^^ (1 <<< b)`) -/

def flipPow (p u : ℕ) : ℕ :=
  cond (Nat.beq ((u / p) % 2) 0) (u + p) (u - p)

theorem flipPow_two_pow_eq_xor (b u : ℕ) :
    flipPow (2 ^ b) u = u ^^^ (1 <<< b) := by
  induction b generalizing u with
  | zero =>
    unfold flipPow
    simp only [pow_zero, Nat.div_one, Nat.shiftLeft_zero]
    rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
    · have hb : Nat.beq (u % 2) 0 = true := Nat.beq_eq.mpr h0
      rw [hb]; dsimp [cond]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor]
      cases i with
      | zero =>
        have hu1 : (u + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, h0, hu1]
      | succ i =>
        have hdiv : (u + 1) / 2 = u / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv]
        simp
    · have hb : Nat.beq (u % 2) 0 = false := by
        cases h : Nat.beq (u % 2) 0
        · rfl
        · exfalso; have := Nat.beq_eq.mp h; omega
      rw [hb]; dsimp [cond]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor]
      cases i with
      | zero =>
        have hu1 : (u - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, h1, hu1]
      | succ i =>
        have hdiv : (u - 1) / 2 = u / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv]
        simp
  | succ b ih =>
    have hfp : flipPow (2 ^ (b + 1)) u = u % 2 + 2 * flipPow (2 ^ b) (u / 2) := by
      unfold flipPow
      have hdiv : u / 2 ^ (b + 1) = (u / 2) / 2 ^ b := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [hdiv]
      have hp : 2 ^ (b + 1) = 2 * 2 ^ b := pow_succ' 2 b
      cases hb : Nat.beq ((u / 2 / 2 ^ b) % 2) 0 <;> dsimp [cond]
      · have hgt : 2 ^ b ≤ u / 2 := by
          by_contra hlt
          have h0 : u / 2 / 2 ^ b = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt)
          rw [h0] at hb; simp at hb
        omega
      · omega
    rw [hfp, ih (u / 2)]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    have hsh : (1 : ℕ) <<< (b + 1) = 2 * (1 <<< b) := by
      simp [Nat.shiftLeft_eq, pow_succ']
    cases i with
    | zero =>
      rw [hsh]
      have hmod1 : (u % 2 + 2 * (u / 2 ^^^ 1 <<< b)) % 2 = u % 2 := by omega
      have hmod2 : (2 * (1 <<< b)) % 2 = 0 := by omega
      simp [Nat.testBit_zero, hmod1, hmod2]
    | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ, hsh]
      have hdiv1 : (u % 2 + 2 * (u / 2 ^^^ 1 <<< b)) / 2 = (u / 2 ^^^ 1 <<< b) := by omega
      have hdiv2 : (2 * (1 <<< b)) / 2 = 1 <<< b := by omega
      rw [hdiv1, Nat.testBit_succ, hdiv2, Nat.testBit_xor]

def powsAux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, p => p :: powsAux k (p * 2)

theorem powsAux_eq_map_range :
    ∀ (k s : ℕ), powsAux k (2 ^ s) = (List.range k).map (fun b => 2 ^ (s + b))
  | 0, _ => rfl
  | k + 1, s => by
    have hmul : 2 ^ s * 2 = 2 ^ (s + 1) := by rw [pow_succ]
    rw [powsAux, hmul, powsAux_eq_map_range k (s + 1), List.range_succ_eq_map]
    simp only [List.map_cons, Nat.add_zero, List.map_map]
    congr 2
    funext b
    have ha : s + 1 + b = s + (b + 1) := by omega
    dsimp [Function.comp]
    rw [ha]

def powsOf (n : ℕ) : List ℕ := powsAux n 1

theorem powsOf_eq_map_range (n : ℕ) :
    powsOf n = (List.range n).map (fun b => 2 ^ b) := by
  simpa [powsOf] using powsAux_eq_map_range n 0

def checkAdjFast (pows : List ℕ) (u v : ℕ) : Bool :=
  pows.any (fun p => Nat.beq (flipPow p u) v)

theorem adjacentQn_of_checkAdjFast {n u v : ℕ} (h : checkAdjFast (powsOf n) u v = true) :
    AdjacentQn n u v := by
  unfold checkAdjFast at h
  rw [powsOf_eq_map_range, List.any_map] at h
  obtain ⟨b, hb_mem, hb_eq⟩ := List.any_eq_true.mp h
  dsimp [Function.comp] at hb_eq
  refine ⟨b, List.mem_range.mp hb_mem, ?_⟩
  rw [← flipPow_two_pow_eq_xor]
  exact Nat.beq_eq.mp hb_eq

def checkConsecFast (pows : List ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => checkAdjFast pows u v && checkConsecFast pows (v :: rest)

theorem checkConsecFast_sound (n : ℕ) :
    ∀ (vs : List ℕ), checkConsecFast (powsOf n) vs = true →
      ∀ (i : ℕ) (hi : i + 1 < vs.length), AdjacentQn n (vs[i]) (vs[i + 1])
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | u :: v :: rest, h, 0, _ => by
    simp only [checkConsecFast, Bool.and_eq_true] at h
    exact adjacentQn_of_checkAdjFast h.1
  | u :: v :: rest, h, i + 1, hi => by
    simp only [checkConsecFast, Bool.and_eq_true] at h
    exact checkConsecFast_sound n (v :: rest) h.2 i (by simp at hi ⊢; omega)

/-! ## Section 3: Chunked Left-Inverse Oracle Chain (`ValidChain`) for Snakes and Coils -/

def unpackVerts : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, p =>
    let e := p % 65536
    cond (Nat.beq e 0) [] ((e - 1) :: unpackVerts k (p / 65536))

def searchPack : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | fuel + 1, p, u =>
    cond (Nat.beq p 0) none
      (let e := p % 268435456
       cond (Nat.beq (e % 16384) u) (some (e / 16384 - 1)) (searchPack fuel (p / 268435456) u))

def checkVertFast (lim : ℕ) (pows : List ℕ) (rel : ℕ → ℕ → Bool) (f : ℕ → Option ℕ) (u i : ℕ) : Bool :=
  Nat.blt u lim &&
  (match f u with | some k => Nat.beq k i | none => false) &&
  pows.all fun p =>
    match f (flipPow p u) with
    | none => true
    | some j => rel i j

def scanFast (lim : ℕ) (pows : List ℕ) (rel : ℕ → ℕ → Bool) (f : ℕ → Option ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, u :: rest => checkVertFast lim pows rel f u i && scanFast lim pows rel f (i + 1) rest

theorem scanFast_at {lim : ℕ} {pows : List ℕ} {rel : ℕ → ℕ → Bool} {f : ℕ → Option ℕ} :
    ∀ (s : ℕ) (c : List ℕ), scanFast lim pows rel f s c = true →
      ∀ (i : ℕ) (hi : i < c.length), checkVertFast lim pows rel f (c[i]) (s + i) = true
  | _, [], _, i, hi => by simp at hi
  | s, u :: rest, h, 0, _ => by
    simp only [scanFast, Bool.and_eq_true] at h
    simpa using h.1
  | s, u :: rest, h, i + 1, hi => by
    simp only [scanFast, Bool.and_eq_true] at h
    have ih := scanFast_at (s + 1) rest h.2 i (by simp at hi; omega)
    have ha : s + 1 + i = s + (i + 1) := by omega
    simpa [ha] using ih

def checkBoundaryFast (pows : List ℕ) (c : List ℕ) (nextHead? : Option ℕ) : Bool :=
  match c.getLast?, nextHead? with
  | some uLast, some vNext => checkAdjFast pows uLast vNext
  | _, _ => true

def checkChunkList (n : ℕ) (rel : ℕ → ℕ → Bool) (f : ℕ → Option ℕ)
    (offset : ℕ) (c : List ℕ) (nextHead? : Option ℕ) : Bool :=
  let pows := powsOf n
  let lim := 2 ^ n
  (!c.isEmpty) &&
  checkConsecFast pows c &&
  checkBoundaryFast pows c nextHead? &&
  scanFast lim pows rel f offset c

inductive ValidChain (n : ℕ) (rel : ℕ → ℕ → Bool) (f : ℕ → Option ℕ) : ℕ → List ℕ → Prop
  | nil (offset : ℕ) : ValidChain n rel f offset []
  | link (offset : ℕ) (c rest : List ℕ) :
      checkChunkList n rel f offset c rest.head? = true →
      ValidChain n rel f (offset + c.length) rest →
      ValidChain n rel f offset (c ++ rest)

theorem ValidChain.single {n : ℕ} {rel : ℕ → ℕ → Bool} {f : ℕ → Option ℕ}
    (offset : ℕ) (c : List ℕ) (h : checkChunkList n rel f offset c none = true) :
    ValidChain n rel f offset c := by
  simpa only [List.append_nil] using ValidChain.link offset c [] h (ValidChain.nil (offset + c.length))

theorem getLast?_eq_some_getElem :
    ∀ (c : List ℕ) (hc : 0 < c.length), c.getLast? = some (c[c.length - 1]' (by omega))
  | [], hc => by simp at hc
  | [_], _ => rfl
  | _ :: y :: zs, _ => by
    have ih := getLast?_eq_some_getElem (y :: zs) (by simp)
    simpa using ih

theorem head?_eq_some_getElem :
    ∀ (r : List ℕ) (hr : 0 < r.length), r.head? = some (r[0]' hr)
  | [], hr => by simp at hr
  | _ :: _, _ => rfl

theorem validChain_oracle_at {n : ℕ} {rel : ℕ → ℕ → Bool} {f : ℕ → Option ℕ} :
    ∀ {offset : ℕ} {vs : List ℕ}, ValidChain n rel f offset vs →
      ∀ (i : ℕ) (hi : i < vs.length),
        checkVertFast (2 ^ n) (powsOf n) rel f (vs[i]) (offset + i) = true
  | _, _, .nil _, i, hi => by simp at hi
  | offset, _, .link _ c rest hchunk hrest, i, hi => by
    simp only [checkChunkList, Bool.and_eq_true] at hchunk
    by_cases hic : i < c.length
    · rw [List.getElem_append_left hic]
      exact scanFast_at offset c hchunk.2 i hic
    · have hge : c.length ≤ i := Nat.le_of_not_lt hic
      have hir : i - c.length < rest.length := by simp at hi; omega
      rw [List.getElem_append_right hge]
      have ih := validChain_oracle_at hrest (i - c.length) hir
      have ha : offset + c.length + (i - c.length) = offset + i := by omega
      simpa [ha] using ih

theorem validChain_step_adj {n : ℕ} {rel : ℕ → ℕ → Bool} {f : ℕ → Option ℕ} :
    ∀ {offset : ℕ} {vs : List ℕ}, ValidChain n rel f offset vs →
      ∀ (i : ℕ) (hi : i + 1 < vs.length), AdjacentQn n (vs[i]) (vs[i + 1])
  | _, _, .nil _, i, hi => by simp at hi
  | offset, _, .link _ c rest hchunk hrest, i, hi => by
    simp only [checkChunkList, Bool.and_eq_true] at hchunk
    rcases hchunk with ⟨⟨⟨hne, hconsec⟩, hbnd⟩, _⟩
    have hc_pos : 0 < c.length := by
      cases c with
      | nil => simp at hne
      | cons _ _ => simp
    by_cases hlt : i + 1 < c.length
    · have hi_c : i < c.length := by omega
      rw [List.getElem_append_left hi_c, List.getElem_append_left hlt]
      exact checkConsecFast_sound n c hconsec i hlt
    · by_cases heq : i + 1 = c.length
      · have hi_c : i < c.length := by omega
        have hr_pos : 0 < rest.length := by simp at hi; omega
        rw [List.getElem_append_left hi_c, List.getElem_append_right (by omega : c.length ≤ i + 1)]
        have h1 : c[i] = c[c.length - 1] := by congr 1; omega
        have h2 : rest[i + 1 - c.length] = rest[0] := by congr 1; omega
        rw [h1, h2]
        unfold checkBoundaryFast at hbnd
        rw [getLast?_eq_some_getElem c hc_pos, head?_eq_some_getElem rest hr_pos] at hbnd
        exact adjacentQn_of_checkAdjFast hbnd
      · have hge : c.length ≤ i := by omega
        have hge1 : c.length ≤ i + 1 := by omega
        have hb1 : i + 1 - c.length < rest.length := by simp at hi; omega
        have hb2 : i - c.length + 1 < rest.length := by simp at hi; omega
        rw [List.getElem_append_right hge, List.getElem_append_right hge1]
        have ih := validChain_step_adj hrest (i - c.length) hb2
        have h2 : rest[i + 1 - c.length]'hb1 = rest[i - c.length + 1]'hb2 := by congr 1; omega
        rwa [h2]

theorem nodup_of_left_inv {vs : List ℕ} {f : ℕ → Option ℕ}
    (hinv : ∀ (i : ℕ) (hi : i < vs.length), f (vs[i]) = some i) : vs.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  simp only [List.get_eq_getElem] at heq
  have h1 := hinv i hi
  have h2 := hinv j hj
  rw [heq] at h1
  rw [h1] at h2
  injection h2 with hij
  exact Fin.ext hij

theorem blt_true_imp_lt {a b : ℕ} (h : Nat.blt a b = true) : a < b := by
  simpa [Nat.blt_eq] using h

theorem f_eq_some_of_match {opt : Option ℕ} {i : ℕ}
    (h : (match opt with | some k => Nat.beq k i | none => false) = true) :
    opt = some i := by
  cases opt with
  | none => contradiction
  | some k =>
    dsimp at h
    exact congrArg some (Nat.beq_eq.mp h)

def snakeRel (i j : ℕ) : Bool := Nat.beq (j + 1) i || Nat.beq (i + 1) j

theorem isSnakeInQn_of_validChain {n : ℕ} {f : ℕ → Option ℕ} {vs : List ℕ}
    (hlen : 2 ≤ vs.length) (hchain : ValidChain n snakeRel f 0 vs) : IsSnakeInQn n vs := by
  have horacle : ∀ (i : ℕ) (hi : i < vs.length),
      checkVertFast (2 ^ n) (powsOf n) snakeRel f (vs[i]) i = true := by
    intro i hi
    simpa using validChain_oracle_at hchain i hi
  have hinv : ∀ (i : ℕ) (hi : i < vs.length), f (vs[i]) = some i := by
    intro i hi
    have h := horacle i hi
    simp only [checkVertFast, Bool.and_eq_true] at h
    exact f_eq_some_of_match h.1.2
  refine ⟨hlen, nodup_of_left_inv hinv, ?_, validChain_step_adj hchain, ?_⟩
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have h := horacle i hi
    simp only [checkVertFast, Bool.and_eq_true] at h
    exact blt_true_imp_lt h.1.1
  · intro i j hi hj ⟨b, hb, hxor⟩
    have h := horacle i hi
    simp only [checkVertFast, Bool.and_eq_true] at h
    have h2b_mem : 2 ^ b ∈ powsOf n := by
      rw [powsOf_eq_map_range]
      exact List.mem_map_of_mem (List.mem_range.mpr hb)
    have hall := (List.all_eq_true.mp h.2) (2 ^ b) h2b_mem
    rw [flipPow_two_pow_eq_xor, hxor, hinv j hj] at hall
    simp only [snakeRel, Bool.or_eq_true, Nat.beq_eq] at hall
    rcases hall with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2

def coilRel (L i j : ℕ) : Bool := Nat.beq ((i + 1) % L) j || Nat.beq ((j + 1) % L) i

theorem isCoilInQn_of_validChain {n L : ℕ} {f : ℕ → Option ℕ} {vs : List ℕ}
    (hL : vs.length = L) (hlen : 4 ≤ L)
    (hchain : ValidChain n (coilRel L) f 0 vs)
    (hwrap : checkBoundaryFast (powsOf n) vs vs.head? = true) : IsCoilInQn n vs := by
  have horacle : ∀ (i : ℕ) (hi : i < vs.length),
      checkVertFast (2 ^ n) (powsOf n) (coilRel L) f (vs[i]) i = true := by
    intro i hi
    simpa using validChain_oracle_at hchain i hi
  have hinv : ∀ (i : ℕ) (hi : i < vs.length), f (vs[i]) = some i := by
    intro i hi
    have h := horacle i hi
    simp only [checkVertFast, Bool.and_eq_true] at h
    exact f_eq_some_of_match h.1.2
  refine ⟨by omega, nodup_of_left_inv hinv, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have h := horacle i hi
    simp only [checkVertFast, Bool.and_eq_true] at h
    exact blt_true_imp_lt h.1.1
  · intro i hi
    by_cases hlt : i + 1 < vs.length
    · have hmod : (i + 1) % vs.length = i + 1 := Nat.mod_eq_of_lt hlt
      simpa [hmod] using validChain_step_adj hchain i hlt
    · have hi_last : i = vs.length - 1 := by omega
      have hmod : (i + 1) % vs.length = 0 := by
        have heq : i + 1 = vs.length := by omega
        simp [heq]
      have hpos : 0 < vs.length := by omega
      have h1 : vs[i] = vs[vs.length - 1] := by simp [hi_last]
      have h2 : vs[(i + 1) % vs.length]'(Nat.mod_lt _ hpos) = vs[0]'hpos := by simp [hmod]
      rw [h1, h2]
      unfold checkBoundaryFast at hwrap
      rw [getLast?_eq_some_getElem vs hpos, head?_eq_some_getElem vs hpos] at hwrap
      exact adjacentQn_of_checkAdjFast hwrap
  · intro i j hi hj ⟨b, hb, hxor⟩
    have h := horacle i hi
    simp only [checkVertFast, Bool.and_eq_true] at h
    have h2b_mem : 2 ^ b ∈ powsOf n := by
      rw [powsOf_eq_map_range]
      exact List.mem_map_of_mem (List.mem_range.mpr hb)
    have hall := (List.all_eq_true.mp h.2) (2 ^ b) h2b_mem
    rw [flipPow_two_pow_eq_xor, hxor, hinv j hj] at hall
    simp only [coilRel, Bool.or_eq_true, Nat.beq_eq] at hall
    simpa [hL] using hall

/-! ## Section 4: Packed Snakepit Verifier (`validPackedPit8`) & Soundness -/

def checkPitVertFast (lim : ℕ) (pows : List ℕ) (f : ℕ → Option (ℕ × ℕ)) (u c p : ℕ) : Bool :=
  Nat.blt u lim &&
  (match f u with | some (c0, p0) => Nat.beq c0 c && Nat.beq p0 p | none => false) &&
  pows.all fun pw =>
    match f (flipPow pw u) with
    | none => true
    | some (c', p') => Nat.beq c c' && (Nat.beq (p + 1) p' || Nat.beq (p' + 1) p)

def scanPitCompFast (lim : ℕ) (pows : List ℕ) (f : ℕ → Option (ℕ × ℕ)) (c : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | u :: rest, p => checkPitVertFast lim pows f u c p && scanPitCompFast lim pows f c rest (p + 1)

def scanPitAllFast (lim : ℕ) (pows : List ℕ) (f : ℕ → Option (ℕ × ℕ)) : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | P :: rest, c => scanPitCompFast lim pows f c P 0 && scanPitAllFast lim pows f rest (c + 1)

theorem scanPitCompFast_at {lim : ℕ} {pows : List ℕ} {f : ℕ → Option (ℕ × ℕ)} {c : ℕ} :
    ∀ (P : List ℕ) (s : ℕ), scanPitCompFast lim pows f c P s = true →
      ∀ (p : ℕ) (hp : p < P.length), checkPitVertFast lim pows f (P[p]) c (s + p) = true
  | [], _, _, p, hp => by simp at hp
  | u :: rest, s, h, 0, _ => by
    simp only [scanPitCompFast, Bool.and_eq_true] at h
    simpa using h.1
  | u :: rest, s, h, p + 1, hp => by
    simp only [scanPitCompFast, Bool.and_eq_true] at h
    have ih := scanPitCompFast_at rest (s + 1) h.2 p (by simp at hp; omega)
    have ha : s + 1 + p = s + (p + 1) := by omega
    simpa [ha] using ih

theorem scanPitAllFast_at {lim : ℕ} {pows : List ℕ} {f : ℕ → Option (ℕ × ℕ)} :
    ∀ (comps : List (List ℕ)) (s : ℕ), scanPitAllFast lim pows f comps s = true →
      ∀ (c p : ℕ) (hc : c < comps.length) (hp : p < (comps[c]).length),
        checkPitVertFast lim pows f ((comps[c])[p]) (s + c) p = true
  | [], _, _, c, _, hc, _ => by simp at hc
  | P :: rest, s, h, 0, p, _, hp => by
    simp only [scanPitAllFast, Bool.and_eq_true] at h
    simpa using scanPitCompFast_at P 0 h.1 p hp
  | P :: rest, s, h, c + 1, p, hc, hp => by
    simp only [scanPitAllFast, Bool.and_eq_true] at h
    have ih := scanPitAllFast_at rest (s + 1) h.2 c p (by simp at hc; omega) hp
    have ha : s + 1 + c = s + (c + 1) := by omega
    simpa [ha] using ih

theorem flatten_nodup_of_oracle :
    ∀ (comps : List (List ℕ)) (s : ℕ) {f : ℕ → Option (ℕ × ℕ)},
      (∀ (c p : ℕ) (hc : c < comps.length) (hp : p < (comps[c]).length),
        f ((comps[c])[p]) = some (s + c, p)) →
      comps.flatten.Nodup
  | [], _, _, _ => List.nodup_nil
  | P :: rest, s, f, hinv => by
    rw [List.flatten_cons, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · apply nodup_of_left_inv (f := fun u => match f u with | some (_, p) => some p | none => none)
      intro p hp
      have h := hinv 0 p (by simp) hp
      simp at h
      simp [h]
    · apply flatten_nodup_of_oracle rest (s + 1)
      intro c p hc hp
      have h := hinv (c + 1) p (by simp; omega) hp
      have ha : s + 1 + c = s + (c + 1) := by omega
      simpa [ha] using h
    · intro u huP v hvRest heq
      subst heq
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem huP
      obtain ⟨Q, hQ, huQ⟩ := List.mem_flatten.mp hvRest
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hQ
      obtain ⟨q, hq, heq⟩ := List.getElem_of_mem huQ
      have h1 := hinv 0 p (by simp) hp
      have h2 := hinv (c + 1) q (by simp; omega) hq
      simp only [List.getElem_cons_zero, Nat.add_zero] at h1
      simp only [List.getElem_cons_succ] at h2
      rw [← heq, h2] at h1
      injection h1 with hpair
      injection hpair with hs _
      omega

theorem pair_eq_some_of_match {opt : Option (ℕ × ℕ)} {c p : ℕ}
    (h : (match opt with | some (c0, p0) => Nat.beq c0 c && Nat.beq p0 p | none => false) = true) :
    opt = some (c, p) := by
  cases opt with
  | none => contradiction
  | some kv =>
    rcases kv with ⟨c0, p0⟩
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, h.2]

def checkPitOracleFast (n k L : ℕ) (f : ℕ → Option (ℕ × ℕ)) (comps : List (List ℕ)) : Bool :=
  let pows := powsOf n
  let lim := 2 ^ n
  Nat.beq comps.length k &&
  (comps.all fun P => (!P.isEmpty) && checkConsecFast pows P) &&
  Nat.beq (comps.foldl (fun s P => s + (P.length - 1)) 0) L &&
  scanPitAllFast lim pows f comps 0

theorem isSnakepitInQn_of_checkPitOracleFast {n k L : ℕ} {f : ℕ → Option (ℕ × ℕ)} {comps : List (List ℕ)}
    (h : checkPitOracleFast n k L f comps = true) : IsSnakepitInQn n k L comps := by
  unfold checkPitOracleFast at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨hk, hcomps⟩, hsum⟩, hscan⟩
  have horacle : ∀ (c p : ℕ) (hc : c < comps.length) (hp : p < (comps[c]).length),
      checkPitVertFast (2 ^ n) (powsOf n) f ((comps[c])[p]) c p = true := by
    intro c p hc hp
    simpa using scanPitAllFast_at comps 0 hscan c p hc hp
  have hinv : ∀ (c p : ℕ) (hc : c < comps.length) (hp : p < (comps[c]).length),
      f ((comps[c])[p]) = some (0 + c, p) := by
    intro c p hc hp
    have hv := horacle c p hc hp
    simp only [checkPitVertFast, Bool.and_eq_true] at hv
    simpa using pair_eq_some_of_match hv.1.2
  refine ⟨hk, ?_, hsum, flatten_nodup_of_oracle comps 0 hinv, ?_, ?_, ?_⟩
  · intro P hP hnil
    have hp := (List.all_eq_true.mp hcomps) P hP
    simp [hnil] at hp
  · intro u hu
    obtain ⟨P, hP, huP⟩ := List.mem_flatten.mp hu
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hP
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem huP
    have hv := horacle c p hc hp
    simp only [checkPitVertFast, Bool.and_eq_true] at hv
    exact blt_true_imp_lt hv.1.1
  · intro c hc p hp
    have hP := (List.all_eq_true.mp hcomps) (comps[c]) (List.getElem_mem hc)
    simp only [Bool.and_eq_true] at hP
    exact checkConsecFast_sound n (comps[c]) hP.2 p hp
  · intro c1 p1 c2 p2 hc1 hp1 hc2 hp2 ⟨b, hb, hxor⟩
    have hv := horacle c1 p1 hc1 hp1
    simp only [checkPitVertFast, Bool.and_eq_true] at hv
    have h2b_mem : 2 ^ b ∈ powsOf n := by
      rw [powsOf_eq_map_range]
      exact List.mem_map_of_mem (List.mem_range.mpr hb)
    have hall := (List.all_eq_true.mp hv.2) (2 ^ b) h2b_mem
    have h2 := hinv c2 p2 hc2 hp2
    simp only [Nat.zero_add] at h2
    rw [flipPow_two_pow_eq_xor, hxor, h2] at hall
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hall
    exact hall

def searchPitPack : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | fuel + 1, pk, u =>
    cond (Nat.beq pk 0) none
      (let e := pk % 67108864
       let rest := e - 1
       cond (Nat.beq (rest % 512) u)
         (some ((rest / 512) % 256, rest / 131072))
         (searchPitPack fuel (pk / 67108864) u))

def pitOracle8 (b0 b1 b2 b3 b4 b5 b6 b7 u : ℕ) : Option (ℕ × ℕ) :=
  let pk :=
    cond (Nat.blt u 256)
      (cond (Nat.blt u 128) (cond (Nat.blt u 64) b0 b1) (cond (Nat.blt u 192) b2 b3))
      (cond (Nat.blt u 384) (cond (Nat.blt u 320) b4 b5) (cond (Nat.blt u 448) b6 b7))
  searchPitPack 32 pk u

def unpackCompsAux : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, cur => [cur.reverse]
  | fuel + 1, pk, cur =>
    let tok := pk % 1024
    cond (Nat.beq tok 0) [cur.reverse]
      (cond (Nat.beq tok 1023)
        (cur.reverse :: unpackCompsAux fuel (pk / 1024) [])
        (unpackCompsAux fuel (pk / 1024) ((tok - 1) :: cur)))

def unpackComps (fuel pk : ℕ) : List (List ℕ) :=
  cond (Nat.beq pk 0) [] (unpackCompsAux fuel pk [])

abbrev PackedPit8 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def validPackedPit8 (e : PackedPit8) : Bool :=
  let (n, k, oldL, newL, fuel, pk, b0, b1, b2, b3, b4, b5, b6, b7) := e
  Nat.blt oldL newL &&
  checkPitOracleFast n k newL (pitOracle8 b0 b1 b2 b3 b4 b5 b6 b7) (unpackComps fuel pk)

theorem validPackedPit8_sound {e : PackedPit8} (h : validPackedPit8 e = true) :
    let (n, k, oldL, newL, fuel, pk, _, _, _, _, _, _, _, _) := e
    oldL < newL ∧ IsSnakepitInQn n k newL (unpackComps fuel pk) := by
  rcases e with ⟨n, k, oldL, newL, fuel, pk, b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [validPackedPit8, Bool.and_eq_true] at h
  exact ⟨blt_true_imp_lt h.1, isSnakepitInQn_of_checkPitOracleFast h.2⟩

end Dec01.SnakeCore
