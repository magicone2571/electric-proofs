import Dec01.AK3FourMulFiniteChecks

/-!
# Finite Core Tables for `AK(4)` (`n = 4`) Three-`R` (`ℤ₄ * ℤ₅`, `|G_i| ≤ 1`) (`Dec01.AK4ZnFiniteChecks`)

Direct reduced-pair B-tree tables and balanced `O(N)` two-list deque cyclic-reduction proofs for
the `AK(4)` (`n = 4`) bounded-coat `(1, 1, 1)` core of the `(Ψ, Φ₂)`-minimal split-slide reduction
theorem in `ℤ₄ * ℤ₅` (`1,723` deduplicated pairs `P` × `42` reduced conjugates `F₃`, `okFinalZn4`).
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 200000

namespace Dec01.AK4ZnFiniteChecks

open Dec01.AK3FourMulFiniteChecks

def pushRevZ4K : List SylZ → List SylZ → (List SylZ → Bool) → Bool
  | [], acc, k => k acc
  | s :: ks, [], k => pushRevZ4K ks [s] k
  | .x a :: ks, .y b :: t, k => pushRevZ4K ks (.x a :: .y b :: t) k
  | .y a :: ks, .x b :: t, k => pushRevZ4K ks (.y a :: .x b :: t) k
  | .x .x1 :: ks, .x .x1 :: t, k => pushRevZ4K ks (.x .x2 :: t) k
  | .x .x1 :: ks, .x .x2 :: t, k => pushRevZ4K ks (.x .x3 :: t) k
  | .x .x1 :: ks, .x .x3 :: t, k => pushRevZ4K ks t k
  | .x .x2 :: ks, .x .x1 :: t, k => pushRevZ4K ks (.x .x3 :: t) k
  | .x .x2 :: ks, .x .x2 :: t, k => pushRevZ4K ks t k
  | .x .x2 :: ks, .x .x3 :: t, k => pushRevZ4K ks (.x .x1 :: t) k
  | .x .x3 :: ks, .x .x1 :: t, k => pushRevZ4K ks t k
  | .x .x3 :: ks, .x .x2 :: t, k => pushRevZ4K ks (.x .x1 :: t) k
  | .x .x3 :: ks, .x .x3 :: t, k => pushRevZ4K ks (.x .x2 :: t) k
  | .y .y1 :: ks, .y .y1 :: t, k => pushRevZ4K ks (.y .y2 :: t) k
  | .y .y1 :: ks, .y .y2 :: t, k => pushRevZ4K ks (.y .y3 :: t) k
  | .y .y1 :: ks, .y .y3 :: t, k => pushRevZ4K ks (.y .y4 :: t) k
  | .y .y1 :: ks, .y .y4 :: t, k => pushRevZ4K ks t k
  | .y .y2 :: ks, .y .y1 :: t, k => pushRevZ4K ks (.y .y3 :: t) k
  | .y .y2 :: ks, .y .y2 :: t, k => pushRevZ4K ks (.y .y4 :: t) k
  | .y .y2 :: ks, .y .y3 :: t, k => pushRevZ4K ks t k
  | .y .y2 :: ks, .y .y4 :: t, k => pushRevZ4K ks (.y .y1 :: t) k
  | .y .y3 :: ks, .y .y1 :: t, k => pushRevZ4K ks (.y .y4 :: t) k
  | .y .y3 :: ks, .y .y2 :: t, k => pushRevZ4K ks t k
  | .y .y3 :: ks, .y .y3 :: t, k => pushRevZ4K ks (.y .y1 :: t) k
  | .y .y3 :: ks, .y .y4 :: t, k => pushRevZ4K ks (.y .y2 :: t) k
  | .y .y4 :: ks, .y .y1 :: t, k => pushRevZ4K ks t k
  | .y .y4 :: ks, .y .y2 :: t, k => pushRevZ4K ks (.y .y1 :: t) k
  | .y .y4 :: ks, .y .y3 :: t, k => pushRevZ4K ks (.y .y2 :: t) k
  | .y .y4 :: ks, .y .y4 :: t, k => pushRevZ4K ks (.y .y3 :: t) k

theorem pushRevZ4K_eq (k : List SylZ → Bool) :
    ∀ (ks acc : List SylZ), pushRevZ4K ks acc k = k (pushRevZ 4 ks acc)
  | [], _ => rfl
  | s :: ks, [] => pushRevZ4K_eq k ks [s]
  | .x a :: ks, .y b :: t => pushRevZ4K_eq k ks (.x a :: .y b :: t)
  | .y a :: ks, .x b :: t => pushRevZ4K_eq k ks (.y a :: .x b :: t)
  | .x a :: ks, .x b :: t => by cases a <;> cases b <;> exact pushRevZ4K_eq k ks _
  | .y a :: ks, .y b :: t => by cases a <;> cases b <;> exact pushRevZ4K_eq k ks _

def stepCycZ4 (s₁ s₂ : SylZ) (tl : List SylZ) (k : List SylZ → Bool)
    (recFuel : List SylZ → (List SylZ → Bool) → Bool) : SylZ → SylZ → Bool
  | .x _, .y _ => k (s₁ :: s₂ :: tl)
  | .y _, .x _ => k (s₁ :: s₂ :: tl)
  | .x .x1, .x .x1 => strictInitZ s₂ tl [.x .x2] (fun mid => recFuel mid k)
  | .x .x1, .x .x2 => strictInitZ s₂ tl [.x .x3] (fun mid => recFuel mid k)
  | .x .x1, .x .x3 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .x .x2, .x .x1 => strictInitZ s₂ tl [.x .x3] (fun mid => recFuel mid k)
  | .x .x2, .x .x2 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .x .x2, .x .x3 => strictInitZ s₂ tl [.x .x1] (fun mid => recFuel mid k)
  | .x .x3, .x .x1 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .x .x3, .x .x2 => strictInitZ s₂ tl [.x .x1] (fun mid => recFuel mid k)
  | .x .x3, .x .x3 => strictInitZ s₂ tl [.x .x2] (fun mid => recFuel mid k)
  | .y .y1, .y .y1 => strictInitZ s₂ tl [.y .y2] (fun mid => recFuel mid k)
  | .y .y1, .y .y2 => strictInitZ s₂ tl [.y .y3] (fun mid => recFuel mid k)
  | .y .y1, .y .y3 => strictInitZ s₂ tl [.y .y4] (fun mid => recFuel mid k)
  | .y .y1, .y .y4 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .y .y2, .y .y1 => strictInitZ s₂ tl [.y .y3] (fun mid => recFuel mid k)
  | .y .y2, .y .y2 => strictInitZ s₂ tl [.y .y4] (fun mid => recFuel mid k)
  | .y .y2, .y .y3 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .y .y2, .y .y4 => strictInitZ s₂ tl [.y .y1] (fun mid => recFuel mid k)
  | .y .y3, .y .y1 => strictInitZ s₂ tl [.y .y4] (fun mid => recFuel mid k)
  | .y .y3, .y .y2 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .y .y3, .y .y3 => strictInitZ s₂ tl [.y .y1] (fun mid => recFuel mid k)
  | .y .y3, .y .y4 => strictInitZ s₂ tl [.y .y2] (fun mid => recFuel mid k)
  | .y .y4, .y .y1 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .y .y4, .y .y2 => strictInitZ s₂ tl [.y .y1] (fun mid => recFuel mid k)
  | .y .y4, .y .y3 => strictInitZ s₂ tl [.y .y2] (fun mid => recFuel mid k)
  | .y .y4, .y .y4 => strictInitZ s₂ tl [.y .y3] (fun mid => recFuel mid k)

def cycRedZ4AuxK : Nat → List SylZ → (List SylZ → Bool) → Bool
  | 0, L, k => k L
  | Nat.succ _, [], k => k []
  | Nat.succ _, [s], k => k [s]
  | Nat.succ fuel, s₁ :: s₂ :: tl, k =>
      stepCycZ4 s₁ s₂ tl k (cycRedZ4AuxK fuel) (lastElem s₂ tl) s₁

theorem cycRedZ4AuxK_eq (k : List SylZ → Bool) :
    ∀ (fuel : Nat) (L : List SylZ), cycRedZ4AuxK fuel L k = k (cycRedZAux 4 fuel L)
  | 0, _ => rfl
  | Nat.succ _, [] => rfl
  | Nat.succ _, [_] => rfl
  | Nat.succ fuel, s₁ :: s₂ :: tl => by
      unfold cycRedZ4AuxK
      simp only [cycRedZAux, cycStepZ]
      cases lastElem s₂ tl with
      | x va =>
          cases s₁ with
          | y _ => rfl
          | x vb =>
              cases va <;> cases vb <;> dsimp only [stepCycZ4, fuseZn, fuseZ4, fuseX4] <;>
                (rw [strictInitZ_eq]; exact cycRedZ4AuxK_eq k fuel _)
      | y va =>
          cases s₁ with
          | x _ => rfl
          | y vb =>
              cases va <;> cases vb <;> dsimp only [stepCycZ4, fuseZn, fuseZ4, fuseY4] <;>
                (rw [strictInitZ_eq]; exact cycRedZ4AuxK_eq k fuel _)

def stepDequeZ4 (f : SylZ) (fs : List SylZ) (b : SylZ) (bs : List SylZ)
    (k : List SylZ → Bool)
    (recDeque : List SylZ → List SylZ → (List SylZ → Bool) → Bool)
    (recFallback : List SylZ → (List SylZ → Bool) → Bool) : SylZ → SylZ → Bool
  | .x _, .y _ => reassembleZ (f :: fs) (b :: bs) k
  | .y _, .x _ => reassembleZ (f :: fs) (b :: bs) k
  | .x .x1, .x .x1 => reassembleZ (.x .x2 :: fs) bs (fun mid => recFallback mid k)
  | .x .x1, .x .x2 => reassembleZ (.x .x3 :: fs) bs (fun mid => recFallback mid k)
  | .x .x1, .x .x3 => recDeque fs bs k
  | .x .x2, .x .x1 => reassembleZ (.x .x3 :: fs) bs (fun mid => recFallback mid k)
  | .x .x2, .x .x2 => recDeque fs bs k
  | .x .x2, .x .x3 => reassembleZ (.x .x1 :: fs) bs (fun mid => recFallback mid k)
  | .x .x3, .x .x1 => recDeque fs bs k
  | .x .x3, .x .x2 => reassembleZ (.x .x1 :: fs) bs (fun mid => recFallback mid k)
  | .x .x3, .x .x3 => reassembleZ (.x .x2 :: fs) bs (fun mid => recFallback mid k)
  | .y .y1, .y .y1 => reassembleZ (.y .y2 :: fs) bs (fun mid => recFallback mid k)
  | .y .y1, .y .y2 => reassembleZ (.y .y3 :: fs) bs (fun mid => recFallback mid k)
  | .y .y1, .y .y3 => reassembleZ (.y .y4 :: fs) bs (fun mid => recFallback mid k)
  | .y .y1, .y .y4 => recDeque fs bs k
  | .y .y2, .y .y1 => reassembleZ (.y .y3 :: fs) bs (fun mid => recFallback mid k)
  | .y .y2, .y .y2 => reassembleZ (.y .y4 :: fs) bs (fun mid => recFallback mid k)
  | .y .y2, .y .y3 => recDeque fs bs k
  | .y .y2, .y .y4 => reassembleZ (.y .y1 :: fs) bs (fun mid => recFallback mid k)
  | .y .y3, .y .y1 => reassembleZ (.y .y4 :: fs) bs (fun mid => recFallback mid k)
  | .y .y3, .y .y2 => recDeque fs bs k
  | .y .y3, .y .y3 => reassembleZ (.y .y1 :: fs) bs (fun mid => recFallback mid k)
  | .y .y3, .y .y4 => reassembleZ (.y .y2 :: fs) bs (fun mid => recFallback mid k)
  | .y .y4, .y .y1 => recDeque fs bs k
  | .y .y4, .y .y2 => reassembleZ (.y .y1 :: fs) bs (fun mid => recFallback mid k)
  | .y .y4, .y .y3 => reassembleZ (.y .y2 :: fs) bs (fun mid => recFallback mid k)
  | .y .y4, .y .y4 => reassembleZ (.y .y3 :: fs) bs (fun mid => recFallback mid k)

def cycRedDequeZ4Aux : Nat → List SylZ → List SylZ → (List SylZ → Bool) → Bool
  | 0, front, back, k => reassembleZ front back k
  | Nat.succ _, [], back, k => k back
  | Nat.succ _, front, [], k => k front
  | Nat.succ fuel, f :: fs, b :: bs, k =>
      stepDequeZ4 f fs b bs k (cycRedDequeZ4Aux fuel) (cycRedZ4AuxK fuel) b f

theorem cycRedDequeZ4Aux_eq (k : List SylZ → Bool) :
    ∀ (fuel : Nat) (front back : List SylZ),
      front.length ≤ back.length →
      back.length ≤ Nat.succ front.length →
      cycRedDequeZ4Aux fuel front back k = k (cycRedZAux 4 fuel (front ++ back.reverse))
  | 0, front, back, _, _ => reassembleZ_eq front back k
  | Nat.succ _, [], back, _, h2 => by
      rcases back with _ | ⟨b₁, _ | ⟨b₂, bs⟩⟩
      · rfl
      · rfl
      · simp at h2
  | Nat.succ _, _ :: _, [], h1, _ => by simp at h1
  | Nat.succ fuel, f :: fs, b :: bs, h1, h2 => by
      have h1' : fs.length ≤ bs.length := by simp at h1; omega
      have h2' : bs.length ≤ Nat.succ fs.length := by simp at h2; omega
      obtain ⟨y, tl, hcat, hinit, hlast⟩ := cons_snoc_init_last b (fs ++ bs.reverse)
      have hword : (f :: fs) ++ (b :: bs).reverse = f :: y :: tl := by
        simp only [List.cons_append, List.reverse_cons, ← List.append_assoc, hcat]
      rw [hword]
      unfold cycRedDequeZ4Aux
      simp only [cycRedZAux, cycStepZ, hlast, hinit]
      cases b with
      | x va =>
          cases f with
          | y _ => dsimp only [stepDequeZ4, fuseZn, fuseZ4]; rw [reassembleZ_eq, hword]
          | x vb =>
              cases va <;> cases vb <;> dsimp only [stepDequeZ4, fuseZn, fuseZ4, fuseX4] <;>
                first
                | exact cycRedDequeZ4Aux_eq k fuel fs bs h1' h2'
                | (rw [reassembleZ_eq, cycRedZ4AuxK_eq]; rfl)
      | y va =>
          cases f with
          | x _ => dsimp only [stepDequeZ4, fuseZn, fuseZ4]; rw [reassembleZ_eq, hword]
          | y vb =>
              cases va <;> cases vb <;> dsimp only [stepDequeZ4, fuseZn, fuseZ4, fuseY4] <;>
                first
                | exact cycRedDequeZ4Aux_eq k fuel fs bs h1' h2'
                | (rw [reassembleZ_eq, cycRedZ4AuxK_eq]; rfl)

def cycRedDequeZ4 (fuel : Nat) (pm : List SylZ) (k : List SylZ → Bool) : Bool :=
  splitHalfZ (div2 (lenZ pm)) pm [] (fun front back => cycRedDequeZ4Aux fuel front back k)

theorem cycRedDequeZ4_eq (fuel : Nat) (pm : List SylZ) (k : List SylZ → Bool) :
    cycRedDequeZ4 fuel pm k = k (cycRedZAux 4 fuel pm) := by
  unfold cycRedDequeZ4
  rw [lenZ_eq]
  have hb := div2_bounds pm.length
  obtain ⟨front, back, hsp, happ, hfl, hbl⟩ :=
    splitHalfZ_spec (fun f b => cycRedDequeZ4Aux fuel f b k) (div2 pm.length) pm [] (by omega)
  simp only [List.length_nil, Nat.zero_add] at hfl
  rw [hsp, cycRedDequeZ4Aux_eq k fuel front back (by omega) (by omega), happ]
  rfl

def checkKRotFastZ4 (okFn : List SylZ → Bool) (ms : List (List SylZ)) (Kr : List SylZ) : Bool :=
  strictRevZ Kr [] (fun kr_rev =>
    allList (fun M => pushRevZ4K kr_rev M (fun pm => cycRedDequeZ4 32 pm okFn)) ms)

theorem checkKRotFastZ4_sound {okFn : List SylZ → Bool} {ms : List (List SylZ)}
    {Kr M : List SylZ}
    (hFast : checkKRotFastZ4 okFn ms Kr = true)
    (hMem : M ∈ ms)
    (hM_red : redZFast 4 M = M)
    (hLen : Kr.length + M.length ≤ 32) :
    okFn (cycRedZFast 4 (redZFast 4 (Kr ++ M))) = true := by
  unfold checkKRotFastZ4 at hFast
  rw [strictRevZ_eq, List.append_nil] at hFast
  have h1 : pushRevZ4K Kr.reverse M (fun pm => cycRedDequeZ4 32 pm okFn) = true :=
    allList_mem (fun X => pushRevZ4K Kr.reverse X (fun pm => cycRedDequeZ4 32 pm okFn)) hFast hMem
  rw [pushRevZ4K_eq, cycRedDequeZ4_eq] at h1
  have hpush : redZFast 4 (Kr ++ M) = pushRevZ 4 Kr.reverse M := by
    rw [redZFast_append, hM_red]
  have hplen : (pushRevZ 4 Kr.reverse M).length ≤ 32 := by
    have hp := pushRevZ_len_le 4 Kr.reverse M
    rw [List.length_reverse] at hp
    omega
  rw [hpush, ← cycRedZAux_eq_cycRedZFast 4 32 _ hplen]
  exact h1

def strictRedConjZ4 (G U : List SylZ) (k : List SylZ → Bool) : Bool :=
  strictRevZ G [] (fun r1 =>
    strictRevZ U r1 (fun r2 =>
      strictRevZ (revInvZ 4 G) r2 (fun r3 =>
        pushRevZ4K r3 [] k)))

theorem strictRedConjZ4_eq (G U : List SylZ) (k : List SylZ → Bool) :
    strictRedConjZ4 G U k = k (redZFast 4 (G ++ U ++ revInvZ 4 G)) := by
  unfold strictRedConjZ4
  rw [strictRevZ_eq, List.append_nil, strictRevZ_eq, strictRevZ_eq, pushRevZ4K_eq]
  have hrev : (revInvZ 4 G).reverse ++ (U.reverse ++ G.reverse) = (G ++ U ++ revInvZ 4 G).reverse := by
    simp [List.append_assoc]
  rw [hrev, ← redZFast_eq_pushRevZ3]

def zn4_pairInTree (t : BTree (List SylZ)) (xs ys : List (List SylZ)) : Bool :=
  allList (fun A => allList (fun B =>
    strictRevZ A [] (fun revA =>
      pushRevZ4K revA B (fun P =>
        memBTree ltWordZ eqWordZ P t))) ys) xs

theorem zn4_pair_sound {okFn okFnFast : List SylZ → Bool}
    (hokEq : ∀ L, okFnFast L = okFn L)
    (ms : List (List SylZ))
    {t : BTree (List SylZ)} {xs ys : List (List SylZ)}
    (hTree : allBTree (fun P => andBool (Nat.ble (lenZ P) 16) (checkKRotFastZ4 okFnFast ms P)) t = true)
    (hPair : zn4_pairInTree t xs ys = true)
    (hysProps : allList (fun Y => andBool (eqWordZ (redZFast 4 Y) Y) (Nat.ble (lenZ Y) 8)) ys = true)
    (hmsProps : allList (fun M => andBool (eqWordZ (redZFast 4 M) M) (Nat.ble (lenZ M) 8)) ms = true)
    {A B M : List SylZ}
    (hA : A ∈ xs) (hB : B ∈ ys) (hM : M ∈ ms) :
    okFn (cycRedZFast 4 (redZFast 4 (redZFast 4 (A ++ B) ++ M))) = true := by
  have hPA := allList_mem _ hPair hA
  have hPB := allList_mem _ hPA hB
  rw [strictRevZ_eq, List.append_nil, pushRevZ4K_eq] at hPB
  have hBProps := allList_mem _ hysProps hB
  rw [andBool_eq_and] at hBProps
  have hBRed : redZFast 4 B = B := eqWordZ_sound _ _ (and_left_true hBProps)
  have hAB : pushRevZ 4 A.reverse B = redZFast 4 (A ++ B) := by
    rw [redZFast_append, hBRed]
  rw [hAB] at hPB
  have hChkP := memBTree_sound eqWordZ_sound hPB hTree
  rw [andBool_eq_and, lenZ_eq] at hChkP
  have hPLen : (redZFast 4 (A ++ B)).length ≤ 16 := Nat.ble_eq.mp (and_left_true hChkP)
  have hKRot : checkKRotFastZ4 okFnFast ms (redZFast 4 (A ++ B)) = true := and_right_true hChkP
  have hMProps := allList_mem _ hmsProps hM
  rw [andBool_eq_and, lenZ_eq] at hMProps
  have hMRed : redZFast 4 M = M := eqWordZ_sound _ _ (and_left_true hMProps)
  have hMLen : M.length ≤ 8 := Nat.ble_eq.mp (and_right_true hMProps)
  rw [← hokEq]
  exact checkKRotFastZ4_sound hKRot hM hMRed (by omega)

def zn4_ms1 : List (List SylZ) := [
  [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4],
  [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1],
  [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1],
  [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4],
  [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4],
  [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1],
  [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3],
  [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1],
  [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1],
  [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3],
  [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3],
  [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1],
  [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2],
  [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2],
  [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2],
  [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1],
  [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3],
  [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3],
  [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1],
  [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1],
  [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3],
  [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2],
  [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2],
  [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2],
  [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3],
  [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3],
  [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3],
  [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2],
  [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4],
  [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4],
  [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2],
  [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2],
  [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4],
  [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1],
  [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3],
  [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3],
  [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1],
  [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1],
  [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3],
  [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2],
  [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2],
  [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
]

private theorem zn4_ms1_props_hold : HoldTrue (allList (fun A => andBool (eqWordZ (redZFast 4 A) A) (Nat.ble (lenZ A) 8)) zn4_ms1) := .mk rfl

def zn4_checkP (P : List SylZ) : Bool :=
  andBool (Nat.ble (lenZ P) 16) (checkKRotFastZ4 okFinalZn4Fast zn4_ms1 P)

def zn4_sub_0 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y3]
    (.node []
      .leaf
      (.node [.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_1 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y3]
    (.node [.x .x2,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1]
      .leaf
      (.node [.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x2]
      (.node [.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_2 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x2]
    (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_3 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3]
    (.node [.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3]
      (.node [.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_4 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y2]
    (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y2]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_5 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4]
    (.node [.y .y3,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4]
      (.node [.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_6 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4]
    (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y3]
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_7 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1]
    (.node [.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3]
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_8 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3]
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x3]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_9 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x2]
    (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x1]
      .leaf
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x2]
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_10 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x3]
    (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x3]
      .leaf
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1]
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_11 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4]
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y2]
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_12 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
    (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_13 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y4]
    (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y3]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y4]
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_14 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4]
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_15 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
    (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y1]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_16 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4]
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_17 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1]
    (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_18 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
    (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_19 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3]
    (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3]
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_20 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
    (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_21 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
    (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_22 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
    (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_23 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
    (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_24 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
    (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_25 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
    (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
      .leaf
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_26 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
    (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_27 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
    (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
      .leaf
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_28 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
    (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_29 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
    (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
      .leaf
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_30 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
    (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_31 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
      .leaf
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_32 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
    (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_33 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
    (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_34 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
    (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_35 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
    (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_36 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
    (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_37 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_38 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
    (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_39 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
    (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_40 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
    (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_41 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
    (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_42 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
    (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_43 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
    (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_44 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
    (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_45 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
    (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_46 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
    (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
      .leaf
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_47 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
    (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
      .leaf
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_48 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
    (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
      .leaf
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_49 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_50 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
    (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_51 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
    (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_52 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
    (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
      .leaf
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_53 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
    (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_54 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
    (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
      .leaf
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_55 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
    (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_56 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
    (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_57 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
    (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_58 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
    (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_59 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
    (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
      .leaf
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_60 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
    (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
      .leaf
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_61 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
    (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_62 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      .leaf
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_63 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
    (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_64 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_65 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
    (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_66 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
    (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_67 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
    (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_68 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
    (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_69 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
    (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
      .leaf
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_70 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
    (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_71 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
    (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_72 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
    (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_73 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_74 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
    (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_75 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
    (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_76 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
    (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_77 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_78 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
    (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_79 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
    (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
      .leaf
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_80 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
    (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_81 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
    (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_82 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
    (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_83 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
    (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_84 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
    (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
      .leaf
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_85 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
    (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_86 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
    (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
      .leaf
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_87 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
    (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
      (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_88 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
    (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_89 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
    (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_90 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
    (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_91 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_92 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
    (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_93 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
    (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_94 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
    (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
      .leaf
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_95 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
    (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
      .leaf
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
      (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_96 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
    (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
      .leaf
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_97 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
    (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_98 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
    (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_99 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
    (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_100 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
    (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
      .leaf
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_101 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_102 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_103 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_104 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
    (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_105 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
    (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_106 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
    (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_107 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
    (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
      .leaf
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_108 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
    (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
      .leaf
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_109 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
    (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_110 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
    (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_111 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
    (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_112 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
    (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_113 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
    (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_114 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
    (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_115 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
    (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
      .leaf
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_116 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
    (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_117 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
    (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
      .leaf
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_118 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
    (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
      .leaf
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_119 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
    (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_120 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
    (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
      .leaf
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_121 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
    (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_122 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
    (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_123 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
    (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_124 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
    (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
      .leaf
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_125 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_126 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_127 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_128 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
    (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_129 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
    (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_130 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
    (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
      .leaf
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_131 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
    (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_132 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      .leaf
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_133 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
    (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_134 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
    (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
      .leaf
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_135 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
    (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_136 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_137 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
    (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_138 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
    (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_139 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
    (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_140 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_141 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
    (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_142 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_143 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_144 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
    (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_145 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_146 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
    (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_147 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
    (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_148 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      .leaf
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_149 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
    (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_150 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
    (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
      .leaf
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_151 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
    (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_152 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
    (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_153 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
    (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_154 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
    (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_155 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
    (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_156 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
    (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_157 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
    (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_158 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
    (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_159 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_160 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_161 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_162 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
    (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_163 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
    (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_164 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
    (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      .leaf
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_165 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
    (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_166 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
    (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
      .leaf
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_167 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
    (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_168 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
    (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_169 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
    (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_170 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
    (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_171 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
    (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_172 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
    (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_173 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
    (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_174 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
    (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_175 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
    (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_176 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
    (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_177 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
    (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_178 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
    (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_179 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
    (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_180 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
    (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_181 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
    (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_182 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
    (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
      .leaf
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_183 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
    (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_184 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
    (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_185 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
    (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_186 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
    (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
      .leaf
      (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
      (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_187 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
    (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_188 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_189 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
    (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_190 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
    (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_191 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
    (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_192 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_193 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_194 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
      .leaf
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_195 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
    (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
      .leaf
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_196 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
    (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
      .leaf
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_197 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
    (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      .leaf
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_198 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
    (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_199 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
    (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
      .leaf
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_200 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_201 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_202 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_203 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
    (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_204 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
    (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_205 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
    (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_206 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
    (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_207 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
    (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
      .leaf
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_208 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
    (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
      .leaf
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_209 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
    (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_210 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
    (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
      (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_211 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
    (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_212 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
    (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_213 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
    (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_214 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
    (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_215 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
    (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
      .leaf
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_216 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
    (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
      .leaf
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
      .leaf
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_217 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
    (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
        .leaf
        .leaf)))

def zn4_sub_218 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
    (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
      (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_219 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
    (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
      .leaf
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)))

def zn4_sub_220 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
    (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
      .leaf
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_221 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
    (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      .leaf
      (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_222 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
    (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4]
      .leaf
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
        .leaf
        .leaf)))

def zn4_sub_223 : BTree (List SylZ) :=
  (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
    (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
      .leaf
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn4_sub_224 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_225 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_226 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
    (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_227 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
    (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_228 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
    (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_229 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
    (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
      .leaf
      (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_230 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_231 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
    (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_232 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
    (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_233 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
    (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
      .leaf
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_234 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
    (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
      .leaf
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
      (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_235 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
    (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_236 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
    (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
      .leaf
      (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_237 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
    (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_238 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
    (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_239 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
    (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
      .leaf
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_240 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_241 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_242 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
    (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_243 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
    (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_244 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
    (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_245 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
    (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
      .leaf
      (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_246 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
    (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
      .leaf
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_247 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
    (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_248 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
    (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_249 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
    (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf)))

def zn4_sub_250 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
    (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
      .leaf
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
      (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_251 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
    (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_252 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
    (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
      .leaf
      (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
      .leaf
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_253 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
    (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
      .leaf
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)))

def zn4_sub_254 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
    (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
        .leaf
        .leaf)))

def zn4_sub_255 : BTree (List SylZ) :=
  (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
    (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
      .leaf
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn4_tree : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
      (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
        (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4]
          (.node [.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x2]
            (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1]
              (.node [.y .y2,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1]
                (.node [.x .x2,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1]
                  zn4_sub_0
                  zn4_sub_1)
                (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1]
                  zn4_sub_2
                  zn4_sub_3))
              (.node [.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y2]
                (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4]
                  zn4_sub_4
                  zn4_sub_5)
                (.node [.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x2]
                  zn4_sub_6
                  zn4_sub_7)))
            (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y2]
              (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1]
                (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x3]
                  zn4_sub_8
                  zn4_sub_9)
                (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x1]
                  zn4_sub_10
                  zn4_sub_11))
              (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y2]
                (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y1]
                  zn4_sub_12
                  zn4_sub_13)
                (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4]
                  zn4_sub_14
                  zn4_sub_15))))
          (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
            (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3]
              (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
                (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1]
                  zn4_sub_16
                  zn4_sub_17)
                (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1]
                  zn4_sub_18
                  zn4_sub_19))
              (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
                (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
                  zn4_sub_20
                  zn4_sub_21)
                (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
                  zn4_sub_22
                  zn4_sub_23)))
            (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
              (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
                (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
                  zn4_sub_24
                  zn4_sub_25)
                (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
                  zn4_sub_26
                  zn4_sub_27))
              (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
                (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
                  zn4_sub_28
                  zn4_sub_29)
                (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
                  zn4_sub_30
                  zn4_sub_31)))))
        (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
          (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
            (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
              (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
                (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
                  zn4_sub_32
                  zn4_sub_33)
                (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
                  zn4_sub_34
                  zn4_sub_35))
              (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
                (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
                  zn4_sub_36
                  zn4_sub_37)
                (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
                  zn4_sub_38
                  zn4_sub_39)))
            (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
              (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
                (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
                  zn4_sub_40
                  zn4_sub_41)
                (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
                  zn4_sub_42
                  zn4_sub_43))
              (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
                (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
                  zn4_sub_44
                  zn4_sub_45)
                (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
                  zn4_sub_46
                  zn4_sub_47))))
          (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
            (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
              (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
                (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
                  zn4_sub_48
                  zn4_sub_49)
                (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
                  zn4_sub_50
                  zn4_sub_51))
              (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
                (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]
                  zn4_sub_52
                  zn4_sub_53)
                (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
                  zn4_sub_54
                  zn4_sub_55)))
            (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
              (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
                (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
                  zn4_sub_56
                  zn4_sub_57)
                (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
                  zn4_sub_58
                  zn4_sub_59))
              (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
                (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
                  zn4_sub_60
                  zn4_sub_61)
                (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
                  zn4_sub_62
                  zn4_sub_63))))))
      (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
        (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
          (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
            (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
              (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
                (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
                  zn4_sub_64
                  zn4_sub_65)
                (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
                  zn4_sub_66
                  zn4_sub_67))
              (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
                (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
                  zn4_sub_68
                  zn4_sub_69)
                (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
                  zn4_sub_70
                  zn4_sub_71)))
            (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
              (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
                (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
                  zn4_sub_72
                  zn4_sub_73)
                (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
                  zn4_sub_74
                  zn4_sub_75))
              (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
                (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
                  zn4_sub_76
                  zn4_sub_77)
                (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
                  zn4_sub_78
                  zn4_sub_79))))
          (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
            (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
              (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
                (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
                  zn4_sub_80
                  zn4_sub_81)
                (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
                  zn4_sub_82
                  zn4_sub_83))
              (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
                (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
                  zn4_sub_84
                  zn4_sub_85)
                (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
                  zn4_sub_86
                  zn4_sub_87)))
            (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
              (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
                (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
                  zn4_sub_88
                  zn4_sub_89)
                (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
                  zn4_sub_90
                  zn4_sub_91))
              (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
                (.node [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
                  zn4_sub_92
                  zn4_sub_93)
                (.node [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
                  zn4_sub_94
                  zn4_sub_95)))))
        (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
          (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
            (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
              (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
                (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
                  zn4_sub_96
                  zn4_sub_97)
                (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
                  zn4_sub_98
                  zn4_sub_99))
              (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
                (.node [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
                  zn4_sub_100
                  zn4_sub_101)
                (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
                  zn4_sub_102
                  zn4_sub_103)))
            (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
              (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
                (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
                  zn4_sub_104
                  zn4_sub_105)
                (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
                  zn4_sub_106
                  zn4_sub_107))
              (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
                (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
                  zn4_sub_108
                  zn4_sub_109)
                (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
                  zn4_sub_110
                  zn4_sub_111))))
          (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
            (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
              (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
                (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
                  zn4_sub_112
                  zn4_sub_113)
                (.node [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
                  zn4_sub_114
                  zn4_sub_115))
              (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
                (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
                  zn4_sub_116
                  zn4_sub_117)
                (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
                  zn4_sub_118
                  zn4_sub_119)))
            (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
              (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
                (.node [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
                  zn4_sub_120
                  zn4_sub_121)
                (.node [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
                  zn4_sub_122
                  zn4_sub_123))
              (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
                (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
                  zn4_sub_124
                  zn4_sub_125)
                (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
                  zn4_sub_126
                  zn4_sub_127)))))))
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
        (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
          (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
            (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
              (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
                (.node [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]
                  zn4_sub_128
                  zn4_sub_129)
                (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
                  zn4_sub_130
                  zn4_sub_131))
              (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
                (.node [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
                  zn4_sub_132
                  zn4_sub_133)
                (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
                  zn4_sub_134
                  zn4_sub_135)))
            (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
              (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
                (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
                  zn4_sub_136
                  zn4_sub_137)
                (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
                  zn4_sub_138
                  zn4_sub_139))
              (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
                (.node [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
                  zn4_sub_140
                  zn4_sub_141)
                (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
                  zn4_sub_142
                  zn4_sub_143))))
          (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
            (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
              (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]
                (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
                  zn4_sub_144
                  zn4_sub_145)
                (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
                  zn4_sub_146
                  zn4_sub_147))
              (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
                (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
                  zn4_sub_148
                  zn4_sub_149)
                (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
                  zn4_sub_150
                  zn4_sub_151)))
            (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
              (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
                (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
                  zn4_sub_152
                  zn4_sub_153)
                (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
                  zn4_sub_154
                  zn4_sub_155))
              (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
                (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
                  zn4_sub_156
                  zn4_sub_157)
                (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
                  zn4_sub_158
                  zn4_sub_159)))))
        (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
          (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
            (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
              (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
                (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
                  zn4_sub_160
                  zn4_sub_161)
                (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
                  zn4_sub_162
                  zn4_sub_163))
              (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
                (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
                  zn4_sub_164
                  zn4_sub_165)
                (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
                  zn4_sub_166
                  zn4_sub_167)))
            (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
              (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
                (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
                  zn4_sub_168
                  zn4_sub_169)
                (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
                  zn4_sub_170
                  zn4_sub_171))
              (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
                (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
                  zn4_sub_172
                  zn4_sub_173)
                (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
                  zn4_sub_174
                  zn4_sub_175))))
          (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
            (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]
              (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
                (.node [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
                  zn4_sub_176
                  zn4_sub_177)
                (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
                  zn4_sub_178
                  zn4_sub_179))
              (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
                (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
                  zn4_sub_180
                  zn4_sub_181)
                (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
                  zn4_sub_182
                  zn4_sub_183)))
            (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]
              (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
                (.node [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
                  zn4_sub_184
                  zn4_sub_185)
                (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
                  zn4_sub_186
                  zn4_sub_187))
              (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
                (.node [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]
                  zn4_sub_188
                  zn4_sub_189)
                (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]
                  zn4_sub_190
                  zn4_sub_191))))))
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
        (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
          (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
            (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
              (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]
                (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]
                  zn4_sub_192
                  zn4_sub_193)
                (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
                  zn4_sub_194
                  zn4_sub_195))
              (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
                (.node [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
                  zn4_sub_196
                  zn4_sub_197)
                (.node [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
                  zn4_sub_198
                  zn4_sub_199)))
            (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
              (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
                (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
                  zn4_sub_200
                  zn4_sub_201)
                (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
                  zn4_sub_202
                  zn4_sub_203))
              (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
                (.node [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
                  zn4_sub_204
                  zn4_sub_205)
                (.node [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
                  zn4_sub_206
                  zn4_sub_207))))
          (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]
            (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
              (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
                (.node [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
                  zn4_sub_208
                  zn4_sub_209)
                (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
                  zn4_sub_210
                  zn4_sub_211))
              (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
                (.node [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
                  zn4_sub_212
                  zn4_sub_213)
                (.node [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
                  zn4_sub_214
                  zn4_sub_215)))
            (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]
              (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]
                (.node [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]
                  zn4_sub_216
                  zn4_sub_217)
                (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]
                  zn4_sub_218
                  zn4_sub_219))
              (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]
                (.node [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]
                  zn4_sub_220
                  zn4_sub_221)
                (.node [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]
                  zn4_sub_222
                  zn4_sub_223)))))
        (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
          (.node [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
            (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
              (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
                (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
                  zn4_sub_224
                  zn4_sub_225)
                (.node [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
                  zn4_sub_226
                  zn4_sub_227))
              (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
                (.node [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
                  zn4_sub_228
                  zn4_sub_229)
                (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
                  zn4_sub_230
                  zn4_sub_231)))
            (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
              (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
                (.node [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
                  zn4_sub_232
                  zn4_sub_233)
                (.node [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
                  zn4_sub_234
                  zn4_sub_235))
              (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
                (.node [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
                  zn4_sub_236
                  zn4_sub_237)
                (.node [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
                  zn4_sub_238
                  zn4_sub_239))))
          (.node [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
            (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
              (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]
                (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]
                  zn4_sub_240
                  zn4_sub_241)
                (.node [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]
                  zn4_sub_242
                  zn4_sub_243))
              (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]
                (.node [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
                  zn4_sub_244
                  zn4_sub_245)
                (.node [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]
                  zn4_sub_246
                  zn4_sub_247)))
            (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]
              (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]
                (.node [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]
                  zn4_sub_248
                  zn4_sub_249)
                (.node [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]
                  zn4_sub_250
                  zn4_sub_251))
              (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]
                (.node [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]
                  zn4_sub_252
                  zn4_sub_253)
                (.node [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]
                  zn4_sub_254
                  zn4_sub_255))))))))

private theorem zn4_sub_ok_0 : HoldTrue (allBTree zn4_checkP zn4_sub_0) := .mk rfl
private theorem zn4_sub_ok_1 : HoldTrue (allBTree zn4_checkP zn4_sub_1) := .mk rfl
private theorem zn4_sub_ok_2 : HoldTrue (allBTree zn4_checkP zn4_sub_2) := .mk rfl
private theorem zn4_sub_ok_3 : HoldTrue (allBTree zn4_checkP zn4_sub_3) := .mk rfl
private theorem zn4_sub_ok_4 : HoldTrue (allBTree zn4_checkP zn4_sub_4) := .mk rfl
private theorem zn4_sub_ok_5 : HoldTrue (allBTree zn4_checkP zn4_sub_5) := .mk rfl
private theorem zn4_sub_ok_6 : HoldTrue (allBTree zn4_checkP zn4_sub_6) := .mk rfl
private theorem zn4_sub_ok_7 : HoldTrue (allBTree zn4_checkP zn4_sub_7) := .mk rfl
private theorem zn4_sub_ok_8 : HoldTrue (allBTree zn4_checkP zn4_sub_8) := .mk rfl
private theorem zn4_sub_ok_9 : HoldTrue (allBTree zn4_checkP zn4_sub_9) := .mk rfl
private theorem zn4_sub_ok_10 : HoldTrue (allBTree zn4_checkP zn4_sub_10) := .mk rfl
private theorem zn4_sub_ok_11 : HoldTrue (allBTree zn4_checkP zn4_sub_11) := .mk rfl
private theorem zn4_sub_ok_12 : HoldTrue (allBTree zn4_checkP zn4_sub_12) := .mk rfl
private theorem zn4_sub_ok_13 : HoldTrue (allBTree zn4_checkP zn4_sub_13) := .mk rfl
private theorem zn4_sub_ok_14 : HoldTrue (allBTree zn4_checkP zn4_sub_14) := .mk rfl
private theorem zn4_sub_ok_15 : HoldTrue (allBTree zn4_checkP zn4_sub_15) := .mk rfl
private theorem zn4_sub_ok_16 : HoldTrue (allBTree zn4_checkP zn4_sub_16) := .mk rfl
private theorem zn4_sub_ok_17 : HoldTrue (allBTree zn4_checkP zn4_sub_17) := .mk rfl
private theorem zn4_sub_ok_18 : HoldTrue (allBTree zn4_checkP zn4_sub_18) := .mk rfl
private theorem zn4_sub_ok_19 : HoldTrue (allBTree zn4_checkP zn4_sub_19) := .mk rfl
private theorem zn4_sub_ok_20 : HoldTrue (allBTree zn4_checkP zn4_sub_20) := .mk rfl
private theorem zn4_sub_ok_21 : HoldTrue (allBTree zn4_checkP zn4_sub_21) := .mk rfl
private theorem zn4_sub_ok_22 : HoldTrue (allBTree zn4_checkP zn4_sub_22) := .mk rfl
private theorem zn4_sub_ok_23 : HoldTrue (allBTree zn4_checkP zn4_sub_23) := .mk rfl
private theorem zn4_sub_ok_24 : HoldTrue (allBTree zn4_checkP zn4_sub_24) := .mk rfl
private theorem zn4_sub_ok_25 : HoldTrue (allBTree zn4_checkP zn4_sub_25) := .mk rfl
private theorem zn4_sub_ok_26 : HoldTrue (allBTree zn4_checkP zn4_sub_26) := .mk rfl
private theorem zn4_sub_ok_27 : HoldTrue (allBTree zn4_checkP zn4_sub_27) := .mk rfl
private theorem zn4_sub_ok_28 : HoldTrue (allBTree zn4_checkP zn4_sub_28) := .mk rfl
private theorem zn4_sub_ok_29 : HoldTrue (allBTree zn4_checkP zn4_sub_29) := .mk rfl
private theorem zn4_sub_ok_30 : HoldTrue (allBTree zn4_checkP zn4_sub_30) := .mk rfl
private theorem zn4_sub_ok_31 : HoldTrue (allBTree zn4_checkP zn4_sub_31) := .mk rfl
private theorem zn4_sub_ok_32 : HoldTrue (allBTree zn4_checkP zn4_sub_32) := .mk rfl
private theorem zn4_sub_ok_33 : HoldTrue (allBTree zn4_checkP zn4_sub_33) := .mk rfl
private theorem zn4_sub_ok_34 : HoldTrue (allBTree zn4_checkP zn4_sub_34) := .mk rfl
private theorem zn4_sub_ok_35 : HoldTrue (allBTree zn4_checkP zn4_sub_35) := .mk rfl
private theorem zn4_sub_ok_36 : HoldTrue (allBTree zn4_checkP zn4_sub_36) := .mk rfl
private theorem zn4_sub_ok_37 : HoldTrue (allBTree zn4_checkP zn4_sub_37) := .mk rfl
private theorem zn4_sub_ok_38 : HoldTrue (allBTree zn4_checkP zn4_sub_38) := .mk rfl
private theorem zn4_sub_ok_39 : HoldTrue (allBTree zn4_checkP zn4_sub_39) := .mk rfl
private theorem zn4_sub_ok_40 : HoldTrue (allBTree zn4_checkP zn4_sub_40) := .mk rfl
private theorem zn4_sub_ok_41 : HoldTrue (allBTree zn4_checkP zn4_sub_41) := .mk rfl
private theorem zn4_sub_ok_42 : HoldTrue (allBTree zn4_checkP zn4_sub_42) := .mk rfl
private theorem zn4_sub_ok_43 : HoldTrue (allBTree zn4_checkP zn4_sub_43) := .mk rfl
private theorem zn4_sub_ok_44 : HoldTrue (allBTree zn4_checkP zn4_sub_44) := .mk rfl
private theorem zn4_sub_ok_45 : HoldTrue (allBTree zn4_checkP zn4_sub_45) := .mk rfl
private theorem zn4_sub_ok_46 : HoldTrue (allBTree zn4_checkP zn4_sub_46) := .mk rfl
private theorem zn4_sub_ok_47 : HoldTrue (allBTree zn4_checkP zn4_sub_47) := .mk rfl
private theorem zn4_sub_ok_48 : HoldTrue (allBTree zn4_checkP zn4_sub_48) := .mk rfl
private theorem zn4_sub_ok_49 : HoldTrue (allBTree zn4_checkP zn4_sub_49) := .mk rfl
private theorem zn4_sub_ok_50 : HoldTrue (allBTree zn4_checkP zn4_sub_50) := .mk rfl
private theorem zn4_sub_ok_51 : HoldTrue (allBTree zn4_checkP zn4_sub_51) := .mk rfl
private theorem zn4_sub_ok_52 : HoldTrue (allBTree zn4_checkP zn4_sub_52) := .mk rfl
private theorem zn4_sub_ok_53 : HoldTrue (allBTree zn4_checkP zn4_sub_53) := .mk rfl
private theorem zn4_sub_ok_54 : HoldTrue (allBTree zn4_checkP zn4_sub_54) := .mk rfl
private theorem zn4_sub_ok_55 : HoldTrue (allBTree zn4_checkP zn4_sub_55) := .mk rfl
private theorem zn4_sub_ok_56 : HoldTrue (allBTree zn4_checkP zn4_sub_56) := .mk rfl
private theorem zn4_sub_ok_57 : HoldTrue (allBTree zn4_checkP zn4_sub_57) := .mk rfl
private theorem zn4_sub_ok_58 : HoldTrue (allBTree zn4_checkP zn4_sub_58) := .mk rfl
private theorem zn4_sub_ok_59 : HoldTrue (allBTree zn4_checkP zn4_sub_59) := .mk rfl
private theorem zn4_sub_ok_60 : HoldTrue (allBTree zn4_checkP zn4_sub_60) := .mk rfl
private theorem zn4_sub_ok_61 : HoldTrue (allBTree zn4_checkP zn4_sub_61) := .mk rfl
private theorem zn4_sub_ok_62 : HoldTrue (allBTree zn4_checkP zn4_sub_62) := .mk rfl
private theorem zn4_sub_ok_63 : HoldTrue (allBTree zn4_checkP zn4_sub_63) := .mk rfl
private theorem zn4_sub_ok_64 : HoldTrue (allBTree zn4_checkP zn4_sub_64) := .mk rfl
private theorem zn4_sub_ok_65 : HoldTrue (allBTree zn4_checkP zn4_sub_65) := .mk rfl
private theorem zn4_sub_ok_66 : HoldTrue (allBTree zn4_checkP zn4_sub_66) := .mk rfl
private theorem zn4_sub_ok_67 : HoldTrue (allBTree zn4_checkP zn4_sub_67) := .mk rfl
private theorem zn4_sub_ok_68 : HoldTrue (allBTree zn4_checkP zn4_sub_68) := .mk rfl
private theorem zn4_sub_ok_69 : HoldTrue (allBTree zn4_checkP zn4_sub_69) := .mk rfl
private theorem zn4_sub_ok_70 : HoldTrue (allBTree zn4_checkP zn4_sub_70) := .mk rfl
private theorem zn4_sub_ok_71 : HoldTrue (allBTree zn4_checkP zn4_sub_71) := .mk rfl
private theorem zn4_sub_ok_72 : HoldTrue (allBTree zn4_checkP zn4_sub_72) := .mk rfl
private theorem zn4_sub_ok_73 : HoldTrue (allBTree zn4_checkP zn4_sub_73) := .mk rfl
private theorem zn4_sub_ok_74 : HoldTrue (allBTree zn4_checkP zn4_sub_74) := .mk rfl
private theorem zn4_sub_ok_75 : HoldTrue (allBTree zn4_checkP zn4_sub_75) := .mk rfl
private theorem zn4_sub_ok_76 : HoldTrue (allBTree zn4_checkP zn4_sub_76) := .mk rfl
private theorem zn4_sub_ok_77 : HoldTrue (allBTree zn4_checkP zn4_sub_77) := .mk rfl
private theorem zn4_sub_ok_78 : HoldTrue (allBTree zn4_checkP zn4_sub_78) := .mk rfl
private theorem zn4_sub_ok_79 : HoldTrue (allBTree zn4_checkP zn4_sub_79) := .mk rfl
private theorem zn4_sub_ok_80 : HoldTrue (allBTree zn4_checkP zn4_sub_80) := .mk rfl
private theorem zn4_sub_ok_81 : HoldTrue (allBTree zn4_checkP zn4_sub_81) := .mk rfl
private theorem zn4_sub_ok_82 : HoldTrue (allBTree zn4_checkP zn4_sub_82) := .mk rfl
private theorem zn4_sub_ok_83 : HoldTrue (allBTree zn4_checkP zn4_sub_83) := .mk rfl
private theorem zn4_sub_ok_84 : HoldTrue (allBTree zn4_checkP zn4_sub_84) := .mk rfl
private theorem zn4_sub_ok_85 : HoldTrue (allBTree zn4_checkP zn4_sub_85) := .mk rfl
private theorem zn4_sub_ok_86 : HoldTrue (allBTree zn4_checkP zn4_sub_86) := .mk rfl
private theorem zn4_sub_ok_87 : HoldTrue (allBTree zn4_checkP zn4_sub_87) := .mk rfl
private theorem zn4_sub_ok_88 : HoldTrue (allBTree zn4_checkP zn4_sub_88) := .mk rfl
private theorem zn4_sub_ok_89 : HoldTrue (allBTree zn4_checkP zn4_sub_89) := .mk rfl
private theorem zn4_sub_ok_90 : HoldTrue (allBTree zn4_checkP zn4_sub_90) := .mk rfl
private theorem zn4_sub_ok_91 : HoldTrue (allBTree zn4_checkP zn4_sub_91) := .mk rfl
private theorem zn4_sub_ok_92 : HoldTrue (allBTree zn4_checkP zn4_sub_92) := .mk rfl
private theorem zn4_sub_ok_93 : HoldTrue (allBTree zn4_checkP zn4_sub_93) := .mk rfl
private theorem zn4_sub_ok_94 : HoldTrue (allBTree zn4_checkP zn4_sub_94) := .mk rfl
private theorem zn4_sub_ok_95 : HoldTrue (allBTree zn4_checkP zn4_sub_95) := .mk rfl
private theorem zn4_sub_ok_96 : HoldTrue (allBTree zn4_checkP zn4_sub_96) := .mk rfl
private theorem zn4_sub_ok_97 : HoldTrue (allBTree zn4_checkP zn4_sub_97) := .mk rfl
private theorem zn4_sub_ok_98 : HoldTrue (allBTree zn4_checkP zn4_sub_98) := .mk rfl
private theorem zn4_sub_ok_99 : HoldTrue (allBTree zn4_checkP zn4_sub_99) := .mk rfl
private theorem zn4_sub_ok_100 : HoldTrue (allBTree zn4_checkP zn4_sub_100) := .mk rfl
private theorem zn4_sub_ok_101 : HoldTrue (allBTree zn4_checkP zn4_sub_101) := .mk rfl
private theorem zn4_sub_ok_102 : HoldTrue (allBTree zn4_checkP zn4_sub_102) := .mk rfl
private theorem zn4_sub_ok_103 : HoldTrue (allBTree zn4_checkP zn4_sub_103) := .mk rfl
private theorem zn4_sub_ok_104 : HoldTrue (allBTree zn4_checkP zn4_sub_104) := .mk rfl
private theorem zn4_sub_ok_105 : HoldTrue (allBTree zn4_checkP zn4_sub_105) := .mk rfl
private theorem zn4_sub_ok_106 : HoldTrue (allBTree zn4_checkP zn4_sub_106) := .mk rfl
private theorem zn4_sub_ok_107 : HoldTrue (allBTree zn4_checkP zn4_sub_107) := .mk rfl
private theorem zn4_sub_ok_108 : HoldTrue (allBTree zn4_checkP zn4_sub_108) := .mk rfl
private theorem zn4_sub_ok_109 : HoldTrue (allBTree zn4_checkP zn4_sub_109) := .mk rfl
private theorem zn4_sub_ok_110 : HoldTrue (allBTree zn4_checkP zn4_sub_110) := .mk rfl
private theorem zn4_sub_ok_111 : HoldTrue (allBTree zn4_checkP zn4_sub_111) := .mk rfl
private theorem zn4_sub_ok_112 : HoldTrue (allBTree zn4_checkP zn4_sub_112) := .mk rfl
private theorem zn4_sub_ok_113 : HoldTrue (allBTree zn4_checkP zn4_sub_113) := .mk rfl
private theorem zn4_sub_ok_114 : HoldTrue (allBTree zn4_checkP zn4_sub_114) := .mk rfl
private theorem zn4_sub_ok_115 : HoldTrue (allBTree zn4_checkP zn4_sub_115) := .mk rfl
private theorem zn4_sub_ok_116 : HoldTrue (allBTree zn4_checkP zn4_sub_116) := .mk rfl
private theorem zn4_sub_ok_117 : HoldTrue (allBTree zn4_checkP zn4_sub_117) := .mk rfl
private theorem zn4_sub_ok_118 : HoldTrue (allBTree zn4_checkP zn4_sub_118) := .mk rfl
private theorem zn4_sub_ok_119 : HoldTrue (allBTree zn4_checkP zn4_sub_119) := .mk rfl
private theorem zn4_sub_ok_120 : HoldTrue (allBTree zn4_checkP zn4_sub_120) := .mk rfl
private theorem zn4_sub_ok_121 : HoldTrue (allBTree zn4_checkP zn4_sub_121) := .mk rfl
private theorem zn4_sub_ok_122 : HoldTrue (allBTree zn4_checkP zn4_sub_122) := .mk rfl
private theorem zn4_sub_ok_123 : HoldTrue (allBTree zn4_checkP zn4_sub_123) := .mk rfl
private theorem zn4_sub_ok_124 : HoldTrue (allBTree zn4_checkP zn4_sub_124) := .mk rfl
private theorem zn4_sub_ok_125 : HoldTrue (allBTree zn4_checkP zn4_sub_125) := .mk rfl
private theorem zn4_sub_ok_126 : HoldTrue (allBTree zn4_checkP zn4_sub_126) := .mk rfl
private theorem zn4_sub_ok_127 : HoldTrue (allBTree zn4_checkP zn4_sub_127) := .mk rfl
private theorem zn4_sub_ok_128 : HoldTrue (allBTree zn4_checkP zn4_sub_128) := .mk rfl
private theorem zn4_sub_ok_129 : HoldTrue (allBTree zn4_checkP zn4_sub_129) := .mk rfl
private theorem zn4_sub_ok_130 : HoldTrue (allBTree zn4_checkP zn4_sub_130) := .mk rfl
private theorem zn4_sub_ok_131 : HoldTrue (allBTree zn4_checkP zn4_sub_131) := .mk rfl
private theorem zn4_sub_ok_132 : HoldTrue (allBTree zn4_checkP zn4_sub_132) := .mk rfl
private theorem zn4_sub_ok_133 : HoldTrue (allBTree zn4_checkP zn4_sub_133) := .mk rfl
private theorem zn4_sub_ok_134 : HoldTrue (allBTree zn4_checkP zn4_sub_134) := .mk rfl
private theorem zn4_sub_ok_135 : HoldTrue (allBTree zn4_checkP zn4_sub_135) := .mk rfl
private theorem zn4_sub_ok_136 : HoldTrue (allBTree zn4_checkP zn4_sub_136) := .mk rfl
private theorem zn4_sub_ok_137 : HoldTrue (allBTree zn4_checkP zn4_sub_137) := .mk rfl
private theorem zn4_sub_ok_138 : HoldTrue (allBTree zn4_checkP zn4_sub_138) := .mk rfl
private theorem zn4_sub_ok_139 : HoldTrue (allBTree zn4_checkP zn4_sub_139) := .mk rfl
private theorem zn4_sub_ok_140 : HoldTrue (allBTree zn4_checkP zn4_sub_140) := .mk rfl
private theorem zn4_sub_ok_141 : HoldTrue (allBTree zn4_checkP zn4_sub_141) := .mk rfl
private theorem zn4_sub_ok_142 : HoldTrue (allBTree zn4_checkP zn4_sub_142) := .mk rfl
private theorem zn4_sub_ok_143 : HoldTrue (allBTree zn4_checkP zn4_sub_143) := .mk rfl
private theorem zn4_sub_ok_144 : HoldTrue (allBTree zn4_checkP zn4_sub_144) := .mk rfl
private theorem zn4_sub_ok_145 : HoldTrue (allBTree zn4_checkP zn4_sub_145) := .mk rfl
private theorem zn4_sub_ok_146 : HoldTrue (allBTree zn4_checkP zn4_sub_146) := .mk rfl
private theorem zn4_sub_ok_147 : HoldTrue (allBTree zn4_checkP zn4_sub_147) := .mk rfl
private theorem zn4_sub_ok_148 : HoldTrue (allBTree zn4_checkP zn4_sub_148) := .mk rfl
private theorem zn4_sub_ok_149 : HoldTrue (allBTree zn4_checkP zn4_sub_149) := .mk rfl
private theorem zn4_sub_ok_150 : HoldTrue (allBTree zn4_checkP zn4_sub_150) := .mk rfl
private theorem zn4_sub_ok_151 : HoldTrue (allBTree zn4_checkP zn4_sub_151) := .mk rfl
private theorem zn4_sub_ok_152 : HoldTrue (allBTree zn4_checkP zn4_sub_152) := .mk rfl
private theorem zn4_sub_ok_153 : HoldTrue (allBTree zn4_checkP zn4_sub_153) := .mk rfl
private theorem zn4_sub_ok_154 : HoldTrue (allBTree zn4_checkP zn4_sub_154) := .mk rfl
private theorem zn4_sub_ok_155 : HoldTrue (allBTree zn4_checkP zn4_sub_155) := .mk rfl
private theorem zn4_sub_ok_156 : HoldTrue (allBTree zn4_checkP zn4_sub_156) := .mk rfl
private theorem zn4_sub_ok_157 : HoldTrue (allBTree zn4_checkP zn4_sub_157) := .mk rfl
private theorem zn4_sub_ok_158 : HoldTrue (allBTree zn4_checkP zn4_sub_158) := .mk rfl
private theorem zn4_sub_ok_159 : HoldTrue (allBTree zn4_checkP zn4_sub_159) := .mk rfl
private theorem zn4_sub_ok_160 : HoldTrue (allBTree zn4_checkP zn4_sub_160) := .mk rfl
private theorem zn4_sub_ok_161 : HoldTrue (allBTree zn4_checkP zn4_sub_161) := .mk rfl
private theorem zn4_sub_ok_162 : HoldTrue (allBTree zn4_checkP zn4_sub_162) := .mk rfl
private theorem zn4_sub_ok_163 : HoldTrue (allBTree zn4_checkP zn4_sub_163) := .mk rfl
private theorem zn4_sub_ok_164 : HoldTrue (allBTree zn4_checkP zn4_sub_164) := .mk rfl
private theorem zn4_sub_ok_165 : HoldTrue (allBTree zn4_checkP zn4_sub_165) := .mk rfl
private theorem zn4_sub_ok_166 : HoldTrue (allBTree zn4_checkP zn4_sub_166) := .mk rfl
private theorem zn4_sub_ok_167 : HoldTrue (allBTree zn4_checkP zn4_sub_167) := .mk rfl
private theorem zn4_sub_ok_168 : HoldTrue (allBTree zn4_checkP zn4_sub_168) := .mk rfl
private theorem zn4_sub_ok_169 : HoldTrue (allBTree zn4_checkP zn4_sub_169) := .mk rfl
private theorem zn4_sub_ok_170 : HoldTrue (allBTree zn4_checkP zn4_sub_170) := .mk rfl
private theorem zn4_sub_ok_171 : HoldTrue (allBTree zn4_checkP zn4_sub_171) := .mk rfl
private theorem zn4_sub_ok_172 : HoldTrue (allBTree zn4_checkP zn4_sub_172) := .mk rfl
private theorem zn4_sub_ok_173 : HoldTrue (allBTree zn4_checkP zn4_sub_173) := .mk rfl
private theorem zn4_sub_ok_174 : HoldTrue (allBTree zn4_checkP zn4_sub_174) := .mk rfl
private theorem zn4_sub_ok_175 : HoldTrue (allBTree zn4_checkP zn4_sub_175) := .mk rfl
private theorem zn4_sub_ok_176 : HoldTrue (allBTree zn4_checkP zn4_sub_176) := .mk rfl
private theorem zn4_sub_ok_177 : HoldTrue (allBTree zn4_checkP zn4_sub_177) := .mk rfl
private theorem zn4_sub_ok_178 : HoldTrue (allBTree zn4_checkP zn4_sub_178) := .mk rfl
private theorem zn4_sub_ok_179 : HoldTrue (allBTree zn4_checkP zn4_sub_179) := .mk rfl
private theorem zn4_sub_ok_180 : HoldTrue (allBTree zn4_checkP zn4_sub_180) := .mk rfl
private theorem zn4_sub_ok_181 : HoldTrue (allBTree zn4_checkP zn4_sub_181) := .mk rfl
private theorem zn4_sub_ok_182 : HoldTrue (allBTree zn4_checkP zn4_sub_182) := .mk rfl
private theorem zn4_sub_ok_183 : HoldTrue (allBTree zn4_checkP zn4_sub_183) := .mk rfl
private theorem zn4_sub_ok_184 : HoldTrue (allBTree zn4_checkP zn4_sub_184) := .mk rfl
private theorem zn4_sub_ok_185 : HoldTrue (allBTree zn4_checkP zn4_sub_185) := .mk rfl
private theorem zn4_sub_ok_186 : HoldTrue (allBTree zn4_checkP zn4_sub_186) := .mk rfl
private theorem zn4_sub_ok_187 : HoldTrue (allBTree zn4_checkP zn4_sub_187) := .mk rfl
private theorem zn4_sub_ok_188 : HoldTrue (allBTree zn4_checkP zn4_sub_188) := .mk rfl
private theorem zn4_sub_ok_189 : HoldTrue (allBTree zn4_checkP zn4_sub_189) := .mk rfl
private theorem zn4_sub_ok_190 : HoldTrue (allBTree zn4_checkP zn4_sub_190) := .mk rfl
private theorem zn4_sub_ok_191 : HoldTrue (allBTree zn4_checkP zn4_sub_191) := .mk rfl
private theorem zn4_sub_ok_192 : HoldTrue (allBTree zn4_checkP zn4_sub_192) := .mk rfl
private theorem zn4_sub_ok_193 : HoldTrue (allBTree zn4_checkP zn4_sub_193) := .mk rfl
private theorem zn4_sub_ok_194 : HoldTrue (allBTree zn4_checkP zn4_sub_194) := .mk rfl
private theorem zn4_sub_ok_195 : HoldTrue (allBTree zn4_checkP zn4_sub_195) := .mk rfl
private theorem zn4_sub_ok_196 : HoldTrue (allBTree zn4_checkP zn4_sub_196) := .mk rfl
private theorem zn4_sub_ok_197 : HoldTrue (allBTree zn4_checkP zn4_sub_197) := .mk rfl
private theorem zn4_sub_ok_198 : HoldTrue (allBTree zn4_checkP zn4_sub_198) := .mk rfl
private theorem zn4_sub_ok_199 : HoldTrue (allBTree zn4_checkP zn4_sub_199) := .mk rfl
private theorem zn4_sub_ok_200 : HoldTrue (allBTree zn4_checkP zn4_sub_200) := .mk rfl
private theorem zn4_sub_ok_201 : HoldTrue (allBTree zn4_checkP zn4_sub_201) := .mk rfl
private theorem zn4_sub_ok_202 : HoldTrue (allBTree zn4_checkP zn4_sub_202) := .mk rfl
private theorem zn4_sub_ok_203 : HoldTrue (allBTree zn4_checkP zn4_sub_203) := .mk rfl
private theorem zn4_sub_ok_204 : HoldTrue (allBTree zn4_checkP zn4_sub_204) := .mk rfl
private theorem zn4_sub_ok_205 : HoldTrue (allBTree zn4_checkP zn4_sub_205) := .mk rfl
private theorem zn4_sub_ok_206 : HoldTrue (allBTree zn4_checkP zn4_sub_206) := .mk rfl
private theorem zn4_sub_ok_207 : HoldTrue (allBTree zn4_checkP zn4_sub_207) := .mk rfl
private theorem zn4_sub_ok_208 : HoldTrue (allBTree zn4_checkP zn4_sub_208) := .mk rfl
private theorem zn4_sub_ok_209 : HoldTrue (allBTree zn4_checkP zn4_sub_209) := .mk rfl
private theorem zn4_sub_ok_210 : HoldTrue (allBTree zn4_checkP zn4_sub_210) := .mk rfl
private theorem zn4_sub_ok_211 : HoldTrue (allBTree zn4_checkP zn4_sub_211) := .mk rfl
private theorem zn4_sub_ok_212 : HoldTrue (allBTree zn4_checkP zn4_sub_212) := .mk rfl
private theorem zn4_sub_ok_213 : HoldTrue (allBTree zn4_checkP zn4_sub_213) := .mk rfl
private theorem zn4_sub_ok_214 : HoldTrue (allBTree zn4_checkP zn4_sub_214) := .mk rfl
private theorem zn4_sub_ok_215 : HoldTrue (allBTree zn4_checkP zn4_sub_215) := .mk rfl
private theorem zn4_sub_ok_216 : HoldTrue (allBTree zn4_checkP zn4_sub_216) := .mk rfl
private theorem zn4_sub_ok_217 : HoldTrue (allBTree zn4_checkP zn4_sub_217) := .mk rfl
private theorem zn4_sub_ok_218 : HoldTrue (allBTree zn4_checkP zn4_sub_218) := .mk rfl
private theorem zn4_sub_ok_219 : HoldTrue (allBTree zn4_checkP zn4_sub_219) := .mk rfl
private theorem zn4_sub_ok_220 : HoldTrue (allBTree zn4_checkP zn4_sub_220) := .mk rfl
private theorem zn4_sub_ok_221 : HoldTrue (allBTree zn4_checkP zn4_sub_221) := .mk rfl
private theorem zn4_sub_ok_222 : HoldTrue (allBTree zn4_checkP zn4_sub_222) := .mk rfl
private theorem zn4_sub_ok_223 : HoldTrue (allBTree zn4_checkP zn4_sub_223) := .mk rfl
private theorem zn4_sub_ok_224 : HoldTrue (allBTree zn4_checkP zn4_sub_224) := .mk rfl
private theorem zn4_sub_ok_225 : HoldTrue (allBTree zn4_checkP zn4_sub_225) := .mk rfl
private theorem zn4_sub_ok_226 : HoldTrue (allBTree zn4_checkP zn4_sub_226) := .mk rfl
private theorem zn4_sub_ok_227 : HoldTrue (allBTree zn4_checkP zn4_sub_227) := .mk rfl
private theorem zn4_sub_ok_228 : HoldTrue (allBTree zn4_checkP zn4_sub_228) := .mk rfl
private theorem zn4_sub_ok_229 : HoldTrue (allBTree zn4_checkP zn4_sub_229) := .mk rfl
private theorem zn4_sub_ok_230 : HoldTrue (allBTree zn4_checkP zn4_sub_230) := .mk rfl
private theorem zn4_sub_ok_231 : HoldTrue (allBTree zn4_checkP zn4_sub_231) := .mk rfl
private theorem zn4_sub_ok_232 : HoldTrue (allBTree zn4_checkP zn4_sub_232) := .mk rfl
private theorem zn4_sub_ok_233 : HoldTrue (allBTree zn4_checkP zn4_sub_233) := .mk rfl
private theorem zn4_sub_ok_234 : HoldTrue (allBTree zn4_checkP zn4_sub_234) := .mk rfl
private theorem zn4_sub_ok_235 : HoldTrue (allBTree zn4_checkP zn4_sub_235) := .mk rfl
private theorem zn4_sub_ok_236 : HoldTrue (allBTree zn4_checkP zn4_sub_236) := .mk rfl
private theorem zn4_sub_ok_237 : HoldTrue (allBTree zn4_checkP zn4_sub_237) := .mk rfl
private theorem zn4_sub_ok_238 : HoldTrue (allBTree zn4_checkP zn4_sub_238) := .mk rfl
private theorem zn4_sub_ok_239 : HoldTrue (allBTree zn4_checkP zn4_sub_239) := .mk rfl
private theorem zn4_sub_ok_240 : HoldTrue (allBTree zn4_checkP zn4_sub_240) := .mk rfl
private theorem zn4_sub_ok_241 : HoldTrue (allBTree zn4_checkP zn4_sub_241) := .mk rfl
private theorem zn4_sub_ok_242 : HoldTrue (allBTree zn4_checkP zn4_sub_242) := .mk rfl
private theorem zn4_sub_ok_243 : HoldTrue (allBTree zn4_checkP zn4_sub_243) := .mk rfl
private theorem zn4_sub_ok_244 : HoldTrue (allBTree zn4_checkP zn4_sub_244) := .mk rfl
private theorem zn4_sub_ok_245 : HoldTrue (allBTree zn4_checkP zn4_sub_245) := .mk rfl
private theorem zn4_sub_ok_246 : HoldTrue (allBTree zn4_checkP zn4_sub_246) := .mk rfl
private theorem zn4_sub_ok_247 : HoldTrue (allBTree zn4_checkP zn4_sub_247) := .mk rfl
private theorem zn4_sub_ok_248 : HoldTrue (allBTree zn4_checkP zn4_sub_248) := .mk rfl
private theorem zn4_sub_ok_249 : HoldTrue (allBTree zn4_checkP zn4_sub_249) := .mk rfl
private theorem zn4_sub_ok_250 : HoldTrue (allBTree zn4_checkP zn4_sub_250) := .mk rfl
private theorem zn4_sub_ok_251 : HoldTrue (allBTree zn4_checkP zn4_sub_251) := .mk rfl
private theorem zn4_sub_ok_252 : HoldTrue (allBTree zn4_checkP zn4_sub_252) := .mk rfl
private theorem zn4_sub_ok_253 : HoldTrue (allBTree zn4_checkP zn4_sub_253) := .mk rfl
private theorem zn4_sub_ok_254 : HoldTrue (allBTree zn4_checkP zn4_sub_254) := .mk rfl
private theorem zn4_sub_ok_255 : HoldTrue (allBTree zn4_checkP zn4_sub_255) := .mk rfl
private theorem zn4_piv_ok_5 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_18 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_12 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_31 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_45 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_38 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_25 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_58 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_72 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_65 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_85 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_99 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_92 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_79 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_52 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_112 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_126 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_119 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_139 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_153 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_146 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_133 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_166 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_180 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_173 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_193 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_207 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_200 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_187 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_160 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_106 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_220 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_234 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_227 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_247 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_261 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_254 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_241 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_274 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_288 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_281 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_301 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_315 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_308 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_295 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_268 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_328 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_342 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_335 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_355 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_369 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_362 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_349 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_382 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_396 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_389 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_409 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_423 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_416 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_403 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_376 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_322 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_214 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_436 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_449 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_443 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_462 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_476 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_469 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_456 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_489 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_503 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_496 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_516 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_530 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_523 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_510 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_483 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_543 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_557 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_550 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_570 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_584 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_577 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_564 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_597 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_611 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_604 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_624 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_638 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_631 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_618 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_591 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_537 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_651 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_665 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_658 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_678 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_692 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_685 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_672 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_705 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_719 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_712 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_732 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_746 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_739 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_726 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_699 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_759 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_773 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_766 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_786 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_800 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_793 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_780 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_813 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_827 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_820 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_840 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_854 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_847 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_834 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_807 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_753 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_645 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_430 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_867 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_880 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_874 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_893 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_907 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_900 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_887 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_920 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_934 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_927 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_947 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_961 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_954 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_941 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_914 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_974 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_988 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_981 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1001 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1015 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_1008 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_995 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1028 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1042 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1035 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1055 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1069 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_1062 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1049 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1022 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_968 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_1082 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1096 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_1089 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1109 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1123 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_1116 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1103 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1136 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1150 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1143 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1163 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1177 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_1170 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1157 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1130 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1190 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1204 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_1197 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1217 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1231 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1224 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1211 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1244 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1258 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1251 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1271 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1285 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1278 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1265 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1238 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1184 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1076 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_1298 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1311 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1305 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1324 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1338 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1331 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_1318 : HoldTrue (zn4_checkP [.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1351 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1365 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1358 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1378 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1392 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1385 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_1372 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1345 : HoldTrue (zn4_checkP [.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1405 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1419 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1412 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1432 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1446 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1439 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_1426 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1459 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1473 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1466 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1486 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2]) := .mk rfl
private theorem zn4_piv_ok_1500 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1493 : HoldTrue (zn4_checkP [.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4]) := .mk rfl
private theorem zn4_piv_ok_1480 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1]) := .mk rfl
private theorem zn4_piv_ok_1453 : HoldTrue (zn4_checkP [.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1399 : HoldTrue (zn4_checkP [.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_1513 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_1527 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_1520 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1540 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1554 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1547 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y2,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_1534 : HoldTrue (zn4_checkP [.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_1567 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1581 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1574 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y4,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_1594 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_1608 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y4,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_1601 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y2,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1588 : HoldTrue (zn4_checkP [.y .y2,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1561 : HoldTrue (zn4_checkP [.y .y2,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_1621 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_1635 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x2,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_1628 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y3,.x .x1,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1648 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1662 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1655 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y1,.x .x2,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_1642 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_1675 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1689 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1682 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y3,.x .x2,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_1702 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_1716 : HoldTrue (zn4_checkP [.y .y4,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3]) := .mk rfl
private theorem zn4_piv_ok_1709 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y2,.x .x3,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1696 : HoldTrue (zn4_checkP [.y .y4,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y2,.x .x3,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1669 : HoldTrue (zn4_checkP [.y .y3,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x1]) := .mk rfl
private theorem zn4_piv_ok_1615 : HoldTrue (zn4_checkP [.y .y3,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1507 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2]) := .mk rfl
private theorem zn4_piv_ok_1292 : HoldTrue (zn4_checkP [.x .x1,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x2,.y .y1,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y3]) := .mk rfl
private theorem zn4_piv_ok_861 : HoldTrue (zn4_checkP [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y3]) := .mk rfl

private theorem zn4_tree_hold : HoldTrue (allBTree zn4_checkP zn4_tree) :=
  (allBTree_node_hold zn4_piv_ok_861 (allBTree_node_hold zn4_piv_ok_430 (allBTree_node_hold zn4_piv_ok_214 (allBTree_node_hold zn4_piv_ok_106 (allBTree_node_hold zn4_piv_ok_52 (allBTree_node_hold zn4_piv_ok_25 (allBTree_node_hold zn4_piv_ok_12 (allBTree_node_hold zn4_piv_ok_5 zn4_sub_ok_0 zn4_sub_ok_1) (allBTree_node_hold zn4_piv_ok_18 zn4_sub_ok_2 zn4_sub_ok_3)) (allBTree_node_hold zn4_piv_ok_38 (allBTree_node_hold zn4_piv_ok_31 zn4_sub_ok_4 zn4_sub_ok_5) (allBTree_node_hold zn4_piv_ok_45 zn4_sub_ok_6 zn4_sub_ok_7))) (allBTree_node_hold zn4_piv_ok_79 (allBTree_node_hold zn4_piv_ok_65 (allBTree_node_hold zn4_piv_ok_58 zn4_sub_ok_8 zn4_sub_ok_9) (allBTree_node_hold zn4_piv_ok_72 zn4_sub_ok_10 zn4_sub_ok_11)) (allBTree_node_hold zn4_piv_ok_92 (allBTree_node_hold zn4_piv_ok_85 zn4_sub_ok_12 zn4_sub_ok_13) (allBTree_node_hold zn4_piv_ok_99 zn4_sub_ok_14 zn4_sub_ok_15)))) (allBTree_node_hold zn4_piv_ok_160 (allBTree_node_hold zn4_piv_ok_133 (allBTree_node_hold zn4_piv_ok_119 (allBTree_node_hold zn4_piv_ok_112 zn4_sub_ok_16 zn4_sub_ok_17) (allBTree_node_hold zn4_piv_ok_126 zn4_sub_ok_18 zn4_sub_ok_19)) (allBTree_node_hold zn4_piv_ok_146 (allBTree_node_hold zn4_piv_ok_139 zn4_sub_ok_20 zn4_sub_ok_21) (allBTree_node_hold zn4_piv_ok_153 zn4_sub_ok_22 zn4_sub_ok_23))) (allBTree_node_hold zn4_piv_ok_187 (allBTree_node_hold zn4_piv_ok_173 (allBTree_node_hold zn4_piv_ok_166 zn4_sub_ok_24 zn4_sub_ok_25) (allBTree_node_hold zn4_piv_ok_180 zn4_sub_ok_26 zn4_sub_ok_27)) (allBTree_node_hold zn4_piv_ok_200 (allBTree_node_hold zn4_piv_ok_193 zn4_sub_ok_28 zn4_sub_ok_29) (allBTree_node_hold zn4_piv_ok_207 zn4_sub_ok_30 zn4_sub_ok_31))))) (allBTree_node_hold zn4_piv_ok_322 (allBTree_node_hold zn4_piv_ok_268 (allBTree_node_hold zn4_piv_ok_241 (allBTree_node_hold zn4_piv_ok_227 (allBTree_node_hold zn4_piv_ok_220 zn4_sub_ok_32 zn4_sub_ok_33) (allBTree_node_hold zn4_piv_ok_234 zn4_sub_ok_34 zn4_sub_ok_35)) (allBTree_node_hold zn4_piv_ok_254 (allBTree_node_hold zn4_piv_ok_247 zn4_sub_ok_36 zn4_sub_ok_37) (allBTree_node_hold zn4_piv_ok_261 zn4_sub_ok_38 zn4_sub_ok_39))) (allBTree_node_hold zn4_piv_ok_295 (allBTree_node_hold zn4_piv_ok_281 (allBTree_node_hold zn4_piv_ok_274 zn4_sub_ok_40 zn4_sub_ok_41) (allBTree_node_hold zn4_piv_ok_288 zn4_sub_ok_42 zn4_sub_ok_43)) (allBTree_node_hold zn4_piv_ok_308 (allBTree_node_hold zn4_piv_ok_301 zn4_sub_ok_44 zn4_sub_ok_45) (allBTree_node_hold zn4_piv_ok_315 zn4_sub_ok_46 zn4_sub_ok_47)))) (allBTree_node_hold zn4_piv_ok_376 (allBTree_node_hold zn4_piv_ok_349 (allBTree_node_hold zn4_piv_ok_335 (allBTree_node_hold zn4_piv_ok_328 zn4_sub_ok_48 zn4_sub_ok_49) (allBTree_node_hold zn4_piv_ok_342 zn4_sub_ok_50 zn4_sub_ok_51)) (allBTree_node_hold zn4_piv_ok_362 (allBTree_node_hold zn4_piv_ok_355 zn4_sub_ok_52 zn4_sub_ok_53) (allBTree_node_hold zn4_piv_ok_369 zn4_sub_ok_54 zn4_sub_ok_55))) (allBTree_node_hold zn4_piv_ok_403 (allBTree_node_hold zn4_piv_ok_389 (allBTree_node_hold zn4_piv_ok_382 zn4_sub_ok_56 zn4_sub_ok_57) (allBTree_node_hold zn4_piv_ok_396 zn4_sub_ok_58 zn4_sub_ok_59)) (allBTree_node_hold zn4_piv_ok_416 (allBTree_node_hold zn4_piv_ok_409 zn4_sub_ok_60 zn4_sub_ok_61) (allBTree_node_hold zn4_piv_ok_423 zn4_sub_ok_62 zn4_sub_ok_63)))))) (allBTree_node_hold zn4_piv_ok_645 (allBTree_node_hold zn4_piv_ok_537 (allBTree_node_hold zn4_piv_ok_483 (allBTree_node_hold zn4_piv_ok_456 (allBTree_node_hold zn4_piv_ok_443 (allBTree_node_hold zn4_piv_ok_436 zn4_sub_ok_64 zn4_sub_ok_65) (allBTree_node_hold zn4_piv_ok_449 zn4_sub_ok_66 zn4_sub_ok_67)) (allBTree_node_hold zn4_piv_ok_469 (allBTree_node_hold zn4_piv_ok_462 zn4_sub_ok_68 zn4_sub_ok_69) (allBTree_node_hold zn4_piv_ok_476 zn4_sub_ok_70 zn4_sub_ok_71))) (allBTree_node_hold zn4_piv_ok_510 (allBTree_node_hold zn4_piv_ok_496 (allBTree_node_hold zn4_piv_ok_489 zn4_sub_ok_72 zn4_sub_ok_73) (allBTree_node_hold zn4_piv_ok_503 zn4_sub_ok_74 zn4_sub_ok_75)) (allBTree_node_hold zn4_piv_ok_523 (allBTree_node_hold zn4_piv_ok_516 zn4_sub_ok_76 zn4_sub_ok_77) (allBTree_node_hold zn4_piv_ok_530 zn4_sub_ok_78 zn4_sub_ok_79)))) (allBTree_node_hold zn4_piv_ok_591 (allBTree_node_hold zn4_piv_ok_564 (allBTree_node_hold zn4_piv_ok_550 (allBTree_node_hold zn4_piv_ok_543 zn4_sub_ok_80 zn4_sub_ok_81) (allBTree_node_hold zn4_piv_ok_557 zn4_sub_ok_82 zn4_sub_ok_83)) (allBTree_node_hold zn4_piv_ok_577 (allBTree_node_hold zn4_piv_ok_570 zn4_sub_ok_84 zn4_sub_ok_85) (allBTree_node_hold zn4_piv_ok_584 zn4_sub_ok_86 zn4_sub_ok_87))) (allBTree_node_hold zn4_piv_ok_618 (allBTree_node_hold zn4_piv_ok_604 (allBTree_node_hold zn4_piv_ok_597 zn4_sub_ok_88 zn4_sub_ok_89) (allBTree_node_hold zn4_piv_ok_611 zn4_sub_ok_90 zn4_sub_ok_91)) (allBTree_node_hold zn4_piv_ok_631 (allBTree_node_hold zn4_piv_ok_624 zn4_sub_ok_92 zn4_sub_ok_93) (allBTree_node_hold zn4_piv_ok_638 zn4_sub_ok_94 zn4_sub_ok_95))))) (allBTree_node_hold zn4_piv_ok_753 (allBTree_node_hold zn4_piv_ok_699 (allBTree_node_hold zn4_piv_ok_672 (allBTree_node_hold zn4_piv_ok_658 (allBTree_node_hold zn4_piv_ok_651 zn4_sub_ok_96 zn4_sub_ok_97) (allBTree_node_hold zn4_piv_ok_665 zn4_sub_ok_98 zn4_sub_ok_99)) (allBTree_node_hold zn4_piv_ok_685 (allBTree_node_hold zn4_piv_ok_678 zn4_sub_ok_100 zn4_sub_ok_101) (allBTree_node_hold zn4_piv_ok_692 zn4_sub_ok_102 zn4_sub_ok_103))) (allBTree_node_hold zn4_piv_ok_726 (allBTree_node_hold zn4_piv_ok_712 (allBTree_node_hold zn4_piv_ok_705 zn4_sub_ok_104 zn4_sub_ok_105) (allBTree_node_hold zn4_piv_ok_719 zn4_sub_ok_106 zn4_sub_ok_107)) (allBTree_node_hold zn4_piv_ok_739 (allBTree_node_hold zn4_piv_ok_732 zn4_sub_ok_108 zn4_sub_ok_109) (allBTree_node_hold zn4_piv_ok_746 zn4_sub_ok_110 zn4_sub_ok_111)))) (allBTree_node_hold zn4_piv_ok_807 (allBTree_node_hold zn4_piv_ok_780 (allBTree_node_hold zn4_piv_ok_766 (allBTree_node_hold zn4_piv_ok_759 zn4_sub_ok_112 zn4_sub_ok_113) (allBTree_node_hold zn4_piv_ok_773 zn4_sub_ok_114 zn4_sub_ok_115)) (allBTree_node_hold zn4_piv_ok_793 (allBTree_node_hold zn4_piv_ok_786 zn4_sub_ok_116 zn4_sub_ok_117) (allBTree_node_hold zn4_piv_ok_800 zn4_sub_ok_118 zn4_sub_ok_119))) (allBTree_node_hold zn4_piv_ok_834 (allBTree_node_hold zn4_piv_ok_820 (allBTree_node_hold zn4_piv_ok_813 zn4_sub_ok_120 zn4_sub_ok_121) (allBTree_node_hold zn4_piv_ok_827 zn4_sub_ok_122 zn4_sub_ok_123)) (allBTree_node_hold zn4_piv_ok_847 (allBTree_node_hold zn4_piv_ok_840 zn4_sub_ok_124 zn4_sub_ok_125) (allBTree_node_hold zn4_piv_ok_854 zn4_sub_ok_126 zn4_sub_ok_127))))))) (allBTree_node_hold zn4_piv_ok_1292 (allBTree_node_hold zn4_piv_ok_1076 (allBTree_node_hold zn4_piv_ok_968 (allBTree_node_hold zn4_piv_ok_914 (allBTree_node_hold zn4_piv_ok_887 (allBTree_node_hold zn4_piv_ok_874 (allBTree_node_hold zn4_piv_ok_867 zn4_sub_ok_128 zn4_sub_ok_129) (allBTree_node_hold zn4_piv_ok_880 zn4_sub_ok_130 zn4_sub_ok_131)) (allBTree_node_hold zn4_piv_ok_900 (allBTree_node_hold zn4_piv_ok_893 zn4_sub_ok_132 zn4_sub_ok_133) (allBTree_node_hold zn4_piv_ok_907 zn4_sub_ok_134 zn4_sub_ok_135))) (allBTree_node_hold zn4_piv_ok_941 (allBTree_node_hold zn4_piv_ok_927 (allBTree_node_hold zn4_piv_ok_920 zn4_sub_ok_136 zn4_sub_ok_137) (allBTree_node_hold zn4_piv_ok_934 zn4_sub_ok_138 zn4_sub_ok_139)) (allBTree_node_hold zn4_piv_ok_954 (allBTree_node_hold zn4_piv_ok_947 zn4_sub_ok_140 zn4_sub_ok_141) (allBTree_node_hold zn4_piv_ok_961 zn4_sub_ok_142 zn4_sub_ok_143)))) (allBTree_node_hold zn4_piv_ok_1022 (allBTree_node_hold zn4_piv_ok_995 (allBTree_node_hold zn4_piv_ok_981 (allBTree_node_hold zn4_piv_ok_974 zn4_sub_ok_144 zn4_sub_ok_145) (allBTree_node_hold zn4_piv_ok_988 zn4_sub_ok_146 zn4_sub_ok_147)) (allBTree_node_hold zn4_piv_ok_1008 (allBTree_node_hold zn4_piv_ok_1001 zn4_sub_ok_148 zn4_sub_ok_149) (allBTree_node_hold zn4_piv_ok_1015 zn4_sub_ok_150 zn4_sub_ok_151))) (allBTree_node_hold zn4_piv_ok_1049 (allBTree_node_hold zn4_piv_ok_1035 (allBTree_node_hold zn4_piv_ok_1028 zn4_sub_ok_152 zn4_sub_ok_153) (allBTree_node_hold zn4_piv_ok_1042 zn4_sub_ok_154 zn4_sub_ok_155)) (allBTree_node_hold zn4_piv_ok_1062 (allBTree_node_hold zn4_piv_ok_1055 zn4_sub_ok_156 zn4_sub_ok_157) (allBTree_node_hold zn4_piv_ok_1069 zn4_sub_ok_158 zn4_sub_ok_159))))) (allBTree_node_hold zn4_piv_ok_1184 (allBTree_node_hold zn4_piv_ok_1130 (allBTree_node_hold zn4_piv_ok_1103 (allBTree_node_hold zn4_piv_ok_1089 (allBTree_node_hold zn4_piv_ok_1082 zn4_sub_ok_160 zn4_sub_ok_161) (allBTree_node_hold zn4_piv_ok_1096 zn4_sub_ok_162 zn4_sub_ok_163)) (allBTree_node_hold zn4_piv_ok_1116 (allBTree_node_hold zn4_piv_ok_1109 zn4_sub_ok_164 zn4_sub_ok_165) (allBTree_node_hold zn4_piv_ok_1123 zn4_sub_ok_166 zn4_sub_ok_167))) (allBTree_node_hold zn4_piv_ok_1157 (allBTree_node_hold zn4_piv_ok_1143 (allBTree_node_hold zn4_piv_ok_1136 zn4_sub_ok_168 zn4_sub_ok_169) (allBTree_node_hold zn4_piv_ok_1150 zn4_sub_ok_170 zn4_sub_ok_171)) (allBTree_node_hold zn4_piv_ok_1170 (allBTree_node_hold zn4_piv_ok_1163 zn4_sub_ok_172 zn4_sub_ok_173) (allBTree_node_hold zn4_piv_ok_1177 zn4_sub_ok_174 zn4_sub_ok_175)))) (allBTree_node_hold zn4_piv_ok_1238 (allBTree_node_hold zn4_piv_ok_1211 (allBTree_node_hold zn4_piv_ok_1197 (allBTree_node_hold zn4_piv_ok_1190 zn4_sub_ok_176 zn4_sub_ok_177) (allBTree_node_hold zn4_piv_ok_1204 zn4_sub_ok_178 zn4_sub_ok_179)) (allBTree_node_hold zn4_piv_ok_1224 (allBTree_node_hold zn4_piv_ok_1217 zn4_sub_ok_180 zn4_sub_ok_181) (allBTree_node_hold zn4_piv_ok_1231 zn4_sub_ok_182 zn4_sub_ok_183))) (allBTree_node_hold zn4_piv_ok_1265 (allBTree_node_hold zn4_piv_ok_1251 (allBTree_node_hold zn4_piv_ok_1244 zn4_sub_ok_184 zn4_sub_ok_185) (allBTree_node_hold zn4_piv_ok_1258 zn4_sub_ok_186 zn4_sub_ok_187)) (allBTree_node_hold zn4_piv_ok_1278 (allBTree_node_hold zn4_piv_ok_1271 zn4_sub_ok_188 zn4_sub_ok_189) (allBTree_node_hold zn4_piv_ok_1285 zn4_sub_ok_190 zn4_sub_ok_191)))))) (allBTree_node_hold zn4_piv_ok_1507 (allBTree_node_hold zn4_piv_ok_1399 (allBTree_node_hold zn4_piv_ok_1345 (allBTree_node_hold zn4_piv_ok_1318 (allBTree_node_hold zn4_piv_ok_1305 (allBTree_node_hold zn4_piv_ok_1298 zn4_sub_ok_192 zn4_sub_ok_193) (allBTree_node_hold zn4_piv_ok_1311 zn4_sub_ok_194 zn4_sub_ok_195)) (allBTree_node_hold zn4_piv_ok_1331 (allBTree_node_hold zn4_piv_ok_1324 zn4_sub_ok_196 zn4_sub_ok_197) (allBTree_node_hold zn4_piv_ok_1338 zn4_sub_ok_198 zn4_sub_ok_199))) (allBTree_node_hold zn4_piv_ok_1372 (allBTree_node_hold zn4_piv_ok_1358 (allBTree_node_hold zn4_piv_ok_1351 zn4_sub_ok_200 zn4_sub_ok_201) (allBTree_node_hold zn4_piv_ok_1365 zn4_sub_ok_202 zn4_sub_ok_203)) (allBTree_node_hold zn4_piv_ok_1385 (allBTree_node_hold zn4_piv_ok_1378 zn4_sub_ok_204 zn4_sub_ok_205) (allBTree_node_hold zn4_piv_ok_1392 zn4_sub_ok_206 zn4_sub_ok_207)))) (allBTree_node_hold zn4_piv_ok_1453 (allBTree_node_hold zn4_piv_ok_1426 (allBTree_node_hold zn4_piv_ok_1412 (allBTree_node_hold zn4_piv_ok_1405 zn4_sub_ok_208 zn4_sub_ok_209) (allBTree_node_hold zn4_piv_ok_1419 zn4_sub_ok_210 zn4_sub_ok_211)) (allBTree_node_hold zn4_piv_ok_1439 (allBTree_node_hold zn4_piv_ok_1432 zn4_sub_ok_212 zn4_sub_ok_213) (allBTree_node_hold zn4_piv_ok_1446 zn4_sub_ok_214 zn4_sub_ok_215))) (allBTree_node_hold zn4_piv_ok_1480 (allBTree_node_hold zn4_piv_ok_1466 (allBTree_node_hold zn4_piv_ok_1459 zn4_sub_ok_216 zn4_sub_ok_217) (allBTree_node_hold zn4_piv_ok_1473 zn4_sub_ok_218 zn4_sub_ok_219)) (allBTree_node_hold zn4_piv_ok_1493 (allBTree_node_hold zn4_piv_ok_1486 zn4_sub_ok_220 zn4_sub_ok_221) (allBTree_node_hold zn4_piv_ok_1500 zn4_sub_ok_222 zn4_sub_ok_223))))) (allBTree_node_hold zn4_piv_ok_1615 (allBTree_node_hold zn4_piv_ok_1561 (allBTree_node_hold zn4_piv_ok_1534 (allBTree_node_hold zn4_piv_ok_1520 (allBTree_node_hold zn4_piv_ok_1513 zn4_sub_ok_224 zn4_sub_ok_225) (allBTree_node_hold zn4_piv_ok_1527 zn4_sub_ok_226 zn4_sub_ok_227)) (allBTree_node_hold zn4_piv_ok_1547 (allBTree_node_hold zn4_piv_ok_1540 zn4_sub_ok_228 zn4_sub_ok_229) (allBTree_node_hold zn4_piv_ok_1554 zn4_sub_ok_230 zn4_sub_ok_231))) (allBTree_node_hold zn4_piv_ok_1588 (allBTree_node_hold zn4_piv_ok_1574 (allBTree_node_hold zn4_piv_ok_1567 zn4_sub_ok_232 zn4_sub_ok_233) (allBTree_node_hold zn4_piv_ok_1581 zn4_sub_ok_234 zn4_sub_ok_235)) (allBTree_node_hold zn4_piv_ok_1601 (allBTree_node_hold zn4_piv_ok_1594 zn4_sub_ok_236 zn4_sub_ok_237) (allBTree_node_hold zn4_piv_ok_1608 zn4_sub_ok_238 zn4_sub_ok_239)))) (allBTree_node_hold zn4_piv_ok_1669 (allBTree_node_hold zn4_piv_ok_1642 (allBTree_node_hold zn4_piv_ok_1628 (allBTree_node_hold zn4_piv_ok_1621 zn4_sub_ok_240 zn4_sub_ok_241) (allBTree_node_hold zn4_piv_ok_1635 zn4_sub_ok_242 zn4_sub_ok_243)) (allBTree_node_hold zn4_piv_ok_1655 (allBTree_node_hold zn4_piv_ok_1648 zn4_sub_ok_244 zn4_sub_ok_245) (allBTree_node_hold zn4_piv_ok_1662 zn4_sub_ok_246 zn4_sub_ok_247))) (allBTree_node_hold zn4_piv_ok_1696 (allBTree_node_hold zn4_piv_ok_1682 (allBTree_node_hold zn4_piv_ok_1675 zn4_sub_ok_248 zn4_sub_ok_249) (allBTree_node_hold zn4_piv_ok_1689 zn4_sub_ok_250 zn4_sub_ok_251)) (allBTree_node_hold zn4_piv_ok_1709 (allBTree_node_hold zn4_piv_ok_1702 zn4_sub_ok_252 zn4_sub_ok_253) (allBTree_node_hold zn4_piv_ok_1716 zn4_sub_ok_254 zn4_sub_ok_255))))))))

theorem zn4_tree_ok : allBTree zn4_checkP zn4_tree = true :=
  holdTrue_elim zn4_tree_hold

def zn4_coats1 : List (List SylZ) := [
  [.x .x1],
  [.x .x2],
  [.x .x3],
  [.y .y1],
  [.y .y2],
  [.y .y3],
  [.y .y4],
  []
]

private theorem zn4_coats1_cov_hold : HoldTrue (allList (fun G => memList eqWordZ G zn4_coats1) (coatsUpToZFast 4 1)) := .mk rfl

def zn4_stageM1 : Bool :=
  all12 (fun i => allList (fun G =>
    strictRedConjZ4 G (rotRZFast 4 i) (fun A =>
      memList eqWordZ A zn4_ms1)) zn4_coats1)
private theorem zn4_stageM1_hold : HoldTrue zn4_stageM1 := .mk rfl

private theorem zn4_stageP_hold : HoldTrue (zn4_pairInTree zn4_tree zn4_ms1 zn4_ms1) := .mk rfl

theorem zn4_master_spec {i j u : Nat} (hi : i < 12) (hj : j < 12) (hu : u < 12)
    {G₁ G₂ G₃ : List SylZ}
    (hG₁ : G₁ ∈ coatsUpToZFast 4 1)
    (hG₂ : G₂ ∈ coatsUpToZFast 4 1)
    (hG₃ : G₃ ∈ coatsUpToZFast 4 1) :
    let F₁ := redZFast 4 (G₁ ++ rotRZFast 4 i ++ revInvZ 4 G₁)
    let F₂ := redZFast 4 (G₂ ++ rotRZFast 4 j ++ revInvZ 4 G₂)
    let F₃ := redZFast 4 (G₃ ++ rotRZFast 4 u ++ revInvZ 4 G₃)
    okFinalZn4 (cycRedZFast 4 (redZFast 4 (redZFast 4 (F₁ ++ F₂) ++ F₃))) = true := by
  intro F₁ F₂ F₃
  have hG₁' : G₁ ∈ zn4_coats1 := memList_mem eqWordZ_sound (allList_mem (fun X => memList eqWordZ X zn4_coats1) (holdTrue_elim zn4_coats1_cov_hold) hG₁)
  have hG₂' : G₂ ∈ zn4_coats1 := memList_mem eqWordZ_sound (allList_mem (fun X => memList eqWordZ X zn4_coats1) (holdTrue_elim zn4_coats1_cov_hold) hG₂)
  have hG₃' : G₃ ∈ zn4_coats1 := memList_mem eqWordZ_sound (allList_mem (fun X => memList eqWordZ X zn4_coats1) (holdTrue_elim zn4_coats1_cov_hold) hG₃)
  have hF₁b := allList_mem _ (all12_true_imp (holdTrue_elim zn4_stageM1_hold) hi) hG₁'; rw [strictRedConjZ4_eq] at hF₁b
  have hF₂b := allList_mem _ (all12_true_imp (holdTrue_elim zn4_stageM1_hold) hj) hG₂'; rw [strictRedConjZ4_eq] at hF₂b
  have hF₃b := allList_mem _ (all12_true_imp (holdTrue_elim zn4_stageM1_hold) hu) hG₃'; rw [strictRedConjZ4_eq] at hF₃b
  exact zn4_pair_sound okFinalZn4Fast_eq zn4_ms1 zn4_tree_ok (holdTrue_elim zn4_stageP_hold)
    (holdTrue_elim zn4_ms1_props_hold) (holdTrue_elim zn4_ms1_props_hold)
    (memList_mem eqWordZ_sound hF₁b) (memList_mem eqWordZ_sound hF₂b) (memList_mem eqWordZ_sound hF₃b)

end Dec01.AK4ZnFiniteChecks
