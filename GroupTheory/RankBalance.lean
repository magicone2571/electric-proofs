import FibonacciBound

/-! Rank changes count additions and deletions in any tagged stable walk. -/
namespace RankBalance

open AC Bluepug Function Matrix

open FibonacciBound

theorem S6_rank_balance {ts : List StableTag} {P Q : Presentation}
    (hw : TaggedStableWalk ts P Q) :
    Q.1 + ts.count .destab = P.1 + ts.count .stab := by
  induction hw with
  | nil P => simp
  | cons hs _ ih =>
    cases hs <;> (
      dsimp only at ih ⊢
      simp only [List.count_cons, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (StableTag.inv == .destab) = false by rfl,
        show (StableTag.inv == .stab) = false by rfl,
        show (StableTag.mul == .destab) = false by rfl,
        show (StableTag.mul == .stab) = false by rfl,
        show (StableTag.conj == .destab) = false by rfl,
        show (StableTag.conj == .stab) = false by rfl,
        show (StableTag.stab == .destab) = false by rfl,
        show (StableTag.destab == .stab) = false by rfl]
      omega)

theorem S6_rank2_to_empty {ts : List StableTag} {R : Relators 2} {E : Relators 0}
    (hw : TaggedStableWalk ts ⟨2, R⟩ ⟨0, E⟩) :
    ts.count .destab = ts.count .stab + 2 := by
  have hb := S6_rank_balance hw
  dsimp only at hb
  omega

end RankBalance
