import PrimitiveShort

/-! Run with `lake env lean ShortWordCount.lean` from the Electric public proofs checkout. -/

namespace ShortWordCount
open PrimitiveShort

/-- Enumerate ordinary freely reduced words, including conjugates with inverse end letters. -/
def candidates := (wordsUpTo 4).filter fun w =>
  isReducedLW w && decide (Nat.gcd (expSumLW 0 w).natAbs (expSumLW 1 w).natAbs = 1)

theorem count_by_length :
    ([0, 1, 2, 3, 4].map fun n => (candidates.filter fun w => w.length == n).length)
      = [0, 4, 8, 32, 48] := by decide +kernel

theorem total : candidates.length = 92 := by decide +kernel

end ShortWordCount
