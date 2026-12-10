-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Words.Palindromes.FridPrefix.FridPrefixPalindromicLength

private theorem fridTargetWord_eq (q : ℕ) :
    fridFibonacciWord q = D5.S0.Tower.GoldenGapWord.fibWord q := by
  induction q with
  | zero => rfl
  | succ q ih =>
      change (fridFibonacciWord q).flatMap fridFibonacciSubstitution =
        (D5.S0.Tower.GoldenGapWord.fibWord q).flatMap D5.S0.Tower.GoldenGapWord.subst
      exact congrArg (fun word => word.flatMap fridFibonacciSubstitution) ih

private theorem fridTargetPrefix_eq (n : ℕ) :
    fridFibonacciPrefix n = D5.S1.Words.goldenFactor n 0 := by
  unfold fridFibonacciPrefix D5.S1.Words.goldenFactor
  apply congrArg List.ofFn
  funext i
  have hi := D5.S1.Words.index_lt_diagonal_level (i : ℕ)
  simpa only [Nat.zero_add, fridFibonacciLetter, fridTargetWord_eq, dif_pos hi] using
    (D5.S1.Words.goldenWord_eq_fibWord_get (i : ℕ) (i : ℕ) hi).symm

private theorem fridTargetValue_eq (digits : List (Fin 2)) :
    fridFibonacciValue digits =
      (D5.S1.Digit.GoldenBase4IntervalMachine.fibPair digits).1 := by
  induction digits with
  | nil => rfl
  | cons digit digits ih =>
      change digit.val * Nat.fib (digits.length + 2) + fridFibonacciValue digits =
        digit.val * Nat.fib (digits.length + 2) +
          (D5.S1.Digit.GoldenBase4IntervalMachine.fibPair digits).1
      rw [ih]

private theorem fridTargetLength_eq (k : ℕ) :
    fridPrefixLength k = D5.S1.Words.FridPrefix.N k := by
  simpa only [fridPrefixLength, D5.S1.Words.FridPrefix.N, D5.S1.Words.Powers.wordPower] using
    fridTargetValue_eq ((List.replicate (2 * k - 1) [1, 0, 0]).flatten ++ [1, 0, 1])

open D5.S1.Words D5.S1.Words.FridPrefix in
theorem wishpool_solution : wishpool_target_prop := by
  intro k hk pieces hWord hPal
  rw [fridTargetLength_eq, fridTargetPrefix_eq] at hWord
  have hFactors : PalFactors (goldenFactor (N k) 0) pieces.length :=
    ⟨pieces, hWord, rfl, hPal⟩
  classical
  have hMin : PL (goldenFactor (N k) 0) ≤ pieces.length := by
    unfold PL
    exact Nat.find_le hFactors
  have hExact : PL (goldenFactor (N k) 0) = 2 * k + 1 :=
    D5.S1.Words.FridPrefix.result k hk
  rw [hExact] at hMin
  exact Nat.lt_of_succ_le hMin
