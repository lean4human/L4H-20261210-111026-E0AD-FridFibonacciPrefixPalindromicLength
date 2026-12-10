import Mathlib

/-- The Fibonacci substitution, with `true` for a and `false` for b. -/
def fridFibonacciSubstitution : Bool → List Bool
  | true => [true, false]
  | false => [true]

/-- The substitution iterates starting from a. -/
def fridFibonacciWord : ℕ → List Bool
  | 0 => [true]
  | q + 1 => (fridFibonacciWord q).flatMap fridFibonacciSubstitution

/-- The zero-based letter at index i is already present in iterate i. -/
def fridFibonacciLetter (i : ℕ) : Bool :=
  if h : i < (fridFibonacciWord i).length then
    (fridFibonacciWord i).get ⟨i, h⟩
  else false

/-- The first n letters of the infinite Fibonacci word. -/
def fridFibonacciPrefix (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => fridFibonacciLetter i

/-- Evaluate digits listed most significant first, with rightmost weights 1, 2, 3, 5, and so on. -/
def fridFibonacciValue : List (Fin 2) → ℕ
  | [] => 0
  | digit :: digits => digit.val * Nat.fib (digits.length + 2) + fridFibonacciValue digits

/-- The numeral with 2k−1 copies of 100 followed by 101. -/
def fridPrefixLength (k : ℕ) : ℕ :=
  fridFibonacciValue ((List.replicate (2 * k - 1) [1, 0, 0]).flatten ++ [1, 0, 1])

/-- Frid's Conjecture 2. Every palindromic factorization of the specified prefix has more than 2k pieces. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ pieces : List (List Bool),
    pieces.flatten = fridFibonacciPrefix (fridPrefixLength k) →
    (∀ p ∈ pieces, p ≠ [] ∧ List.Palindrome p) →
    2 * k < pieces.length
