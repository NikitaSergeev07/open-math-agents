import Mathlib

/-!
# Knuth's one-four conjecture (cited in OEIS A242465)

Sources: https://oeis.org/A242465 and https://www.jstor.org/stable/2689238
Credit: @NikitaSergeev07

This is the single-four conjecture cited in the entry, not the entry's
three-fours expression-length function. Only square root, floor, and
factorial may be applied. Factorial is applied only to natural values.
-/

namespace OMA.S_oeis_a242465

inductive FromFour : ℝ → Prop
  | four : FromFour 4
  | sqrt {x : ℝ} (h : FromFour x) : FromFour (Real.sqrt x)
  | floor {x : ℝ} (h : FromFour x) : FromFour ((⌊x⌋ : ℤ) : ℝ)
  | factorial {n : ℕ} (h : FromFour (n : ℝ)) : FromFour (n.factorial : ℝ)

/-- Every positive integer can be represented starting from one four. -/
theorem main : ∀ n : ℕ, 0 < n → FromFour (n : ℝ) := by
  sorry

end OMA.S_oeis_a242465
