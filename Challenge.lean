module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.UnitInterval

@[expose] public section

open Topology Filter Real unitInterval Polynomial

namespace VoronovskajaTypeFormula

/-- Cumulative sum `J_{n,k}(x) = ∑_{j=k}^n p_{n,j}(x)`. -/
noncomputable def bernsteinTail (n k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc k n, bernsteinPolynomial ℝ n j

/-- Bézier-type Bernstein operator `B_{n,α} f(x)`. -/
noncomputable def bezierBernstein (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    f (k / n) * ((bernsteinTail n k).eval x ^ α - (bernsteinTail n (k + 1)).eval x ^ α)

/--
Classical Voronovskaja theorem (`α = 1`): for `f ∈ C^2([0, 1])` and `x ∈ [0, 1]`,
`n * (B_{n, 1} f(x) - f(x)) → (1 / 2) * x * (1 - x) * f''(x)` as `n → ∞`.
-/
theorem voronovskaja_theorem.bernstein_operators
    (f : ℝ → ℝ) (x : ℝ) (hx : x ∈ I)
    (hf : ContDiffOn ℝ 2 f I) :
    let f'' : ℝ := iteratedDerivWithin 2 f I x
    Tendsto (fun (n : ℕ) => (n : ℝ) * (bezierBernstein n 1 f x - f x))
    atTop
    (𝓝 ((1 / 2) * x * (1 - x) * f'')) := by
  sorry

end VoronovskajaTypeFormula
