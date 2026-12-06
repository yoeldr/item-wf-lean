module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic

/-!
# Problem Classes, First-Order Methods, and Minimax Risk (Section 2 — Definitions Only)

This file contains the pure mathematical definitions from Section 2 of *Exact oracle complexity for
function-value suboptimality under weighted initial conditions*
([arXiv:2609.33360](https://arxiv.org/abs/2609.33360)), in exact paper order and with no proofs
or tactics:

* `IsSmoothStronglyConvex μ L f`: the function class `ℱ_{μ,L}(ℝ^d)` of differentiable,
  `μ`-strongly convex functions on `ℝ^d` with `L`-Lipschitz continuous gradient.
* `ProblemInstance d` and the three standard problem classes:
  `distanceClass` (`𝒫^{μ,L}_{x,R}`), `functionValueClass` (`𝒫^{μ,L}_{f,R}`), and
  `gradientClass` (`𝒫^{μ,L}_{g,R}`).
* `WeightVector`, `WeightVector.IsSimplex` (Eq. (2.2)), vertices `w^x`, `w^f`, `w^g`, and the
  weighted problem class `weightedClass μ L w R d` (`𝒫^{μ,L}_{w,R}(ℝ^d)`, Eq. (2.1)).
* `FirstOrderMethod N d`: deterministic first-order methods `𝒜_{N,d}` making `N` oracle calls
  starting at `x₀`.
* `worstCaseRisk` and `minimaxRisk`: the deterministic minimax risk `mathscr{R}_N(𝒫)` (Eq. (2.3)),
  valued in the extended real numbers `EReal` (`[-∞, +∞]`).

## Reading guide for non-Lean experts

* `EuclideanSpace ℝ (Fin d)` denotes `ℝ^d` with the standard Euclidean inner product and norm `‖·‖`.
* `∇ f x` denotes the gradient of `f` at `x`.
* `EReal` is the extended real line `[-∞, +∞]`; a real number `c : ℝ` is embedded as `(c : EReal)`
  and `+∞` is written `⊤`. Using `EReal` guarantees that a method with unbounded worst-case error
  has risk `+∞` rather than a sentinel value.
* `⨅` and `⨆` denote infimum and supremum over an index.
-/

@[expose] public section

open scoped Gradient

namespace WeightedOracleComplexity

/-! ### Function class `ℱ_{μ,L}(ℝ^d)` and minimizers -/

/-- A function `f : ℝ^d → ℝ` belongs to `ℱ_{μ,L}(ℝ^d)` if it is differentiable everywhere,
`μ`-strongly convex (ordinary convexity when `μ = 0`), and has an `L`-Lipschitz gradient. -/
structure IsSmoothStronglyConvex {d : ℕ} (μ L : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- `f` is Fréchet differentiable at every point of `ℝ^d`. -/
  differentiable : Differentiable ℝ f
  /-- `f` is `μ`-strongly convex on all of `ℝ^d`:
  equivalently, `x ↦ f(x) - (μ / 2) ‖x‖^2` is convex. -/
  strongConvex : StrongConvexOn Set.univ μ f
  /-- The gradient `∇ f` is `L`-Lipschitz continuous: `‖∇ f(x) - ∇ f(y)‖ ≤ L ‖x - y‖`. -/
  lipschitzGrad : ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖

/-- `IsMinimizer f xStar` means that `xStar` is a global minimizer of `f`: `xStar ∈ argmin f`. -/
def IsMinimizer {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x, f xStar ≤ f x

/-- The global minimum value `f_* := inf_{x ∈ ℝ^d} f(x)`.
Whenever `f` attains its minimum at `xStar`, we have `minValue f = f xStar`. -/
noncomputable def minValue {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ⨅ x, f x

/-! ### Problem instances and the three standard problem classes -/

/-- A problem instance on `ℝ^d`: an objective function `f : ℝ^d → ℝ` together with
a prescribed initial point `x₀ ∈ ℝ^d`. -/
structure ProblemInstance (d : ℕ) where
  /-- The objective function `f : ℝ^d → ℝ`. -/
  f : EuclideanSpace ℝ (Fin d) → ℝ
  /-- The prescribed initial point `x₀ ∈ ℝ^d`. -/
  x₀ : EuclideanSpace ℝ (Fin d)

/-- The function-value suboptimality `f(y) - f_*` of a candidate point `y ∈ ℝ^d`. -/
noncomputable def ProblemInstance.suboptimality {d : ℕ} (p : ProblemInstance d)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p.f y - minValue p.f

/-- The standard initial-distance class `𝒫^{μ,L}_{x,R}(ℝ^d)`:
`f ∈ ℱ_{μ,L}(ℝ^d)` with `‖x₀ - x_*‖ ≤ R` for some minimizer `x_*`. -/
def distanceClass (μ L R : ℝ) (d : ℕ) : Set (ProblemInstance d) :=
  { p | IsSmoothStronglyConvex μ L p.f ∧
    ∃ xStar, IsMinimizer p.f xStar ∧ ‖p.x₀ - xStar‖ ≤ R }

/-- The standard initial function-value suboptimality class `𝒫^{μ,L}_{f,R}(ℝ^d)`:
`f ∈ ℱ_{μ,L}(ℝ^d)` attaining its minimum with `f(x₀) - f_* ≤ R`. -/
def functionValueClass (μ L R : ℝ) (d : ℕ) : Set (ProblemInstance d) :=
  { p | IsSmoothStronglyConvex μ L p.f ∧
    ∃ xStar, IsMinimizer p.f xStar ∧ p.f p.x₀ - p.f xStar ≤ R }

/-- The standard initial-gradient class `𝒫^{μ,L}_{g,R}(ℝ^d)`:
`f ∈ ℱ_{μ,L}(ℝ^d)` attaining its minimum with `‖∇ f(x₀)‖ ≤ R`. -/
def gradientClass (μ L R : ℝ) (d : ℕ) : Set (ProblemInstance d) :=
  { p | IsSmoothStronglyConvex μ L p.f ∧
    (∃ xStar, IsMinimizer p.f xStar) ∧ ‖∇ p.f p.x₀‖ ≤ R }

/-! ### Weight vectors, weighted problem class (Eq. (2.1)), and the simplex (Eq. (2.2)) -/

/-- A triple of weights `w = (w_x, w_f, w_g)` combining initial squared distance,
initial function-value suboptimality, and initial squared gradient norm. -/
@[ext]
structure WeightVector where
  /-- Weight `w_x` on the initial squared distance `‖x₀ - x_*‖^2`. -/
  x : ℝ
  /-- Weight `w_f` on the scaled initial suboptimality `(2 / L) (f(x₀) - f_*)`. -/
  f : ℝ
  /-- Weight `w_g` on the scaled initial squared gradient norm `(1 / L^2) ‖∇ f(x₀)‖^2`. -/
  g : ℝ

/-- The weighted problem class `𝒫^{μ,L}_{w,R}(ℝ^d)` (Eq. (2.1)):
instances `(f, x₀)` with `f ∈ ℱ_{μ,L}(ℝ^d)` attaining its minimum at some `x_*` such that
`w_x ‖x₀ - x_*‖^2 + (2 w_f / L) (f(x₀) - f(x_*)) + (w_g / L^2) ‖∇ f(x₀)‖^2 ≤ R^2`. -/
def weightedClass (μ L : ℝ) (w : WeightVector) (R : ℝ) (d : ℕ) : Set (ProblemInstance d) :=
  { p | IsSmoothStronglyConvex μ L p.f ∧
    ∃ xStar, IsMinimizer p.f xStar ∧
      w.x * ‖p.x₀ - xStar‖ ^ 2
        + (2 * w.f / L) * (p.f p.x₀ - p.f xStar)
        + (w.g / L ^ 2) * ‖∇ p.f p.x₀‖ ^ 2 ≤ R ^ 2 }

namespace WeightVector

/-- The simplex normalization conditions (Eq. (2.2)):
`w_x, w_f, w_g ≥ 0` and `w_x + w_f + w_g = 1`. -/
def IsSimplex (w : WeightVector) : Prop :=
  0 ≤ w.x ∧ 0 ≤ w.f ∧ 0 ≤ w.g ∧ w.x + w.f + w.g = 1

/-- The initial-distance vertex `w^x = (1, 0, 0)`. -/
def wx : WeightVector := ⟨1, 0, 0⟩

/-- The initial function-value vertex `w^f = (0, 1, 0)`. -/
def wf : WeightVector := ⟨0, 1, 0⟩

/-- The initial-gradient vertex `w^g = (0, 0, 1)`. -/
def wg : WeightVector := ⟨0, 0, 1⟩

end WeightVector

/-! ### First-order oracles and deterministic methods `𝒜_{N,d}` -/

/-- The output `(f(x), ∇ f(x))` of a first-order oracle queried at a point `x ∈ ℝ^d`. -/
abbrev OracleAnswer (d : ℕ) := ℝ × EuclideanSpace ℝ (Fin d)

/-- The first-order oracle `𝒪_f(x) = (f(x), ∇ f(x))` of a function `f : ℝ^d → ℝ`. -/
noncomputable def firstOrderOracle {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : OracleAnswer d :=
  (f x, ∇ f x)

/-- A deterministic first-order method in `𝒜_{N,d}` making `N` oracle calls on `ℝ^d`,
querying first at the prescribed initial point `x₀`.

* Query `0` is always the prescribed initial point `x₀`.
* For each step `k` with `1 ≤ k < N`, the method chooses its next query point deterministically
  from `x₀` and the `k` oracle answers observed so far.
* After receiving all `N` oracle answers, the method returns `output x₀ answers ∈ ℝ^d`.

Any deterministic method making *at most* `N` calls (including adaptive stopping) has the same
input-output behavior as a member of `FirstOrderMethod N d` obtained by padding unused calls with
dummy queries and ignoring their answers in `output`. -/
structure FirstOrderMethod (N d : ℕ) where
  /-- Rule choosing query `k` (for `1 ≤ k < N`) from `x₀` and the first `k` oracle answers. -/
  nextQuery : (k : ℕ) → 1 ≤ k → k < N →
    EuclideanSpace ℝ (Fin d) → (Fin k → OracleAnswer d) → EuclideanSpace ℝ (Fin d)
  /-- Rule producing the final output from `x₀` and all `N` oracle answers. -/
  output : EuclideanSpace ℝ (Fin d) → (Fin N → OracleAnswer d) → EuclideanSpace ℝ (Fin d)

namespace FirstOrderMethod

/-- The sequence of the first `k` oracle answers (`k ≤ N`) obtained by running method `M`
against a first-order oracle `oracle` starting from `x₀`. -/
def answers {N d : ℕ} (M : FirstOrderMethod N d)
    (oracle : EuclideanSpace ℝ (Fin d) → OracleAnswer d)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (k : ℕ) → k ≤ N → (Fin k → OracleAnswer d)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let hist := M.answers oracle x₀ k (Nat.le_of_succ_le hk)
    let query :=
      if h0 : k = 0 then x₀
      else M.nextQuery k (Nat.pos_of_ne_zero h0) hk x₀ hist
    Fin.snoc hist (oracle query)

/-- Run method `M` against `oracle` starting from `x₀`, returning its final output in `ℝ^d`. -/
def run {N d : ℕ} (M : FirstOrderMethod N d)
    (oracle : EuclideanSpace ℝ (Fin d) → OracleAnswer d)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  M.output x₀ (M.answers oracle x₀ N le_rfl)

/-- The trivial method that returns the initial point `x₀` (ignoring all oracle answers). -/
def returnInitial (N d : ℕ) : FirstOrderMethod N d where
  nextQuery _ _ _ x₀ _ := x₀
  output x₀ _ := x₀

end FirstOrderMethod

/-! ### Worst-case risk and minimax risk (Eq. (2.3)) -/

/-- The worst-case function-value suboptimality of a method `M ∈ 𝒜_{N,d}` on a problem class `P`,
valued in `EReal` (`[-∞, +∞]`):
`sup_{(𝒪_f, x₀) ∈ P} (f(M(𝒪_f, x₀)) - f_*)`. -/
noncomputable def worstCaseRisk {N d : ℕ} (M : FirstOrderMethod N d)
    (P : Set (ProblemInstance d)) : EReal :=
  ⨆ p ∈ P, ((p.suboptimality (M.run (firstOrderOracle p.f) p.x₀) : ℝ) : EReal)

/-- The deterministic `N`-query minimax risk of a problem class `P` (Eq. (2.3)):
`mathscr{R}_N(P) := inf_{M ∈ 𝒜_{N,d}} sup_{(𝒪_f, x₀) ∈ P} (f(M(𝒪_f, x₀)) - f_*)`. -/
noncomputable def minimaxRisk (N : ℕ) {d : ℕ} (P : Set (ProblemInstance d)) : EReal :=
  ⨅ M : FirstOrderMethod N d, worstCaseRisk M P

end WeightedOracleComplexity
