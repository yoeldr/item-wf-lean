module

public import Mathlib.Analysis.Real.Sqrt
public import WeightedOracleComplexity.Definitions.ProblemClass

/-!
# Paired Backward Sequence, Risk Coefficient, and Matching Residual (Definitions Only)

This file contains the pure scalar definitions from Section 2.1 and Sections 4.2–4.3 of
[arXiv:2609.33360](https://arxiv.org/abs/2609.33360), in exact paper order and with no proofs
or tactics:

* **Section 2.1 (Definition 2.1)**: `backwardStep`, `backwardPair`, `seqA`, `seqB`, `seqC`, `seqD`
  (Eqs. (2.4)–(2.6)), and `IsOrderedRadius` / `orderedRadii` (`𝒪_N(q)`, Eq. (2.7)).
* **Section 2.1 (Definition 2.2)**: `inducedRadiusSq`, `inducedRadius` (`r_{η,w}`, Eq. (2.8)),
  and `IsRiskCoefficient` (Eq. (2.9)).
* **Section 4.2 (Definition 4.5)**: `matchingResidual` (`H_w(η)`, Eq. (4.4)).
* **Section 4.3 (Eq. (4.6))**: `boundaryC` (`c_1 = b_1 + √((1 - q) η)`) and `itemwfC`.
-/

@[expose] public section

namespace WeightedOracleComplexity

/-! ### Paired backward sequence (Definition 2.1) -/

/-- One backward recurrence step (Definition 2.1, Eqs. (2.5)–(2.6)):
mapping `(a_k, b_k)` to `(a_{k-1}, b_{k-1})` via
`c_k = √((1 - a_k)(1 + q̄ + q a_k))`, `d_k = q̄ + q a_k`,
`a_{k-1} = d_k a_k + c_k b_k`, and `b_{k-1} = -q c_k a_k + d_k b_k`, where `q̄ = 1 - q`. -/
noncomputable def backwardStep (q : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let a := p.1
  let b := p.2
  let qBar := 1 - q
  let c := Real.sqrt ((1 - a) * (1 + qBar + q * a))
  let d := qBar + q * a
  (d * a + c * b, -q * c * a + d * b)

/-- The pair `(a_k(r), b_k(r))` at index `k` (`1 ≤ k ≤ N`) of the paired backward sequence
associated with radius `r` and condition ratio `q = μ / L` (Definition 2.1).

Starting from the terminal values `(a_N, b_N) = (r, √(1 - q) * r)` (Eq. (2.4)),
`backwardStep q` is applied `N - k` times. -/
noncomputable def backwardPair (N : ℕ) (q r : ℝ) (k : ℕ) : ℝ × ℝ :=
  (backwardStep q)^[N - k] (r, Real.sqrt (1 - q) * r)

/-- First coordinate `a_k(r)` of the paired backward sequence (`1 ≤ k ≤ N`). -/
noncomputable def seqA (N : ℕ) (q r : ℝ) (k : ℕ) : ℝ :=
  (backwardPair N q r k).1

/-- Second coordinate `b_k(r)` of the paired backward sequence (`1 ≤ k ≤ N`). -/
noncomputable def seqB (N : ℕ) (q r : ℝ) (k : ℕ) : ℝ :=
  (backwardPair N q r k).2

/-- Recurrence coefficient `c_k(r) := √((1 - a_k(r))(1 + (1 - q) + q a_k(r)))` for `2 ≤ k ≤ N`
(Eq. (2.5)). -/
noncomputable def seqC (N : ℕ) (q r : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((1 - seqA N q r k) * (1 + (1 - q) + q * seqA N q r k))

/-- Recurrence coefficient `d_k(r) := (1 - q) + q a_k(r)` for `1 ≤ k ≤ N` (Eqs. (2.5), (4.6)). -/
noncomputable def seqD (N : ℕ) (q r : ℝ) (k : ℕ) : ℝ :=
  (1 - q) + q * seqA N q r k

/-- `IsOrderedRadius N q r` means that `r ∈ 𝒪_N(q)` (Definition 2.1, Eq. (2.7)):
`r ∈ (0, 1)`, every square root in the backward recurrence is well defined through `k = 1`,
`1 > a_1 > a_2 > ... > a_N > 0`, and `b_1 > 0`. -/
def IsOrderedRadius (N : ℕ) (q r : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧
  (∀ k, 2 ≤ k → k ≤ N → 0 ≤ (1 - seqA N q r k) * (1 + (1 - q) + q * seqA N q r k)) ∧
  seqA N q r 1 < 1 ∧
  (∀ k, 1 ≤ k → k < N → seqA N q r (k + 1) < seqA N q r k) ∧
  0 < seqA N q r N ∧
  0 < seqB N q r 1

/-- The set `𝒪_N(q) ⊆ (0, 1)` of radii whose paired backward sequence is ordered. -/
def orderedRadii (N : ℕ) (q : ℝ) : Set ℝ :=
  { r | IsOrderedRadius N q r }

/-! ### Induced radius and risk coefficient (Definition 2.2) -/

/-- The induced squared radius `r_{η,w}^2 := q + η ((1 - q) w_x - q w_f)` (Eq. (2.8)). -/
def inducedRadiusSq (q : ℝ) (w : WeightVector) (η : ℝ) : ℝ :=
  q + η * ((1 - q) * w.x - q * w.f)

/-- The induced radius `r_{η,w} := √(r_{η,w}^2)` whenever `r_{η,w}^2 > 0` (Definition 2.2). -/
noncomputable def inducedRadius (q : ℝ) (w : WeightVector) (η : ℝ) : ℝ :=
  Real.sqrt (inducedRadiusSq q w η)

/-- `IsRiskCoefficient N q w η` says that `η` is a *risk coefficient for `w`* (Definition 2.2):
1. `η ≥ 0`,
2. `r_{η,w}^2 > 0`,
3. `r_{η,w} ∈ 𝒪_N(q)`, and
4. the matching equation `a_1 + η (w_x + w_f) + √(η / (1 - q)) * b_1 = 1` holds (Eq. (2.9)). -/
def IsRiskCoefficient (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ) : Prop :=
  0 ≤ η ∧
  0 < inducedRadiusSq q w η ∧
  IsOrderedRadius N q (inducedRadius q w η) ∧
  seqA N q (inducedRadius q w η) 1
    + η * (w.x + w.f)
    + Real.sqrt (η / (1 - q)) * seqB N q (inducedRadius q w η) 1 = 1

/-! ### Matching residual (Definition 4.5) and boundary coefficient `c_1` (Eq. (4.6)) -/

/-- The matching residual `H_w(η) := 1 - a_1 - η (w_x + w_f) - √(η / (1 - q)) * b_1`
(Definition 4.5, Eq. (4.4)), where `(a_1, b_1)` is the first pair of the backward sequence
associated with `r_{η,w}`. -/
noncomputable def matchingResidual (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ) : ℝ :=
  let r := inducedRadius q w η
  1 - seqA N q r 1 - η * (w.x + w.f) - Real.sqrt (η / (1 - q)) * seqB N q r 1

/-- The initial boundary coefficient `c_1 := b_1(r_{η,w}) + √((1 - q) η)` (Eq. (4.6)). -/
noncomputable def boundaryC (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ) : ℝ :=
  seqB N q (inducedRadius q w η) 1 + Real.sqrt ((1 - q) * η)

/-- Combined sequence of coefficients `c_k` (`1 ≤ k ≤ N`) used by ITEM-wf (Algorithm 1):
`c_1 = b_1 + √((1 - q) η)` at `k = 1`, and `c_k = √((1 - a_k)(1 + (1 - q) + q a_k))`
for `2 ≤ k ≤ N`. -/
noncomputable def itemwfC (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then boundaryC N q w η
  else seqC N q (inducedRadius q w η) k

end WeightedOracleComplexity
