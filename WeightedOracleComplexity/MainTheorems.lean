module

public import WeightedOracleComplexity.Proofs.ExactMinimax
public import WeightedOracleComplexity.Proofs.Specializations

/-!
# Main Theorems of *Exact Oracle Complexity Under Weighted Initial Conditions*

This file presents every headline theorem and specialization of
[arXiv:2609.33360](https://arxiv.org/abs/2609.33360) in **paper order** and in a single,
self-contained location, with **no proof tactics**: each proof is a one-line delegation into
`WeightedOracleComplexity/Proofs/`. All mathematical definitions live separately in
`WeightedOracleComplexity/Definitions/`.

## Contents (in paper order)

### Main exact minimax characterization (Section 2)
* `exact_weighted_minimax_risk` (**Theorem 2.3**, `T:intro-main`)

### Three core components of the proof (Sections 4–6)
* `exists_riskCoefficient` (**Proposition 4.7**, `P:mixed-existence`)
* `lower_bound_of_nonneg_residual` (**Theorem 5.4**, `T:mixed-realization`)
* `itemwf_upper_bound` (**Theorem 6.5**, `T:itemw-performance`)

### Specializations across the weight simplex (Table 1 & Appendix B)
* `distance_class_exact_minimax_risk` (initial-distance class, `w = w^x`)
* `convex_weighted_riskCoefficient`, `convex_weighted_exact_minimax_risk`,
  `ogm_exact_minimax_risk` (**Proposition B.1**, Eqs. (B.3)–(B.4))
* `convex_excluded_minimax_risk_wf_pos`, `convex_excluded_minimax_risk_wg`
  (**Remarks 2.1 & B.1**)
* `balanced_slice_riskCoefficient`, `balanced_slice_exact_minimax_risk`,
  `gradient_class_exact_minimax_risk` (**Proposition B.2**, Eq. (B.9))
* `itemf_rate_correspondence`, `itemf_exact_minimax_risk` (**Proposition B.3**, Eq. (B.15))
-/

@[expose] public section

open scoped Gradient

namespace WeightedOracleComplexity

/-! ## Main Theorem (Section 2) -/

/-- **Theorem 2.3 (`T:intro-main`: Exact weighted minimax risk).**

Fix `L > 0`, `0 ≤ μ < L`, and `N ≥ 1`, put `q = μ / L`, and let `w` satisfy the simplex
conditions. Assume that either `q > 0` or `w_x > 0`. Then:

1. There exists a **unique** risk coefficient `η = η_N^⋆(q, w)` characterized by Definition 2.2.
2. For every budget `R > 0` and every dimension `d ≥ 2N + 1`,
   `mathscr{R}_N(𝒫^{μ,L}_{w,R}(ℝ^d)) = (L / 2) η_N^⋆(q, w) R^2` (Eq. (2.10)).
3. The ITEM-wf method (Algorithm 1) associated with `η_N^⋆(q, w)` achieves the same upper
   guarantee in **every** dimension `d ≥ 1`. -/
theorem exact_weighted_minimax_risk
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex)
    (hnondeg : 0 < μ / L ∨ 0 < w.x) :
    let q := μ / L
    (∃! η : ℝ, IsRiskCoefficient N q w η) ∧
    (∀ η : ℝ, IsRiskCoefficient N q w η →
      (∀ {R : ℝ}, 0 < R → ∀ {d : ℕ}, 2 * N + 1 ≤ d →
        minimaxRisk N (weightedClass μ L w R d) = ((L / 2 * η * R ^ 2 : ℝ) : EReal)) ∧
      (∀ {R : ℝ}, 0 < R → ∀ {d : ℕ}, 1 ≤ d →
        worstCaseRisk (itemwfMethod N L q w η d) (weightedClass μ L w R d) ≤
          ((L / 2 * η * R ^ 2 : ℝ) : EReal))) :=
  Proofs.exact_weighted_minimax_risk hL hμ0 hμL hN hw hnondeg

/-! ## Three Core Components of the Proof (Sections 4–6) -/

/-- **Proposition 4.7 (`P:mixed-existence`: Existence of a risk coefficient).**

For every `q ∈ [0, 1)`, horizon `N ≥ 1`, and simplex weight vector `w` satisfying `q > 0` or
`w_x > 0`, there exists a risk coefficient `η` for `w` in the sense of Definition 2.2. -/
theorem exists_riskCoefficient
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex)
    (hnondeg : 0 < q ∨ 0 < w.x) :
    ∃ η : ℝ, IsRiskCoefficient N q w η :=
  Proofs.exists_riskCoefficient hq0 hq1 hN hw hnondeg

/-- **Theorem 5.4 (`T:mixed-realization`: Lower bound from the candidate chain).**

Fix `L > 0`, `0 ≤ μ < L`, `N ≥ 1`, put `q = μ / L`, and let `w` satisfy the simplex conditions.
If `η > 0` satisfies `r_{η,w} ∈ 𝒪_N(q)` and `H_w(η) ≥ 0`, then for every budget `R > 0` and
every dimension `d ≥ 2N + 1`,
`mathscr{R}_N(𝒫^{μ,L}_{w,R}(ℝ^d)) ≥ (L / 2) η R^2`. -/
theorem lower_bound_of_nonneg_residual
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex)
    {η : ℝ} (hη : 0 < η)
    (hord : IsOrderedRadius N (μ / L) (inducedRadius (μ / L) w η))
    (hH : 0 ≤ matchingResidual N (μ / L) w η)
    {R : ℝ} (hR : 0 < R)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    ((L / 2 * η * R ^ 2 : ℝ) : EReal) ≤ minimaxRisk N (weightedClass μ L w R d) :=
  Proofs.lower_bound_of_nonneg_residual hL hμ0 hμL hN hw hη hord hH hR hd

/-- **Theorem 6.5 (`T:itemw-performance`: ITEM-wf upper bound).**

Fix `L > 0`, `0 ≤ μ < L`, `N ≥ 1`, put `q = μ / L`, and let `w` satisfy the simplex conditions.
If `η > 0` satisfies `r_{η,w} ∈ 𝒪_N(q)` and `H_w(η) ≤ 0`, then in every dimension `d ≥ 1`,
for every `f ∈ ℱ_{μ,L}(ℝ^d)` with a minimizer `x_*` and every initial point `x₀ ∈ ℝ^d`,
the output `z_N` of ITEM-wf (Algorithm 1) satisfies
`f(z_N) - f(x_*) ≤ η ((L w_x / 2) ‖x₀ - x_*‖^2 + w_f (f(x₀) - f(x_*)) + (w_g / (2 L)) ‖∇ f(x₀)‖^2)`.
-/
theorem itemwf_upper_bound
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex)
    {η : ℝ} (hη : 0 < η)
    (hord : IsOrderedRadius N (μ / L) (inducedRadius (μ / L) w η))
    (hH : matchingResidual N (μ / L) w η ≤ 0)
    {d : ℕ} (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinimizer f xStar)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    f (itemwfOutput N L (μ / L) w η f x₀) - f xStar ≤
      η * (L * w.x / 2 * ‖x₀ - xStar‖ ^ 2
        + w.f * (f x₀ - f xStar)
        + w.g / (2 * L) * ‖∇ f x₀‖ ^ 2) :=
  Proofs.itemwf_upper_bound hL hμ0 hμL hN hw hη hord hH hd hf hxStar x₀

/-! ## Specializations Across the Weight Simplex (Table 1 & Appendix B) -/

/-! ### Standard initial-distance class (`w = w^x = (1, 0, 0)`) -/

/-- **Exact minimax risk under bounded initial distance** (Section 2 & Table 1):
For `L > 0`, `0 ≤ μ < L`, `N ≥ 1`, `R_x > 0`, and `d ≥ 2N + 1`,
`mathscr{R}_N(𝒫^{μ,L}_{x, R_x}(ℝ^d)) = (L / 2) η_N^⋆(μ / L, w^x) R_x^2`. -/
theorem distance_class_exact_minimax_risk
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    {η : ℝ} (hη : IsRiskCoefficient N (μ / L) WeightVector.wx η)
    {Rx : ℝ} (hRx : 0 < Rx)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    minimaxRisk N (distanceClass μ L Rx d) = ((L / 2 * η * Rx ^ 2 : ℝ) : EReal) :=
  Proofs.distance_class_exact_minimax_risk hL hμ0 hμL hN hη hRx hd

/-! ### Smooth convex boundary (`q = 0, w_x > 0`) and OGM (Appendix B.1) -/

/-- **Proposition B.1 (`P:convex-weighted-risk-coefficient`: Convex weighted risk coefficient).**

At `q = 0`, for any simplex weight vector `w` with `w_x > 0` and any `N ≥ 1`,
the explicit scalar `convexRiskCoeff N w = 4 / (w_x (1 + √(1 + 8 Θ_N(w)^2))^2)` is a risk
coefficient for `w`. -/
theorem convex_weighted_riskCoefficient
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex) (hwx : 0 < w.x) :
    IsRiskCoefficient N 0 w (convexRiskCoeff N w) :=
  Proofs.convex_weighted_riskCoefficient hN hw hwx

/-- **Exact minimax risk on the smooth convex boundary** (Eq. (B.3)):
For `L > 0`, `μ = 0`, `N ≥ 1`, simplex weight `w` with `w_x > 0`, `R > 0`, and `d ≥ 2N + 1`,
`mathscr{R}_N(𝒫^{0,L}_{w,R}(ℝ^d)) = (2 L R^2) / (w_x (1 + √(1 + 8 Θ_N(w)^2))^2)`. -/
theorem convex_weighted_exact_minimax_risk
    {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex) (hwx : 0 < w.x)
    {R : ℝ} (hR : 0 < R)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    minimaxRisk N (weightedClass 0 L w R d) =
      ((2 * L * R ^ 2 / (w.x * (1 + Real.sqrt (1 + 8 * convexTheta w N ^ 2)) ^ 2) : ℝ) :
        EReal) :=
  Proofs.convex_weighted_exact_minimax_risk hL hN hw hwx hR hd

/-- **Recovery of OGM exact minimax risk** (Eq. (B.4); Kim & Fessler 2016, Drori 2017):
For `L > 0`, `μ = 0`, `N ≥ 1`, `R_x > 0`, and `d ≥ 2N + 1`,
`mathscr{R}_N(𝒫^{0,L}_{x, R_x}(ℝ^d)) = L R_x^2 / (2 θ_N^2)`. -/
theorem ogm_exact_minimax_risk
    {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N)
    {Rx : ℝ} (hRx : 0 < Rx)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    minimaxRisk N (distanceClass 0 L Rx d) =
      ((L * Rx ^ 2 / (2 * ogmFinalTheta N ^ 2) : ℝ) : EReal) :=
  Proofs.ogm_exact_minimax_risk hL hN hRx hd

/-! ### Excluded smooth convex case (`q = 0, w_x = 0`, Remarks 2.1 & B.1) -/

/-- **Remarks 2.1 & B.1 (`R:convex-excluded-exact`: Excluded convex case with `w_f > 0`).**

When `μ = 0`, `w_x = 0`, and `w_f > 0`, no method improves on returning `x₀` in the worst case:
for `L > 0`, `N ≥ 1`, `R > 0`, and `d ≥ 2N + 1`,
`mathscr{R}_N(𝒫^{0,L}_{w,R}(ℝ^d)) = L R^2 / (2 w_f)`,
attained by `FirstOrderMethod.returnInitial N d`. -/
theorem convex_excluded_minimax_risk_wf_pos
    {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex) (hwx : w.x = 0) (hwf : 0 < w.f)
    {R : ℝ} (hR : 0 < R)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    minimaxRisk N (weightedClass 0 L w R d) = ((L * R ^ 2 / (2 * w.f) : ℝ) : EReal) ∧
    worstCaseRisk (FirstOrderMethod.returnInitial N d) (weightedClass 0 L w R d) ≤
      ((L * R ^ 2 / (2 * w.f) : ℝ) : EReal) :=
  Proofs.convex_excluded_minimax_risk_wf_pos hL hN hw hwx hwf hR hd

/-- **Remarks 2.1 & B.1 (`R:convex-excluded-exact`: Excluded convex gradient vertex `w = w^g`).**

When `μ = 0` and `w = w^g = (0, 0, 1)`, the minimax risk is `+∞` (`⊤` in `EReal`)
for every `L > 0`, `N ≥ 1`, `R > 0`, and `d ≥ 2N + 1`. -/
theorem convex_excluded_minimax_risk_wg
    {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 < R)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    minimaxRisk N (weightedClass 0 L WeightVector.wg R d) = ⊤ :=
  Proofs.convex_excluded_minimax_risk_wg hL hN hR hd

/-! ### Balanced slice `w(u) = (q u, (1 - q) u, 1 - u)` and gradient class (Appendix B.2) -/

/-- **Proposition B.2 (`P:balanced-risk-coefficient`: Balanced-slice risk coefficient).**

For `q ∈ (0, 1)`, `u ∈ [0, 1]`, and `N ≥ 1`, the explicit scalar
`balancedRiskCoeff N q u = 4 (1 - q) / (√q χ_N + √(q χ_N^2 + 2 (1 - q) u (1 + χ_N^2)))^2`
is a risk coefficient for `w(u) = (q u, (1 - q) u, 1 - u)`. -/
theorem balanced_slice_riskCoefficient
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    IsRiskCoefficient N q (WeightVector.balanced q u) (balancedRiskCoeff N q u) :=
  Proofs.balanced_slice_riskCoefficient hq0 hq1 hu0 hu1 hN

/-- **Exact minimax risk on the balanced slice** (Eq. (B.9)):
For `L > 0`, `0 < μ < L`, `q = μ / L`, `u ∈ [0, 1]`, `N ≥ 1`, `R > 0`, and `d ≥ 2N + 1`,
`mathscr{R}_N(𝒫^{μ,L}_{w(u), R}(ℝ^d)) = (L / 2) balancedRiskCoeff N q u * R^2`. -/
theorem balanced_slice_exact_minimax_risk
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 < μ) (hμL : μ < L)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 < R)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    let q := μ / L
    minimaxRisk N (weightedClass μ L (WeightVector.balanced q u) R d) =
      ((L / 2 * balancedRiskCoeff N q u * R ^ 2 : ℝ) : EReal) :=
  Proofs.balanced_slice_exact_minimax_risk hL hμ0 hμL hu0 hu1 hN hR hd

/-- **Closed-form exact minimax risk under bounded initial gradient norm** (Appendix B.2):
For `L > 0`, `0 < μ < L`, `q = μ / L`, `N ≥ 1`, `R_g > 0`, and `d ≥ 2N + 1`,
`mathscr{R}_N(𝒫^{μ,L}_{g, R_g}(ℝ^d)) = (1 - μ / L) R_g^2 / (2 μ χ_N^2)`. -/
theorem gradient_class_exact_minimax_risk
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 < μ) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    {Rg : ℝ} (hRg : 0 < Rg)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    let q := μ / L
    minimaxRisk N (gradientClass μ L Rg d) =
      (((1 - q) * Rg ^ 2 / (2 * μ * balancedChi q N ^ 2) : ℝ) : EReal) :=
  Proofs.gradient_class_exact_minimax_risk hL hμ0 hμL hN hRg hd

/-! ### Minimax optimality of ITEM-f under bounded initial suboptimality (Appendix B.3) -/

/-- **Proposition B.3 (`P:gap-correspondence`: ITEM-f rate correspondence).**

For `N ≥ 1` and `q ∈ (0, 1)`, given the ITEM-f scalar parameter system
`(Υ_N, (α_k), (β_k))` satisfying Eqs. (B.10)–(B.14), the contraction factor `1 / Υ_N^2` is
the unique risk coefficient for the function-value vertex `w^f = (0, 1, 0)` (Eq. (B.15)). -/
theorem itemf_rate_correspondence
    {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (params : ItemfParameters N q) :
    IsRiskCoefficient N q WeightVector.wf (1 / params.upsilon ^ 2) :=
  Proofs.itemf_rate_correspondence hN hq0 hq1 params

/-- **Exact finite-horizon minimax optimality of ITEM-f** (Proposition B.3):
For `L > 0`, `0 < μ < L`, `q = μ / L`, `N ≥ 1`, `R_f > 0`, and `d ≥ 2N + 1`,
`mathscr{R}_N(𝒫^{μ,L}_{f, R_f}(ℝ^d)) = R_f / Υ_N^2`. -/
theorem itemf_exact_minimax_risk
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 < μ) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    (params : ItemfParameters N (μ / L))
    {Rf : ℝ} (hRf : 0 < Rf)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    minimaxRisk N (functionValueClass μ L Rf d) =
      ((Rf / params.upsilon ^ 2 : ℝ) : EReal) :=
  Proofs.itemf_exact_minimax_risk hL hμ0 hμL hN params hRf hd

end WeightedOracleComplexity
