module

public import Mathlib.Analysis.Real.Sqrt
public import WeightedOracleComplexity.Definitions.ProblemClass

/-!
# Explicit Sequences and Parameters for Specializations (Appendix B — Definitions Only)

This file contains the pure definitions for the scalar sequences and parameter structures needed
to state the closed-form specializations and correspondences from Section 7 (Table 1) and
Appendix B of [arXiv:2609.33360](https://arxiv.org/abs/2609.33360), with no proofs or tactics:

* **Smooth convex boundary (`q = 0, w_x > 0`, Appendix B.1)**:
  `convexTheta` (`Θ_k(w)`, Eq. (B.1)), `convexRiskCoeff` (Eq. (B.2)), and the classical OGM
  parameters `ogmThetaSeq` and `ogmFinalTheta` (`θ_N`, Eq. (B.4)).
* **Balanced slice (`q ∈ (0, 1)`, `w(u) = (q u, (1 - q) u, 1 - u)`, Appendix B.2)**:
  `balancedChi` (`χ_k`, Eqs. (B.5)–(B.6)) and `balancedRiskCoeff` (Eq. (B.8)).
* **ITEM-f correspondence (`q ∈ (0, 1)`, `w = w^f`, Appendix B.3)**:
  `ItemfParameters` packaging the ITEM-f scalar parameter `Υ_N > 1` and sequences
  `(α_k, β_k)_{k=1}^N` satisfying Eqs. (B.10)–(B.14).
-/

@[expose] public section

namespace WeightedOracleComplexity

/-! ### Smooth convex boundary `q = 0, w_x > 0` (Appendix B.1) -/

/-- Auxiliary sequence `Θ_k(w)` (`k ≥ 1`) for the smooth convex weighted risk coefficient
(Proposition B.1, Eq. (B.1)):
`Θ_1(w) = √((w_x + w_f + √w_x) / (2 w_x))` and
`Θ_{k+1}(w) = (1 + √(1 + 4 Θ_k(w)^2)) / 2` for `k ≥ 1`. -/
noncomputable def convexTheta (w : WeightVector) : ℕ → ℝ
  | 0 => 0 -- unused; defined for `k ≥ 1`
  | 1 => Real.sqrt ((w.x + w.f + Real.sqrt w.x) / (2 * w.x))
  | k + 2 => (1 + Real.sqrt (1 + 4 * convexTheta w (k + 1) ^ 2)) / 2

/-- Explicit smooth convex weighted risk coefficient (Proposition B.1, Eq. (B.2)):
`4 / (w_x * (1 + √(1 + 8 Θ_N(w)^2))^2)`. -/
noncomputable def convexRiskCoeff (N : ℕ) (w : WeightVector) : ℝ :=
  4 / (w.x * (1 + Real.sqrt (1 + 8 * convexTheta w N ^ 2)) ^ 2)

/-- The classical OGM sequence `θ_0 = 1`, `θ_{k+1} = (1 + √(1 + 4 θ_k^2)) / 2`
(Kim & Fessler 2016; Appendix B.1). -/
noncomputable def ogmThetaSeq : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 4 * ogmThetaSeq k ^ 2)) / 2

/-- The terminal OGM parameter `θ_N = (1 + √(1 + 8 θ_{N-1}^2)) / 2` for `N ≥ 1`
(Eq. (B.4)). -/
noncomputable def ogmFinalTheta (N : ℕ) : ℝ :=
  (1 + Real.sqrt (1 + 8 * ogmThetaSeq (N - 1) ^ 2)) / 2

/-! ### Balanced slice `w(u) = (q u, (1 - q) u, 1 - u)` for `q ∈ (0, 1)` (Appendix B.2) -/

/-- The one-dimensional balanced slice `w(u) = (q u, (1 - q) u, 1 - u)` for `u ∈ [0, 1]`,
along which the induced radius equals `√q` independently of `η` (Section 7 and Appendix B.2). -/
def WeightVector.balanced (q u : ℝ) : WeightVector := ⟨q * u, (1 - q) * u, 1 - u⟩

/-- The strictly increasing sequence `χ_k` (`k ≥ 1`) for the balanced slice (Proposition B.2,
Eqs. (B.5)–(B.6)):
`χ_1 = √((1 + √q) / (1 - √q))` and
`χ_{k+1} = χ_k / (1 - √q) + √q / (χ_k + √(χ_k^2 + (1 - q)))`. -/
noncomputable def balancedChi (q : ℝ) : ℕ → ℝ
  | 0 => 0 -- unused; defined for `k ≥ 1`
  | 1 => Real.sqrt ((1 + Real.sqrt q) / (1 - Real.sqrt q))
  | k + 2 =>
    let χ := balancedChi q (k + 1)
    χ / (1 - Real.sqrt q) + Real.sqrt q / (χ + Real.sqrt (χ ^ 2 + (1 - q)))

/-- Explicit balanced-slice risk coefficient (Proposition B.2, Eq. (B.8)):
`4 (1 - q) / (√q χ_N + √(q χ_N^2 + 2 (1 - q) u (1 + χ_N^2)))^2`. -/
noncomputable def balancedRiskCoeff (N : ℕ) (q u : ℝ) : ℝ :=
  let qBar := 1 - q
  let χ := balancedChi q N
  (4 * qBar) / (Real.sqrt q * χ + Real.sqrt (q * χ ^ 2 + 2 * qBar * u * (1 + χ ^ 2))) ^ 2

/-! ### ITEM-f parameters (Appendix B.3, Eqs. (B.10)–(B.14)) -/

/-- The scalar parameter system `(Υ_N, (α_k)_{k=1}^N, (β_k)_{k=1}^N)` defining the ITEM-f
contraction factor `Υ_N^{-2}` of Kim, Ryu, and Das Gupta (2026), Section 4.2, as summarized
in Appendix B.3, Eqs. (B.10)–(B.14) of [arXiv:2609.33360](https://arxiv.org/abs/2609.33360). -/
structure ItemfParameters (N : ℕ) (q : ℝ) where
  /-- The ITEM-f contraction parameter `Υ_N > 1`. -/
  upsilon : ℝ
  /-- Sequence `α_k` for `1 ≤ k ≤ N` (called `a_k` in Kim–Ryu–Das Gupta). -/
  α : ℕ → ℝ
  /-- Sequence `β_k` for `1 ≤ k ≤ N` (called `b_k` in Kim–Ryu–Das Gupta). -/
  β : ℕ → ℝ
  /-- `Υ_N > 1` (Eq. (B.10)). -/
  upsilon_gt_one : 1 < upsilon
  /-- `0 < α_1` (Eq. (B.10)). -/
  alpha_one_pos : 0 < α 1
  /-- `α_1 < α_2 < ... < α_N` (Eq. (B.10)). -/
  alpha_strictMono : ∀ k, 1 ≤ k → k < N → α k < α (k + 1)
  /-- `α_N < Υ_N` (Eq. (B.10)). -/
  alpha_last_lt : α N < upsilon
  /-- `β_1 > 0` (Eq. (B.10)). -/
  beta_one_pos : 0 < β 1
  /-- Terminal relation `α_N = Υ_N - √q * √(Υ_N^2 - 1)` (Eq. (B.11)). -/
  terminal_alpha : α N = upsilon - Real.sqrt q * Real.sqrt (upsilon ^ 2 - 1)
  /-- Terminal relation `β_N = √(1 - q) * √(Υ_N^2 - 1)` (Eq. (B.11)). -/
  terminal_beta : β N = Real.sqrt (1 - q) * Real.sqrt (upsilon ^ 2 - 1)
  /-- Centered rotation step for `1 ≤ k < N` (Eq. (B.13)), first row:
  `Υ_N - α_k = d̂_k (Υ_N - α_{k+1}) + ŝ_k β_{k+1}` where
  `d̂_k = 1 - q α_{k+1} / Υ_N` and `ŝ_k = √(1 - d̂_k^2)`. -/
  step_alpha : ∀ k, 1 ≤ k → k < N →
    let dHat := 1 - q * α (k + 1) / upsilon
    let sHat := Real.sqrt (1 - dHat ^ 2)
    upsilon - α k = dHat * (upsilon - α (k + 1)) + sHat * β (k + 1)
  /-- Centered rotation step for `1 ≤ k < N` (Eq. (B.13)), second row:
  `β_k = -ŝ_k (Υ_N - α_{k+1}) + d̂_k β_{k+1}`. -/
  step_beta : ∀ k, 1 ≤ k → k < N →
    let dHat := 1 - q * α (k + 1) / upsilon
    let sHat := Real.sqrt (1 - dHat ^ 2)
    β k = -sHat * (upsilon - α (k + 1)) + dHat * β (k + 1)
  /-- Initial boundary relation `β_1 = √((1 - q) / q) * (Υ_N α_1 - 1)` (Eq. (B.14)). -/
  boundary_beta : β 1 = Real.sqrt ((1 - q) / q) * (upsilon * α 1 - 1)

end WeightedOracleComplexity
