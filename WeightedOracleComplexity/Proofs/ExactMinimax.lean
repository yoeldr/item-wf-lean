module

public import WeightedOracleComplexity.Proofs.ScalarExistence
public import WeightedOracleComplexity.Proofs.LowerBound
public import WeightedOracleComplexity.Proofs.ItemwfUpperBound

/-!
# Proof of Theorem 2.3 (`T:intro-main`): Exact Weighted Minimax Risk

Following Section 7 of [arXiv:2609.33360](https://arxiv.org/abs/2609.33360), this file proves
Theorem 2.3 directly from Proposition 4.7 (`Proofs.exists_riskCoefficient`), Theorem 5.4
(`Proofs.lower_bound_of_nonneg_residual`), and Theorem 6.5 (`Proofs.itemwf_upper_bound`),
together with its specialization to the initial-distance class.
-/

@[expose] public section

namespace WeightedOracleComplexity.Proofs

/-- Proof of Theorem 2.3 (`T:intro-main`). -/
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
          ((L / 2 * η * R ^ 2 : ℝ) : EReal))) := by
  intro q
  have hq0 : 0 ≤ q := div_nonneg hμ0 hL.le
  have hq1 : q < 1 := (div_lt_one hL).mpr hμL
  have hboth :
      ∀ η : ℝ, IsRiskCoefficient N q w η →
        (∀ {R : ℝ}, 0 < R → ∀ {d : ℕ}, 2 * N + 1 ≤ d →
          minimaxRisk N (weightedClass μ L w R d) = ((L / 2 * η * R ^ 2 : ℝ) : EReal)) ∧
        (∀ {R : ℝ}, 0 < R → ∀ {d : ℕ}, 1 ≤ d →
          worstCaseRisk (itemwfMethod N L q w η d) (weightedClass μ L w R d) ≤
            ((L / 2 * η * R ^ 2 : ℝ) : EReal)) := by
    intro η hη_rc
    have hη_pos : 0 < η := hη_rc.pos
    have hord : IsOrderedRadius N q (inducedRadius q w η) := hη_rc.2.2.1
    have hH0 : matchingResidual N q w η = 0 := hη_rc.matchingResidual_eq_zero
    have hupper : ∀ {R : ℝ}, 0 < R → ∀ {d : ℕ}, 1 ≤ d →
        worstCaseRisk (itemwfMethod N L q w η d) (weightedClass μ L w R d) ≤
          ((L / 2 * η * R ^ 2 : ℝ) : EReal) :=
      fun {_} _ {_} hd ↦ itemwf_worstCaseRisk_le hL hμ0 hμL hN hw hη_pos hord hH0.le hd
    refine ⟨fun {R} hR {d} hd ↦ ?_, hupper⟩
    have hlow := lower_bound_of_nonneg_residual hL hμ0 hμL hN hw hη_pos hord hH0.ge hR hd
    have hd1 : 1 ≤ d := by omega
    have hup := (minimaxRisk_le_worstCaseRisk (itemwfMethod N L q w η d) _).trans
      (hupper hR hd1)
    exact le_antisymm hup hlow
  obtain ⟨η₀, hη₀⟩ := exists_riskCoefficient hq0 hq1 hN hw hnondeg
  refine ⟨⟨η₀, hη₀, fun η hη ↦ ?_⟩, hboth⟩
  have h1 := (hboth η hη).1 one_pos (le_refl (2 * N + 1))
  have h2 := (hboth η₀ hη₀).1 one_pos (le_refl (2 * N + 1))
  have heq : L / 2 * η * 1 ^ 2 = L / 2 * η₀ * 1 ^ 2 := EReal.coe_eq_coe_iff.mp (h1.symm.trans h2)
  have hL2 : L / 2 ≠ 0 := by positivity
  nlinarith

/-- Exact minimax risk under bounded initial distance (`w = w^x`). -/
theorem distance_class_exact_minimax_risk
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    {η : ℝ} (hη : IsRiskCoefficient N (μ / L) WeightVector.wx η)
    {Rx : ℝ} (hRx : 0 < Rx)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    minimaxRisk N (distanceClass μ L Rx d) = ((L / 2 * η * Rx ^ 2 : ℝ) : EReal) := by
  rw [← weightedClass_wx_eq_distanceClass hRx.le d]
  have hmain := exact_weighted_minimax_risk hL hμ0 hμL hN WeightVector.wx_isSimplex
    (Or.inr (by norm_num [WeightVector.wx]))
  exact (hmain.2 η hη).1 hRx hd

end WeightedOracleComplexity.Proofs
