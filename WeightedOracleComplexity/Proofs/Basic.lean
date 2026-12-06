module

public import WeightedOracleComplexity.Definitions.Itemwf
public import WeightedOracleComplexity.Definitions.Specializations

/-!
# Basic Properties of the Definitions

This file proves elementary properties of the definitions in `Definitions/`, including:
* `minValue_eq_of_isMinimizer`
* simplex membership for `w^x`, `w^f`, `w^g`, and `w(u)`
* exact identifications of `weightedClass` at `w^x`, `w^f`, `w^g` with `distanceClass`,
  `functionValueClass`, and `gradientClass`
* elementary inequalities for `worstCaseRisk` and `minimaxRisk`
* terminal and step equations for the paired backward sequence, and positivity of risk coefficients
* equivalence of the black-box oracle wrapper `itemwfMethod` and direct recursion `itemwfOutput`
* algebraic reductions for the OGM and balanced-slice closed-form sequences.
-/

@[expose] public section

open scoped Gradient

namespace WeightedOracleComplexity

/-! ### Minimizers and problem classes -/

/-- If `xStar` is a global minimizer of `f`, then `minValue f = f xStar`. -/
lemma minValue_eq_of_isMinimizer {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : IsMinimizer f xStar) :
    minValue f = f xStar := by
  unfold minValue
  have hleast : IsLeast (Set.range f) (f xStar) := by
    refine ⟨⟨xStar, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact h x
  exact hleast.csInf_eq

namespace WeightVector

lemma wx_isSimplex : wx.IsSimplex := by
  simp [IsSimplex, wx]

lemma wf_isSimplex : wf.IsSimplex := by
  simp [IsSimplex, wf]

lemma wg_isSimplex : wg.IsSimplex := by
  simp [IsSimplex, wg]

lemma balanced_isSimplex {q u : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (balanced q u).IsSimplex := by
  refine ⟨mul_nonneg hq0 hu0, mul_nonneg (sub_nonneg.mpr hq1) hu0, sub_nonneg.mpr hu1, ?_⟩
  simp [balanced]
  ring

end WeightVector

/-- `𝒫^{μ,L}_{w^x, R_x}(ℝ^d) = 𝒫^{μ,L}_{x, R_x}(ℝ^d)` for `R_x ≥ 0`. -/
lemma weightedClass_wx_eq_distanceClass {μ L Rx : ℝ} (hRx : 0 ≤ Rx) (d : ℕ) :
    weightedClass μ L WeightVector.wx Rx d = distanceClass μ L Rx d := by
  ext p
  simp only [weightedClass, distanceClass, WeightVector.wx, Set.mem_ofPred_eq,
    one_mul, mul_zero, zero_div, zero_mul, add_zero]
  refine and_congr_right fun _ ↦ exists_congr fun xStar ↦ and_congr_right fun _ ↦ ?_
  exact sq_le_sq₀ (norm_nonneg _) hRx

/-- `𝒫^{μ,L}_{w^f, √(2 R_f / L)}(ℝ^d) = 𝒫^{μ,L}_{f, R_f}(ℝ^d)` for `L > 0` and `R_f ≥ 0`. -/
lemma weightedClass_wf_eq_functionValueClass {μ L Rf : ℝ} (hL : 0 < L) (hRf : 0 ≤ Rf) (d : ℕ) :
    weightedClass μ L WeightVector.wf (Real.sqrt (2 * Rf / L)) d =
      functionValueClass μ L Rf d := by
  ext p
  simp only [weightedClass, functionValueClass, WeightVector.wf, Set.mem_ofPred_eq,
    zero_mul, mul_one, zero_div, zero_add, add_zero]
  rw [Real.sq_sqrt (by positivity)]
  refine and_congr_right fun _ ↦ exists_congr fun xStar ↦ and_congr_right fun _ ↦ ?_
  have hpos : (0 : ℝ) < 2 / L := by positivity
  rw [show 2 * Rf / L = (2 / L) * Rf by ring]
  exact mul_le_mul_iff_right₀ hpos

/-- `𝒫^{μ,L}_{w^g, R_g / L}(ℝ^d) = 𝒫^{μ,L}_{g, R_g}(ℝ^d)` for `L > 0` and `R_g ≥ 0`. -/
lemma weightedClass_wg_eq_gradientClass {μ L Rg : ℝ} (hL : 0 < L) (hRg : 0 ≤ Rg) (d : ℕ) :
    weightedClass μ L WeightVector.wg (Rg / L) d = gradientClass μ L Rg d := by
  ext p
  simp only [weightedClass, gradientClass, WeightVector.wg, Set.mem_ofPred_eq,
    zero_mul, mul_zero, zero_div, zero_add, one_div]
  refine and_congr_right fun _ ↦ ?_
  have hiff : (L ^ 2)⁻¹ * ‖∇ p.f p.x₀‖ ^ 2 ≤ (Rg / L) ^ 2 ↔ ‖∇ p.f p.x₀‖ ≤ Rg := by
    rw [div_pow, inv_mul_eq_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hL)]
    exact sq_le_sq₀ (norm_nonneg _) hRg
  simp only [hiff]
  exact ⟨fun ⟨xStar, hx, h⟩ ↦ ⟨⟨xStar, hx⟩, h⟩, fun ⟨⟨xStar, hx⟩, h⟩ ↦ ⟨xStar, hx, h⟩⟩

@[simp]
lemma FirstOrderMethod.returnInitial_run (N d : ℕ)
    (oracle : EuclideanSpace ℝ (Fin d) → OracleAnswer d)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (FirstOrderMethod.returnInitial N d).run oracle x₀ = x₀ := rfl

/-- Elementary characterization of an upper bound on `worstCaseRisk`:
`worstCaseRisk M P ≤ c` iff every instance `p ∈ P` has suboptimality at most `c`. -/
lemma worstCaseRisk_le_iff {N d : ℕ} {M : FirstOrderMethod N d}
    {P : Set (ProblemInstance d)} {c : ℝ} :
    worstCaseRisk M P ≤ (c : EReal) ↔
      ∀ p ∈ P, p.suboptimality (M.run (firstOrderOracle p.f) p.x₀) ≤ c := by
  simp only [worstCaseRisk, iSup_le_iff, EReal.coe_le_coe_iff]

/-- Any single method `M ∈ 𝒜_{N,d}` gives an upper bound on `minimaxRisk`. -/
lemma minimaxRisk_le_worstCaseRisk {N d : ℕ} (M : FirstOrderMethod N d)
    (P : Set (ProblemInstance d)) :
    minimaxRisk N P ≤ worstCaseRisk M P :=
  iInf_le (fun M' ↦ worstCaseRisk M' P) M

/-! ### Paired backward sequence and risk coefficient -/

@[simp]
lemma seqA_terminal (N : ℕ) (q r : ℝ) : seqA N q r N = r := by
  simp [seqA, backwardPair]

@[simp]
lemma seqB_terminal (N : ℕ) (q r : ℝ) : seqB N q r N = Real.sqrt (1 - q) * r := by
  simp [seqB, backwardPair]

/-- The backward sequence satisfies `(a_{k-1}, b_{k-1}) = backwardStep q (a_k, b_k)` for
`2 ≤ k ≤ N` (Eq. (2.6)). -/
lemma backwardPair_pred {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) (q r : ℝ) :
    backwardPair N q r (k - 1) = backwardStep q (backwardPair N q r k) := by
  have hsub : N - (k - 1) = (N - k) + 1 := by omega
  simp only [backwardPair, hsub, Function.iterate_succ_apply']

/-- If `r_{η,w} ∈ 𝒪_N(q)`, then `r_{η,w}^2 > 0` automatically. -/
lemma inducedRadiusSq_pos_of_isOrderedRadius {N : ℕ} {q : ℝ} {w : WeightVector} {η : ℝ}
    (hord : IsOrderedRadius N q (inducedRadius q w η)) :
    0 < inducedRadiusSq q w η :=
  Real.sqrt_pos.mp hord.1

/-- The matching equation is equivalent to `H_w(η) = 0`. -/
lemma IsRiskCoefficient.matchingResidual_eq_zero {N : ℕ} {q : ℝ} {w : WeightVector} {η : ℝ}
    (h : IsRiskCoefficient N q w η) :
    matchingResidual N q w η = 0 := by
  unfold matchingResidual
  linarith [h.2.2.2]

/-- Every risk coefficient is strictly positive (remark following Definition 2.2):
if `η = 0`, the matching equation forces `a_1 = 1`, contradicting `a_1 < 1` from ordering. -/
lemma IsRiskCoefficient.pos {N : ℕ} {q : ℝ} {w : WeightVector} {η : ℝ}
    (h : IsRiskCoefficient N q w η) :
    0 < η := by
  rcases h.1.eq_or_lt with rfl | hpos
  · exfalso
    have ha1_lt : seqA N q (inducedRadius q w 0) 1 < 1 := h.2.2.1.2.2.2.1
    have hmatch := h.2.2.2
    simp only [zero_mul, zero_div, Real.sqrt_zero, add_zero] at hmatch
    linarith
  · exact hpos

/-! ### ITEM-wf oracle equivalence -/

/-- At iteration `k = 0`, because `z_0 = v_{-1} = x₀`, the first query of ITEM-wf is `x₀`. -/
lemma itemwfQuery_zero (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ)
    {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) :
    itemwfQuery N q w η 0 ⟨x₀, x₀⟩ = x₀ := by
  simp [itemwfQuery]

/-- Replaying `itemwfStateFromHistory` on the oracle answers collected by `itemwfMethod`
reproduces `itemwfState` at every step `k ≤ N`. -/
lemma itemwfStateFromHistory_answers (N : ℕ) (L q : ℝ) (w : WeightVector) (η : ℝ)
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (hk : k ≤ N),
      itemwfStateFromHistory N L q w η x₀ k
        ((itemwfMethod N L q w η d).answers (firstOrderOracle f) x₀ k hk) =
      itemwfState N L q w η f x₀ k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := itemwfStateFromHistory_answers N L q w η f x₀ k (Nat.le_of_succ_le hk)
    simp only [itemwfStateFromHistory, FirstOrderMethod.answers, Fin.init_snoc, Fin.snoc_last,
      firstOrderOracle, itemwfState]
    rw [ih]
    by_cases h0 : k = 0
    · subst h0
      simp [itemwfState, itemwfQuery_zero]
    · simp only [h0, ↓reduceDIte]
      change itemwfStep N L q w η k (itemwfState N L q w η f x₀ k)
          (∇ f (itemwfQuery N q w η k
            (itemwfStateFromHistory N L q w η x₀ k
              ((itemwfMethod N L q w η d).answers (firstOrderOracle f) x₀ k _)))) = _
      rw [ih]

/-- Running the black-box method `itemwfMethod` against `firstOrderOracle f` starting from `x₀`
returns the exact point `itemwfOutput N L q w η f x₀`. -/
theorem itemwfMethod_run_eq_itemwfOutput (N : ℕ) (L q : ℝ) (w : WeightVector) (η : ℝ)
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (itemwfMethod N L q w η d).run (firstOrderOracle f) x₀ =
      itemwfOutput N L q w η f x₀ := by
  change (itemwfStateFromHistory N L q w η x₀ N
    ((itemwfMethod N L q w η d).answers (firstOrderOracle f) x₀ N le_rfl)).z =
    (itemwfState N L q w η f x₀ N).z
  rw [itemwfStateFromHistory_answers]

/-! ### Specialization sequence identities -/

/-- At the distance vertex `w^x = (1, 0, 0)`, `Θ_k(w^x) = θ_{k-1}` for every `k ≥ 1`. -/
lemma convexTheta_wx_eq_ogmThetaSeq :
    ∀ k : ℕ, 1 ≤ k → convexTheta WeightVector.wx k = ogmThetaSeq (k - 1)
  | 0, hk => by omega
  | 1, _ => by
    simp only [convexTheta, WeightVector.wx, ogmThetaSeq, Nat.sub_self, Real.sqrt_one, add_zero,
      mul_one]
    norm_num
  | k + 2, _ => by
    have ih := convexTheta_wx_eq_ogmThetaSeq (k + 1) (by omega)
    rw [show k + 2 - 1 = k + 1 from rfl, ogmThetaSeq, convexTheta, ih]
    rfl

/-- At `w = w^x`, the explicit smooth convex risk coefficient equals `1 / θ_N^2`. -/
lemma convexRiskCoeff_wx_eq {N : ℕ} (hN : 1 ≤ N) :
    convexRiskCoeff N WeightVector.wx = 1 / ogmFinalTheta N ^ 2 := by
  simp only [convexRiskCoeff, ogmFinalTheta, convexTheta_wx_eq_ogmThetaSeq N hN]
  simp only [WeightVector.wx, one_mul]
  field_simp
  ring

/-- For `q ∈ (0, 1)`, every `χ_k` (`k ≥ 1`) is strictly positive. -/
lemma balancedChi_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ k : ℕ, 1 ≤ k → 0 < balancedChi q k
  | 0, hk => by omega
  | 1, _ => by
    simp only [balancedChi]
    have hsq_lt : Real.sqrt q < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hq0.le hq1
    have hnum : 0 < 1 + Real.sqrt q := by positivity
    have hden : 0 < 1 - Real.sqrt q := sub_pos.mpr hsq_lt
    exact Real.sqrt_pos.mpr (div_pos hnum hden)
  | k + 2, _ => by
    have ih := balancedChi_pos hq0 hq1 (k + 1) (by omega)
    simp only [balancedChi]
    have hsq_lt : Real.sqrt q < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hq0.le hq1
    have h1 : 0 < balancedChi q (k + 1) / (1 - Real.sqrt q) :=
      div_pos ih (sub_pos.mpr hsq_lt)
    have h2 : 0 ≤ Real.sqrt q / (balancedChi q (k + 1) +
        Real.sqrt (balancedChi q (k + 1) ^ 2 + (1 - q))) := by
      positivity
    linarith

/-- At `u = 0` (the gradient vertex `w(0) = w^g`), the balanced-slice risk coefficient
simplifies to `(1 - q) / (q χ_N^2)`. -/
lemma balancedRiskCoeff_zero {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    balancedRiskCoeff N q 0 = (1 - q) / (q * balancedChi q N ^ 2) := by
  have hχ : 0 < balancedChi q N := balancedChi_pos hq0 hq1 N hN
  simp only [balancedRiskCoeff, mul_zero, zero_mul, add_zero]
  rw [Real.sqrt_mul hq0.le, Real.sqrt_sq hχ.le]
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  calc
    4 * (1 - q) / (Real.sqrt q * balancedChi q N + Real.sqrt q * balancedChi q N) ^ 2
        = 4 * (1 - q) / (4 * (Real.sqrt q ^ 2 * balancedChi q N ^ 2)) := by ring
    _ = (1 - q) / (q * balancedChi q N ^ 2) := by
        rw [hsq]
        field_simp

end WeightedOracleComplexity
