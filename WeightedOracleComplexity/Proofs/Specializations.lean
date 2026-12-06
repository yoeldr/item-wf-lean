module

public import WeightedOracleComplexity.Proofs.ExactMinimax
public import WeightedOracleComplexity.Proofs.ExplicitCoefficients

/-!
# Proofs of Appendix B Specializations

This file contains the proofs for the specializations in Table 1 and Appendix B of
[arXiv:2609.33360](https://arxiv.org/abs/2609.33360):

* Proposition B.1 (`convex_weighted_riskCoefficient`), Eq. (B.3)
  (`convex_weighted_exact_minimax_risk`), and Eq. (B.4) (`ogm_exact_minimax_risk`).
* Remarks 2.1 & B.1 (`convex_excluded_minimax_risk_wf_pos`, `convex_excluded_minimax_risk_wg`).
* Proposition B.2 (`balanced_slice_riskCoefficient`), Eq. (B.9)
  (`balanced_slice_exact_minimax_risk`), and initial-gradient class
  (`gradient_class_exact_minimax_risk`).
* Proposition B.3 (`itemf_rate_correspondence` and `itemf_exact_minimax_risk`).
-/

@[expose] public section

open scoped Gradient

namespace WeightedOracleComplexity.Proofs

/-! ### Smooth convex boundary (`q = 0, w_x > 0`, Appendix B.1) -/

/-- Proof of Proposition B.1 (`P:convex-weighted-risk-coefficient`). -/
theorem convex_weighted_riskCoefficient
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex) (hwx : 0 < w.x) :
    IsRiskCoefficient N 0 w (convexRiskCoeff N w) :=
  ExplicitCoefficients.convex_weighted_riskCoefficient hN hw hwx

/-- Proof of Eq. (B.3). -/
theorem convex_weighted_exact_minimax_risk
    {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex) (hwx : 0 < w.x)
    {R : ℝ} (hR : 0 < R)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    minimaxRisk N (weightedClass 0 L w R d) =
      ((2 * L * R ^ 2 / (w.x * (1 + Real.sqrt (1 + 8 * convexTheta w N ^ 2)) ^ 2) : ℝ) :
        EReal) := by
  have hrc := convex_weighted_riskCoefficient hN hw hwx
  have hmain := exact_weighted_minimax_risk hL le_rfl hL hN hw (Or.inr hwx)
  have h0 : (0 : ℝ) / L = 0 := zero_div L
  rw [h0] at hmain
  have heq := (hmain.2 (convexRiskCoeff N w) hrc).1 hR hd
  rw [heq]
  congr 1
  simp only [convexRiskCoeff]
  ring

/-- Proof of Eq. (B.4) (OGM recovery). -/
theorem ogm_exact_minimax_risk
    {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N)
    {Rx : ℝ} (hRx : 0 < Rx)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    minimaxRisk N (distanceClass 0 L Rx d) =
      ((L * Rx ^ 2 / (2 * ogmFinalTheta N ^ 2) : ℝ) : EReal) := by
  have hrc := convex_weighted_riskCoefficient hN WeightVector.wx_isSimplex
    (by norm_num [WeightVector.wx])
  have h0 : (0 : ℝ) / L = 0 := zero_div L
  rw [← h0] at hrc
  have hdist := distance_class_exact_minimax_risk hL le_rfl hL hN hrc hRx hd
  rw [hdist, convexRiskCoeff_wx_eq hN]
  congr 1
  ring

/-! ### Excluded smooth convex case (`q = 0, w_x = 0`, Remarks 2.1 & B.1) -/

private lemma worstCaseRisk_mono {N d : ℕ} (M : FirstOrderMethod N d)
    {P₁ P₂ : Set (ProblemInstance d)} (hsub : P₁ ⊆ P₂) :
    worstCaseRisk M P₁ ≤ worstCaseRisk M P₂ :=
  iSup_le fun p ↦ iSup_le fun hp ↦ le_iSup₂_of_le p (hsub hp) le_rfl

private lemma minimaxRisk_mono {N d : ℕ}
    {P₁ P₂ : Set (ProblemInstance d)} (hsub : P₁ ⊆ P₂) :
    minimaxRisk N P₁ ≤ minimaxRisk N P₂ :=
  iInf_mono fun M ↦ worstCaseRisk_mono M hsub

private lemma convexTheta_ge_first (w : WeightVector) :
    ∀ {k : ℕ}, 1 ≤ k → convexTheta w 1 ≤ convexTheta w k
  | 0, hk => by omega
  | 1, _ => le_rfl
  | k + 2, _ => by
      have ih := convexTheta_ge_first w (k := k + 1) (by omega)
      change convexTheta w 1 ≤ (1 + Real.sqrt (1 + 4 * convexTheta w (k + 1) ^ 2)) / 2
      have hsq : 2 * convexTheta w (k + 1) ≤ Real.sqrt (1 + 4 * convexTheta w (k + 1) ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith)
      linarith

private lemma convexTheta_le_first_add (w : WeightVector) :
    ∀ {k : ℕ}, 1 ≤ k → convexTheta w k ≤ convexTheta w 1 + ((k : ℝ) - 1)
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := convexTheta_le_first_add w (k := k + 1) (by omega)
      have hnn : 0 ≤ convexTheta w (k + 1) :=
        (Real.sqrt_nonneg _).trans (convexTheta_ge_first w (k := k + 1) (by omega))
      change (1 + Real.sqrt (1 + 4 * convexTheta w (k + 1) ^ 2)) / 2 ≤
        convexTheta w 1 + (((k + 2 : ℕ) : ℝ) - 1)
      have hsq : Real.sqrt (1 + 4 * convexTheta w (k + 1) ^ 2) ≤ 2 * convexTheta w (k + 1) + 1 :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      push_cast at ih ⊢
      linarith

private lemma weightedClass_perturbed_subset
    {L R ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {w : WeightVector} (hwx : w.x = 0) (d : ℕ) :
    weightedClass 0 L ⟨ε, (1 - ε) * w.f, (1 - ε) * w.g⟩ (Real.sqrt (1 - ε) * R) d ⊆
      weightedClass 0 L w R d := by
  rintro p ⟨hf, xStar, hxStar, hbud⟩
  dsimp only at hbud
  refine ⟨hf, xStar, hxStar, ?_⟩
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have hsq : (Real.sqrt (1 - ε) * R) ^ 2 = (1 - ε) * R ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1m.le]
  have hterm : 0 ≤ ε * ‖p.x₀ - xStar‖ ^ 2 := mul_nonneg hε0.le (sq_nonneg _)
  have hmul :
      (1 - ε) * ((2 * w.f / L) * (p.f p.x₀ - p.f xStar) +
        (w.g / L ^ 2) * ‖∇ p.f p.x₀‖ ^ 2) ≤ (1 - ε) * R ^ 2 := by
    have hEq :
        (1 - ε) * ((2 * w.f / L) * (p.f p.x₀ - p.f xStar) +
          (w.g / L ^ 2) * ‖∇ p.f p.x₀‖ ^ 2) =
        (2 * ((1 - ε) * w.f) / L) * (p.f p.x₀ - p.f xStar) +
          ((1 - ε) * w.g / L ^ 2) * ‖∇ p.f p.x₀‖ ^ 2 := by
      ring
    linarith
  have hle := le_of_mul_le_mul_left hmul h1m
  rw [hwx, zero_mul, zero_add]
  exact hle

private lemma convex_excluded_lower_bound_eps
    {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex) (hwx : w.x = 0)
    {R : ℝ} (hR : 0 < R)
    {d : ℕ} (hd : 2 * N + 1 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((2 * L * (1 - ε) * R ^ 2 /
      (2 * Real.sqrt (ε + (1 - ε) * w.f + Real.sqrt ε) +
        Real.sqrt ε * (2 + Real.sqrt 8 * ((N : ℝ) - 1))) ^ 2 : ℝ) : EReal) ≤
      minimaxRisk N (weightedClass 0 L w R d) := by
  set wε : WeightVector := ⟨ε, (1 - ε) * w.f, (1 - ε) * w.g⟩
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have hwε : wε.IsSimplex := by
    refine ⟨hε0.le, mul_nonneg h1m.le hw.2.1, mul_nonneg h1m.le hw.2.2.1, ?_⟩
    have hfg : w.f + w.g = 1 := by linarith [hw.2.2.2]
    dsimp only [wε]
    nlinarith
  have hsub := weightedClass_perturbed_subset (L := L) (R := R) hε0 hε1 hwx d
  have hRε : 0 < Real.sqrt (1 - ε) * R := mul_pos (Real.sqrt_pos.mpr h1m) hR
  have hexact := convex_weighted_exact_minimax_risk hL hN hwε hε0 hRε hd
  have hmono :
      ((2 * L * (Real.sqrt (1 - ε) * R) ^ 2 /
        (wε.x * (1 + Real.sqrt (1 + 8 * convexTheta wε N ^ 2)) ^ 2) : ℝ) : EReal) ≤
      minimaxRisk N (weightedClass 0 L w R d) := by
    rw [← hexact]
    exact minimaxRisk_mono hsub
  refine le_trans ?_ hmono
  rw [EReal.coe_le_coe_iff]
  have hnum : 2 * L * (Real.sqrt (1 - ε) * R) ^ 2 = 2 * L * (1 - ε) * R ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1m.le]
    ring
  rw [hnum]
  set A : ℝ := 2 + Real.sqrt 8 * ((N : ℝ) - 1)
  set s : ℝ := ε + (1 - ε) * w.f + Real.sqrt ε
  have hs_pos : 0 < s := by
    have : 0 ≤ (1 - ε) * w.f := mul_nonneg h1m.le hw.2.1
    have : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
    linarith
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hθ_nn : 0 ≤ convexTheta wε N :=
    (Real.sqrt_nonneg _).trans (convexTheta_ge_first wε hN)
  have hθ_le : convexTheta wε N ≤ convexTheta wε 1 + ((N : ℝ) - 1) :=
    convexTheta_le_first_add wε hN
  set X : ℝ := convexTheta wε 1 + ((N : ℝ) - 1)
  have hX_nn : 0 ≤ X := add_nonneg (Real.sqrt_nonneg _) hN1
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hroot_le : Real.sqrt (1 + 8 * convexTheta wε N ^ 2) ≤ 1 + Real.sqrt 8 * X := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hθsq : convexTheta wε N ^ 2 ≤ X ^ 2 := by nlinarith
    have hcross : 0 ≤ 2 * Real.sqrt 8 * X := by positivity
    nlinarith
  have hinner_le :
      1 + Real.sqrt (1 + 8 * convexTheta wε N ^ 2) ≤ Real.sqrt 8 * convexTheta wε 1 + A := by
    dsimp only [A, X] at hroot_le ⊢
    linarith
  have hprod_eq : Real.sqrt ε * (Real.sqrt 8 * convexTheta wε 1) = 2 * Real.sqrt s := by
    have hlhs_nn : 0 ≤ Real.sqrt ε * (Real.sqrt 8 * convexTheta wε 1) :=
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hrhs_nn : 0 ≤ 2 * Real.sqrt s := by positivity
    have hsq_eq :
        (Real.sqrt ε * (Real.sqrt 8 * convexTheta wε 1)) ^ 2 = (2 * Real.sqrt s) ^ 2 := by
      have hθ1_sq : convexTheta wε 1 ^ 2 = s / (2 * ε) := by
        simp only [convexTheta, wε, s]
        exact Real.sq_sqrt (by positivity)
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hε0.le, hsq8, hθ1_sq, Real.sq_sqrt hs_pos.le]
      field_simp
      ring
    nlinarith
  have hscaled_le :
      Real.sqrt ε * (1 + Real.sqrt (1 + 8 * convexTheta wε N ^ 2)) ≤
        2 * Real.sqrt s + Real.sqrt ε * A := by
    calc
      Real.sqrt ε * (1 + Real.sqrt (1 + 8 * convexTheta wε N ^ 2))
          ≤ Real.sqrt ε * (Real.sqrt 8 * convexTheta wε 1 + A) :=
            mul_le_mul_of_nonneg_left hinner_le (Real.sqrt_nonneg _)
      _ = Real.sqrt ε * (Real.sqrt 8 * convexTheta wε 1) + Real.sqrt ε * A := by ring
      _ = 2 * Real.sqrt s + Real.sqrt ε * A := by rw [hprod_eq]
  have hden_pos : 0 < wε.x * (1 + Real.sqrt (1 + 8 * convexTheta wε N ^ 2)) ^ 2 := by
    dsimp only [wε]
    positivity
  have hden_le :
      wε.x * (1 + Real.sqrt (1 + 8 * convexTheta wε N ^ 2)) ^ 2 ≤
        (2 * Real.sqrt s + Real.sqrt ε * A) ^ 2 := by
    have hrew :
        wε.x * (1 + Real.sqrt (1 + 8 * convexTheta wε N ^ 2)) ^ 2 =
          (Real.sqrt ε * (1 + Real.sqrt (1 + 8 * convexTheta wε N ^ 2))) ^ 2 := by
      dsimp only [wε]
      rw [mul_pow, Real.sq_sqrt hε0.le]
    rw [hrew]
    have hpos1 : 0 ≤ Real.sqrt ε * (1 + Real.sqrt (1 + 8 * convexTheta wε N ^ 2)) := by positivity
    nlinarith
  exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

/-- Proof of Remarks 2.1 & B.1 (`R:convex-excluded-exact`, case `w_f > 0`). -/
theorem convex_excluded_minimax_risk_wf_pos
    {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex) (hwx : w.x = 0) (hwf : 0 < w.f)
    {R : ℝ} (hR : 0 < R)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    minimaxRisk N (weightedClass 0 L w R d) = ((L * R ^ 2 / (2 * w.f) : ℝ) : EReal) ∧
    worstCaseRisk (FirstOrderMethod.returnInitial N d) (weightedClass 0 L w R d) ≤
      ((L * R ^ 2 / (2 * w.f) : ℝ) : EReal) := by
  have hup : worstCaseRisk (FirstOrderMethod.returnInitial N d) (weightedClass 0 L w R d) ≤
      ((L * R ^ 2 / (2 * w.f) : ℝ) : EReal) := by
    rw [worstCaseRisk_le_iff]
    rintro p ⟨_, xStar, hxStar, hbud⟩
    simp only [FirstOrderMethod.returnInitial_run, ProblemInstance.suboptimality,
      minValue_eq_of_isMinimizer hxStar]
    have h1 : 0 ≤ w.x * ‖p.x₀ - xStar‖ ^ 2 := mul_nonneg hw.1 (sq_nonneg _)
    have h2 : 0 ≤ (w.g / L ^ 2) * ‖∇ p.f p.x₀‖ ^ 2 := by
      have := hw.2.2.1
      positivity
    have h3 : (2 * w.f / L) * (p.f p.x₀ - p.f xStar) ≤ R ^ 2 := by linarith
    have hpos : 0 < 2 * w.f / L := by positivity
    have h4 : p.f p.x₀ - p.f xStar ≤ R ^ 2 / (2 * w.f / L) := (le_div_iff₀' hpos).mpr h3
    calc
      p.f p.x₀ - p.f xStar ≤ R ^ 2 / (2 * w.f / L) := h4
      _ = L * R ^ 2 / (2 * w.f) := by field_simp
  refine ⟨le_antisymm ((minimaxRisk_le_worstCaseRisk _ _).trans hup) ?_, hup⟩
  generalize hm : minimaxRisk N (weightedClass 0 L w R d) = m
  induction m with
  | bot =>
    exfalso
    have hhalf := convex_excluded_lower_bound_eps hL hN hw hwx hR hd
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [hm] at hhalf
    exact not_le_of_gt (EReal.bot_lt_coe _) hhalf
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    have hr_nn : 0 ≤ r := by
      have hhalf := convex_excluded_lower_bound_eps hL hN hw hwx hR hd
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      rw [hm, EReal.coe_le_coe_iff] at hhalf
      exact le_trans (by positivity) hhalf
    by_contra hlt
    replace hlt : r < L * R ^ 2 / (2 * w.f) := lt_of_not_ge hlt
    set A : ℝ := 2 + Real.sqrt 8 * ((N : ℝ) - 1)
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hA_pos : 0 < A := by
      dsimp only [A]
      positivity
    set K : ℝ := 2 / Real.sqrt w.f + A
    have hK_pos : 0 < K := by positivity
    set δ : ℝ := 2 * L * R ^ 2 - 4 * w.f * r
    have hδ_pos : 0 < δ := by
      have h1 : r * (2 * w.f) < L * R ^ 2 := (lt_div_iff₀ (by positivity)).mp hlt
      dsimp only [δ]
      linarith
    set C : ℝ := 2 * L * R ^ 2 + r * (4 * Real.sqrt w.f * K + K ^ 2)
    have hC_pos : 0 < C := by positivity
    set t : ℝ := min (1 / 2) (δ / (2 * C))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_lt1 : t < 1 := by linarith
    have ht_le_C : t ≤ δ / (2 * C) := min_le_right _ _
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have ht2_lt1 : t ^ 2 < 1 := by nlinarith
    have ht2_le_t : t ^ 2 ≤ t := by nlinarith
    have hlb := convex_excluded_lower_bound_eps hL hN hw hwx hR hd ht2_pos ht2_lt1
    rw [hm, EReal.coe_le_coe_iff, Real.sqrt_sq ht_pos.le] at hlb
    have hwf_le1 : w.f ≤ 1 := by linarith [hw.2.2.1, hw.2.2.2]
    have hs_le : t ^ 2 + (1 - t ^ 2) * w.f + t ≤ w.f + 2 * t := by nlinarith
    have hsqrt_le :
        Real.sqrt (t ^ 2 + (1 - t ^ 2) * w.f + t) ≤ Real.sqrt w.f + t / Real.sqrt w.f := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq_rhs :
          (Real.sqrt w.f + t / Real.sqrt w.f) ^ 2 = w.f + 2 * t + t ^ 2 / w.f := by
        have hsqf : Real.sqrt w.f ^ 2 = w.f := Real.sq_sqrt hwf.le
        have hne : Real.sqrt w.f ≠ 0 := (Real.sqrt_pos.mpr hwf).ne'
        field_simp
        rw [hsqf]
        ring
      rw [hsq_rhs]
      have : 0 ≤ t ^ 2 / w.f := by positivity
      linarith
    have hden_le :
        2 * Real.sqrt (t ^ 2 + (1 - t ^ 2) * w.f + t) + t * A ≤
          2 * Real.sqrt w.f + K * t := by
      have : 2 * (Real.sqrt w.f + t / Real.sqrt w.f) + t * A = 2 * Real.sqrt w.f + K * t := by
        dsimp only [K]
        ring
      linarith
    have hden_pos : 0 < (2 * Real.sqrt (t ^ 2 + (1 - t ^ 2) * w.f + t) + t * A) ^ 2 := by
      positivity
    have hmul : 2 * L * (1 - t ^ 2) * R ^ 2 ≤
        r * (2 * Real.sqrt (t ^ 2 + (1 - t ^ 2) * w.f + t) + t * A) ^ 2 := by
      have h1 := (div_le_iff₀ hden_pos).mp hlb
      linarith
    have hden_sq_le :
        (2 * Real.sqrt (t ^ 2 + (1 - t ^ 2) * w.f + t) + t * A) ^ 2 ≤
          (2 * Real.sqrt w.f + K * t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hden_le 2
    have hmul2 : 2 * L * (1 - t ^ 2) * R ^ 2 ≤ r * (2 * Real.sqrt w.f + K * t) ^ 2 :=
      le_trans hmul (mul_le_mul_of_nonneg_left hden_sq_le hr_nn)
    have hexp :
        (2 * Real.sqrt w.f + K * t) ^ 2 =
          4 * w.f + 4 * Real.sqrt w.f * K * t + K ^ 2 * t ^ 2 := by
      calc
        (2 * Real.sqrt w.f + K * t) ^ 2
            = 4 * Real.sqrt w.f ^ 2 + 4 * Real.sqrt w.f * K * t + K ^ 2 * t ^ 2 := by ring
        _ = 4 * w.f + 4 * Real.sqrt w.f * K * t + K ^ 2 * t ^ 2 := by
              rw [Real.sq_sqrt hwf.le]
    rw [hexp] at hmul2
    have hbound1 : 2 * L * R ^ 2 * t ^ 2 ≤ t * (2 * L * R ^ 2) := by
      calc
        2 * L * R ^ 2 * t ^ 2 ≤ 2 * L * R ^ 2 * t :=
          mul_le_mul_of_nonneg_left ht2_le_t (by positivity)
        _ = t * (2 * L * R ^ 2) := by ring
    have hbound2 : r * (K ^ 2 * t ^ 2) ≤ t * (r * K ^ 2) := by
      calc
        r * (K ^ 2 * t ^ 2) = r * K ^ 2 * t ^ 2 := by ring
        _ ≤ r * K ^ 2 * t := mul_le_mul_of_nonneg_left ht2_le_t (by positivity)
        _ = t * (r * K ^ 2) := by ring
    have htC : t * C ≤ δ / 2 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp ht_le_C
      linarith only [h1]
    have hcontra : δ ≤ t * C := by
      calc
        δ = 2 * L * (1 - t ^ 2) * R ^ 2 - 4 * w.f * r + 2 * L * R ^ 2 * t ^ 2 := by
              dsimp only [δ]; ring
        _ ≤ r * (4 * w.f + 4 * Real.sqrt w.f * K * t + K ^ 2 * t ^ 2) - 4 * w.f * r +
              t * (2 * L * R ^ 2) := by
              linarith only [hmul2, hbound1]
        _ = r * (K ^ 2 * t ^ 2) + t * (2 * L * R ^ 2 + r * (4 * Real.sqrt w.f * K)) := by ring
        _ ≤ t * (r * K ^ 2) + t * (2 * L * R ^ 2 + r * (4 * Real.sqrt w.f * K)) := by
              linarith only [hbound2]
        _ = t * C := by dsimp only [C]; ring
    linarith only [htC, hcontra, hδ_pos]

/-- Proof of Remarks 2.1 & B.1 (`R:convex-excluded-exact`, case `w = w^g`). -/
theorem convex_excluded_minimax_risk_wg
    {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 < R)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    minimaxRisk N (weightedClass 0 L WeightVector.wg R d) = ⊤ := by
  have hall : ∀ M : ℝ, (M : EReal) ≤ minimaxRisk N (weightedClass 0 L WeightVector.wg R d) := by
    intro M
    set A : ℝ := 2 + Real.sqrt 8 * ((N : ℝ) - 1)
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hA_pos : 0 < A := by
      dsimp only [A]
      positivity
    set B : ℝ := 2 * Real.sqrt 2 + A
    have hB_pos : 0 < B := by positivity
    set M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hM_le : M ≤ M' := le_max_left M 1
    set t : ℝ := min (1 / 2) (Real.sqrt (L * R ^ 2 / (M' * B ^ 2)))
    have ht_pos : 0 < t := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    have ht_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_sq_le : t ^ 2 ≤ L * R ^ 2 / (M' * B ^ 2) := by
      have h1 : t ≤ Real.sqrt (L * R ^ 2 / (M' * B ^ 2)) := min_le_right _ _
      calc
        t ^ 2 ≤ Real.sqrt (L * R ^ 2 / (M' * B ^ 2)) ^ 2 := by nlinarith
        _ = L * R ^ 2 / (M' * B ^ 2) := Real.sq_sqrt (by positivity)
    have ht4_pos : 0 < t ^ 4 := by positivity
    have ht4_le : t ^ 4 ≤ 1 / 16 := by
      have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have ht4_lt1 : t ^ 4 < 1 := by linarith
    have hlb := convex_excluded_lower_bound_eps hL hN WeightVector.wg_isSimplex
      (rfl : WeightVector.wg.x = 0) hR hd ht4_pos ht4_lt1
    refine le_trans ?_ hlb
    rw [EReal.coe_le_coe_iff]
    have hsqrt_t4 : Real.sqrt (t ^ 4) = t ^ 2 := by
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]
      exact Real.sqrt_sq (sq_nonneg t)
    rw [hsqrt_t4]
    have hwgf : WeightVector.wg.f = 0 := rfl
    rw [hwgf, mul_zero, add_zero]
    have ht2_le_t : t ^ 2 ≤ t := by nlinarith
    have ht4_le_t2 : t ^ 4 ≤ t ^ 2 := by nlinarith
    have hsqrt_sum : Real.sqrt (t ^ 4 + t ^ 2) ≤ Real.sqrt 2 * t := by
      calc
        Real.sqrt (t ^ 4 + t ^ 2) ≤ Real.sqrt (2 * t ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 2 * Real.sqrt (t ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * t := by rw [Real.sqrt_sq ht_pos.le]
    have hden_le : 2 * Real.sqrt (t ^ 4 + t ^ 2) + t ^ 2 * A ≤ B * t := by
      have h1 : t ^ 2 * A ≤ t * A := by nlinarith
      dsimp only [B]
      linarith
    have hden_pos : 0 < (2 * Real.sqrt (t ^ 4 + t ^ 2) + t ^ 2 * A) ^ 2 := by positivity
    have hden_sq_le : (2 * Real.sqrt (t ^ 4 + t ^ 2) + t ^ 2 * A) ^ 2 ≤ B ^ 2 * t ^ 2 := by
      have hnn : 0 ≤ 2 * Real.sqrt (t ^ 4 + t ^ 2) + t ^ 2 * A := by positivity
      nlinarith
    have hnum_ge : L * R ^ 2 ≤ 2 * L * (1 - t ^ 4) * R ^ 2 := by
      have hLR : 0 ≤ L * R ^ 2 := by positivity
      nlinarith
    have hfrac1 : M' ≤ L * R ^ 2 / (B ^ 2 * t ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : t ^ 2 * (M' * B ^ 2) ≤ L * R ^ 2 := (le_div_iff₀ (by positivity)).mp ht_sq_le
      linarith
    have hfrac2 :
        L * R ^ 2 / (B ^ 2 * t ^ 2) ≤
          2 * L * (1 - t ^ 4) * R ^ 2 / (2 * Real.sqrt (t ^ 4 + t ^ 2) + t ^ 2 * A) ^ 2 := by
      calc
        L * R ^ 2 / (B ^ 2 * t ^ 2)
            ≤ 2 * L * (1 - t ^ 4) * R ^ 2 / (B ^ 2 * t ^ 2) :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)
        _ ≤ 2 * L * (1 - t ^ 4) * R ^ 2 / (2 * Real.sqrt (t ^ 4 + t ^ 2) + t ^ 2 * A) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden_sq_le
    exact le_trans hM_le (le_trans hfrac1 hfrac2)
  generalize hm : minimaxRisk N (weightedClass 0 L WeightVector.wg R d) = m
  induction m with
  | bot =>
    exfalso
    have h0 := hall 0
    rw [hm] at h0
    exact not_le_of_gt (EReal.bot_lt_coe 0) h0
  | top => rfl
  | coe r =>
    exfalso
    have hr := hall (r + 1)
    rw [hm, EReal.coe_le_coe_iff] at hr
    linarith

/-! ### Balanced slice and gradient class (Appendix B.2) -/

/-- Proof of Proposition B.2 (`P:balanced-risk-coefficient`). -/
theorem balanced_slice_riskCoefficient
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    IsRiskCoefficient N q (WeightVector.balanced q u) (balancedRiskCoeff N q u) :=
  ExplicitCoefficients.balanced_slice_riskCoefficient hq0 hq1 hu0 hu1 hN

/-- Proof of Eq. (B.9). -/
theorem balanced_slice_exact_minimax_risk
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 < μ) (hμL : μ < L)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 < R)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    let q := μ / L
    minimaxRisk N (weightedClass μ L (WeightVector.balanced q u) R d) =
      ((L / 2 * balancedRiskCoeff N q u * R ^ 2 : ℝ) : EReal) := by
  intro q
  have hq0 : 0 < q := div_pos hμ0 hL
  have hq1 : q < 1 := (div_lt_one hL).mpr hμL
  have hw := WeightVector.balanced_isSimplex hq0.le hq1.le hu0 hu1
  have hrc := balanced_slice_riskCoefficient hq0 hq1 hu0 hu1 hN
  have hmain := exact_weighted_minimax_risk hL hμ0.le hμL hN hw (Or.inl hq0)
  exact (hmain.2 (balancedRiskCoeff N q u) hrc).1 hR hd

/-- Proof of the closed-form initial-gradient risk bound (Appendix B.2). -/
theorem gradient_class_exact_minimax_risk
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 < μ) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    {Rg : ℝ} (hRg : 0 < Rg)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    let q := μ / L
    minimaxRisk N (gradientClass μ L Rg d) =
      (((1 - q) * Rg ^ 2 / (2 * μ * balancedChi q N ^ 2) : ℝ) : EReal) := by
  intro q
  have hq0 : 0 < q := div_pos hμ0 hL
  have hq1 : q < 1 := (div_lt_one hL).mpr hμL
  have hbal0 : WeightVector.balanced q 0 = WeightVector.wg := by
    ext <;> simp [WeightVector.balanced, WeightVector.wg]
  rw [← weightedClass_wg_eq_gradientClass hL hRg.le d, ← hbal0]
  have hslice := balanced_slice_exact_minimax_risk hL hμ0 hμL le_rfl zero_le_one hN
    (div_pos hRg hL) hd
  rw [hslice, balancedRiskCoeff_zero hN hq0 hq1]
  congr 1
  have hL_ne : L ≠ 0 := hL.ne'
  have hμ_ne : μ ≠ 0 := hμ0.ne'
  have hχ_ne : balancedChi q N ≠ 0 := (balancedChi_pos hq0 hq1 N hN).ne'
  dsimp only [q]
  field_simp

/-! ### ITEM-f rate correspondence (Appendix B.3) -/

/-- Proof of Proposition B.3 (`P:gap-correspondence`). -/
theorem itemf_rate_correspondence
    {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (params : ItemfParameters N q) :
    IsRiskCoefficient N q WeightVector.wf (1 / params.upsilon ^ 2) :=
  ExplicitCoefficients.itemf_rate_correspondence hN hq0 hq1 params

/-- Proof of the ITEM-f exact minimax risk corollary (Proposition B.3). -/
theorem itemf_exact_minimax_risk
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 < μ) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    (params : ItemfParameters N (μ / L))
    {Rf : ℝ} (hRf : 0 < Rf)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    minimaxRisk N (functionValueClass μ L Rf d) =
      ((Rf / params.upsilon ^ 2 : ℝ) : EReal) := by
  have hq0 : 0 < μ / L := div_pos hμ0 hL
  have hq1 : μ / L < 1 := (div_lt_one hL).mpr hμL
  have hrc := itemf_rate_correspondence hN hq0 hq1 params
  have hmain := exact_weighted_minimax_risk hL hμ0.le hμL hN WeightVector.wf_isSimplex (Or.inl hq0)
  rw [← weightedClass_wf_eq_functionValueClass hL hRf.le d]
  have hR_pos : 0 < Real.sqrt (2 * Rf / L) := Real.sqrt_pos.mpr (by positivity)
  have heq := (hmain.2 (1 / params.upsilon ^ 2) hrc).1 hR_pos hd
  rw [heq]
  congr 1
  rw [Real.sq_sqrt (by positivity)]
  have hL_ne : L ≠ 0 := hL.ne'
  have hυ_ne : params.upsilon ≠ 0 := (zero_lt_one.trans params.upsilon_gt_one).ne'
  field_simp

end WeightedOracleComplexity.Proofs
