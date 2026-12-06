module

public import WeightedOracleComplexity.Proofs.RecurrenceProps

/-!
# Explicit Risk Coefficients and `√q` Membership (Lemma 4.4 & Appendix B)

This file proves the explicit risk-coefficient characterizations from Lemma 4.4 and Appendix B of
[arXiv:2609.33360](https://arxiv.org/abs/2609.33360) directly from `Proofs/RecurrenceProps.lean`:

* **Proposition B.1 (`P:convex-weighted-risk-coefficient`)**:
  `convex_weighted_riskCoefficient` (`IsRiskCoefficient N 0 w (convexRiskCoeff N w)`).
* **Lemma 4.4 (`L:sqrtq-membership`) & Proposition B.2 (`P:balanced-risk-coefficient`)**:
  `sqrtq_mem_orderedRadii` (`IsOrderedRadius N q (Real.sqrt q)`) and
  `balanced_slice_riskCoefficient`, proved algebraically via the rational parametrization
  `(a_{N+1-k}(√q), b_{N+1-k}(√q)) = ((χ_k^2 - 1)/(χ_k^2 + 1), 2 √q χ_k / (χ_k^2 + 1))`.
* **Proposition B.3 (`P:gap-correspondence`)**:
  `itemf_rate_correspondence` (`IsRiskCoefficient N q WeightVector.wf (1 / params.upsilon ^ 2)`).
-/

@[expose] public section

namespace WeightedOracleComplexity.Proofs.ExplicitCoefficients

/-! ### Proposition B.1: Smooth convex boundary (`q = 0`, `w_x > 0`) -/

/-- For a simplex weight `w` with `w_x > 0`, every `Θ_k(w)` (`k ≥ 1`) is strictly positive. -/
lemma convexTheta_pos {w : WeightVector} (hw : w.IsSimplex) (hwx : 0 < w.x) :
    ∀ k : ℕ, 1 ≤ k → 0 < convexTheta w k
  | 0, hk => by omega
  | 1, _ => by
    simp only [convexTheta]
    have hnum : 0 < w.x + w.f + Real.sqrt w.x := by
      have hsq : 0 < Real.sqrt w.x := Real.sqrt_pos.mpr hwx
      linarith [hw.2.1]
    exact Real.sqrt_pos.mpr (div_pos hnum (by positivity))
  | k + 2, _ => by
    simp only [convexTheta]
    have hrad : 0 ≤ 1 + 4 * convexTheta w (k + 1) ^ 2 := by positivity
    have hsq : 0 ≤ Real.sqrt (1 + 4 * convexTheta w (k + 1) ^ 2) := Real.sqrt_nonneg _
    linarith

/-- Quadratic recurrence identity `Θ_{k+1}(w)^2 - Θ_{k+1}(w) = Θ_k(w)^2` for `k ≥ 1`. -/
lemma convexTheta_sq_sub_self (w : WeightVector) :
    ∀ k : ℕ, 1 ≤ k → convexTheta w (k + 1) ^ 2 - convexTheta w (k + 1) = convexTheta w k ^ 2
  | 0, hk => by omega
  | k + 1, _ => by
    simp only [convexTheta]
    have hrad : 0 ≤ 1 + 4 * convexTheta w (k + 1) ^ 2 := by positivity
    have hsq : Real.sqrt (1 + 4 * convexTheta w (k + 1) ^ 2) ^ 2 =
        1 + 4 * convexTheta w (k + 1) ^ 2 := Real.sq_sqrt hrad
    linear_combination (1 / 4 : ℝ) * hsq

/-- Strict monotonicity `Θ_k(w) < Θ_{k+1}(w)` for `k ≥ 1`. -/
lemma convexTheta_strictMono {w : WeightVector} (hw : w.IsSimplex) (hwx : 0 < w.x)
    {k : ℕ} (hk : 1 ≤ k) :
    convexTheta w k < convexTheta w (k + 1) := by
  cases k with
  | zero => omega
  | succ m =>
    have hθ : 0 < convexTheta w (m + 1) := convexTheta_pos hw hwx (m + 1) (by omega)
    simp only [convexTheta]
    have hlt : 2 * convexTheta w (m + 1) - 1 <
        Real.sqrt (1 + 4 * convexTheta w (m + 1) ^ 2) := by
      by_cases hneg : 2 * convexTheta w (m + 1) - 1 ≤ 0
      · have hpos : 0 < Real.sqrt (1 + 4 * convexTheta w (m + 1) ^ 2) :=
          Real.sqrt_pos.mpr (by positivity)
        linarith
      · have hpos : 0 < 2 * convexTheta w (m + 1) - 1 := not_le.mp hneg
        rw [← Real.sqrt_sq hpos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith

/-- **Proposition B.1 (`P:convex-weighted-risk-coefficient`)**: At `q = 0`, for any simplex weight
`w` with `w_x > 0` and any `N ≥ 1`, `convexRiskCoeff N w` is a risk coefficient for `w`. -/
theorem convex_weighted_riskCoefficient
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex) (hwx : 0 < w.x) :
    IsRiskCoefficient N 0 w (convexRiskCoeff N w) := by
  set θN := convexTheta w N
  have hθN_pos : 0 < θN := convexTheta_pos hw hwx N hN
  set S := Real.sqrt (1 + 8 * θN ^ 2)
  have hS_sq : S ^ 2 = 1 + 8 * θN ^ 2 := Real.sq_sqrt (by positivity)
  have hS_gt : 1 < S := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  set T := (1 + S) / 2
  have hT_gt : 1 < T := by dsimp only [T]; linarith
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt
  have hT_ne : T ≠ 0 := hT_pos.ne'
  have hT_quad : T ^ 2 - T = 2 * θN ^ 2 := by
    dsimp only [T]
    linear_combination (1 / 4 : ℝ) * hS_sq
  set r := T⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hT_pos
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ hT_gt
  have hrT : r * T = 1 := inv_mul_cancel₀ hT_ne
  set η := convexRiskCoeff N w
  have hη_eq : η = r ^ 2 / w.x := by
    have hwx_ne : w.x ≠ 0 := hwx.ne'
    have h2T : 1 + S = 2 * T := by dsimp only [T]; ring
    dsimp only [η, convexRiskCoeff, r]
    change 4 / (w.x * (1 + S) ^ 2) = T⁻¹ ^ 2 / w.x
    rw [h2T]
    field_simp
    ring
  have hη_pos : 0 < η := by
    rw [hη_eq]
    exact div_pos (sq_pos_of_pos hr_pos) hwx
  have hr2_eq : inducedRadiusSq 0 w η = r ^ 2 := by
    simp only [inducedRadiusSq, sub_zero, one_mul, zero_mul, zero_add]
    rw [hη_eq]
    field_simp [hwx.ne']
  have hr2_pos : 0 < inducedRadiusSq 0 w η := by
    rw [hr2_eq]
    exact sq_pos_of_pos hr_pos
  have hr_eq : inducedRadius 0 w η = r := by
    unfold inducedRadius
    rw [hr2_eq, Real.sqrt_sq hr_pos.le]
  have hseq : ∀ k, 1 ≤ k → k ≤ N →
      seqA N 0 r k = 1 - 2 * r ^ 2 * convexTheta w k ^ 2 ∧ seqB N 0 r k = r := by
    intro k hk1 hkN
    induction hd : N - k generalizing k with
    | zero =>
      have hkEq : k = N := by omega
      subst hkEq
      constructor
      · rw [seqA_terminal]
        change r = 1 - 2 * r ^ 2 * θN ^ 2
        linear_combination -r ^ 2 * hT_quad + (r * T + 1 - r) * hrT
      · simp [seqB_terminal]
    | succ d ih =>
      have hklt : k < N := by omega
      obtain ⟨ha_succ, hb_succ⟩ := ih (k + 1) (by omega) (by omega) (by omega)
      have hθk1_pos : 0 < convexTheta w (k + 1) := convexTheta_pos hw hwx (k + 1) (by omega)
      have hc_eq : seqC N 0 r (k + 1) = 2 * r * convexTheta w (k + 1) := by
        unfold seqC
        rw [ha_succ]
        have hrad : (1 - (1 - 2 * r ^ 2 * convexTheta w (k + 1) ^ 2)) *
            (1 + (1 - 0) + 0 * (1 - 2 * r ^ 2 * convexTheta w (k + 1) ^ 2)) =
            (2 * r * convexTheta w (k + 1)) ^ 2 := by ring
        rw [hrad, Real.sqrt_sq (by positivity)]
      have hd_eq : seqD N 0 r (k + 1) = 1 := by simp [seqD]
      constructor
      · rw [seqA_step hk1 hklt 0 r, hd_eq, ha_succ, hc_eq, hb_succ]
        have hquad := convexTheta_sq_sub_self w k hk1
        linear_combination -2 * r ^ 2 * hquad
      · rw [seqB_step hk1 hklt 0 r, hd_eq, hb_succ]
        ring
  have hord : IsOrderedRadius N 0 r := by
    rw [isOrderedRadius_iff_strict le_rfl zero_lt_one]
    have ha1 : seqA N 0 r 1 = 1 - 2 * r ^ 2 * convexTheta w 1 ^ 2 := (hseq 1 le_rfl hN).1
    have hb1 : seqB N 0 r 1 = r := (hseq 1 le_rfl hN).2
    have hθ1_pos : 0 < convexTheta w 1 := convexTheta_pos hw hwx 1 le_rfl
    refine ⟨hr_pos, hr_lt, ?_, fun k hk ↦ ?_,
      by rw [seqA_terminal]; exact hr_pos, by rw [hb1]; exact hr_pos⟩
    · rw [ha1]
      have : 0 < 2 * r ^ 2 * convexTheta w 1 ^ 2 := by positivity
      linarith
    · rw [Finset.mem_Ico] at hk
      rw [(hseq (k + 1) (by omega) hk.2).1, (hseq k hk.1 (by omega)).1]
      have hθk_pos : 0 < convexTheta w k := convexTheta_pos hw hwx k hk.1
      have hθ_lt : convexTheta w k < convexTheta w (k + 1) := convexTheta_strictMono hw hwx hk.1
      have hsq_lt : convexTheta w k ^ 2 < convexTheta w (k + 1) ^ 2 := by nlinarith
      have hr2_p : 0 < 2 * r ^ 2 := by positivity
      nlinarith
  refine ⟨hη_pos.le, hr2_pos, ?_, ?_⟩
  · rw [hr_eq]
    exact hord
  · rw [hr_eq, (hseq 1 le_rfl hN).1, (hseq 1 le_rfl hN).2]
    have hθ1_sq : convexTheta w 1 ^ 2 = (w.x + w.f + Real.sqrt w.x) / (2 * w.x) := by
      simp only [convexTheta]
      have hnum : 0 ≤ w.x + w.f + Real.sqrt w.x := by
        have hsq : 0 ≤ Real.sqrt w.x := Real.sqrt_nonneg w.x
        linarith [hw.2.1]
      exact Real.sq_sqrt (div_nonneg hnum (by positivity))
    have hsqrt_η : Real.sqrt (η / (1 - 0)) = r / Real.sqrt w.x := by
      rw [sub_zero, div_one, hη_eq, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr_pos.le]
    rw [hsqrt_η, hη_eq, hθ1_sq]
    have hwx_ne : w.x ≠ 0 := hwx.ne'
    have hsqx_ne : Real.sqrt w.x ≠ 0 := (Real.sqrt_pos.mpr hwx).ne'
    have hsqx_sq : Real.sqrt w.x ^ 2 = w.x := Real.sq_sqrt hwx.le
    field_simp
    nlinarith

/-! ### Lemma 4.4 (`L:sqrtq-membership`) & Proposition B.2 (`P:balanced-risk-coefficient`) -/

/-- For `q ∈ (0, 1)`, every `χ_k` (`k ≥ 1`) satisfies `1 < χ_k`. -/
lemma balancedChi_gt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ k : ℕ, 1 ≤ k → 1 < balancedChi q k
  | 0, hk => by omega
  | 1, _ => by
    simp only [balancedChi]
    have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
    have hsq_lt : Real.sqrt q < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hq0.le hq1
    have hden : 0 < 1 - Real.sqrt q := sub_pos.mpr hsq_lt
    have hgt : 1 < (1 + Real.sqrt q) / (1 - Real.sqrt q) := by
      rw [one_lt_div hden]
      linarith
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((1 + Real.sqrt q) / (1 - Real.sqrt q)) :=
        Real.sqrt_lt_sqrt zero_le_one hgt
  | k + 2, _ => by
    have ih := balancedChi_gt_one hq0 hq1 (k + 1) (by omega)
    simp only [balancedChi]
    have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
    have hsq_lt : Real.sqrt q < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hq0.le hq1
    have hden : 0 < 1 - Real.sqrt q := sub_pos.mpr hsq_lt
    have h1 : balancedChi q (k + 1) < balancedChi q (k + 1) / (1 - Real.sqrt q) := by
      rw [lt_div_iff₀ hden]
      nlinarith
    have h2 : 0 < Real.sqrt q / (balancedChi q (k + 1) +
        Real.sqrt (balancedChi q (k + 1) ^ 2 + (1 - q))) := by
      have hsum : 0 < balancedChi q (k + 1) +
          Real.sqrt (balancedChi q (k + 1) ^ 2 + (1 - q)) := by
        linarith [Real.sqrt_nonneg (balancedChi q (k + 1) ^ 2 + (1 - q))]
      exact div_pos hsq_pos hsum
    linarith

/-- Strict monotonicity `χ_k < χ_{k+1}` for `k ≥ 1` and `q ∈ (0, 1)`. -/
lemma balancedChi_strictMono {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    balancedChi q k < balancedChi q (k + 1) := by
  cases k with
  | zero => omega
  | succ m =>
    have hχ : 0 < balancedChi q (m + 1) := balancedChi_pos hq0 hq1 (m + 1) (by omega)
    have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
    have hsq_lt : Real.sqrt q < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hq0.le hq1
    have hden : 0 < 1 - Real.sqrt q := sub_pos.mpr hsq_lt
    simp only [balancedChi]
    have h1 : balancedChi q (m + 1) < balancedChi q (m + 1) / (1 - Real.sqrt q) := by
      rw [lt_div_iff₀ hden]
      nlinarith
    have h2 : 0 ≤ Real.sqrt q / (balancedChi q (m + 1) +
        Real.sqrt (balancedChi q (m + 1) ^ 2 + (1 - q))) := by
      positivity
    linarith

/-- Rationalized form of the `χ_k` recurrence (Appendix B.2):
`χ_{k+1} = (χ_k + √q √(χ_k^2 + (1 - q))) / (1 - q)` for `k ≥ 1`. -/
lemma balancedChi_succ_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    balancedChi q (k + 1) =
      (balancedChi q k + Real.sqrt q * Real.sqrt (balancedChi q k ^ 2 + (1 - q))) / (1 - q) := by
  cases k with
  | zero => omega
  | succ m =>
    set χ := balancedChi q (m + 1)
    set sq := Real.sqrt q
    set s := Real.sqrt (χ ^ 2 + (1 - q))
    have hqBar : 0 < 1 - q := sub_pos.mpr hq1
    have hsq_lt : sq < 1 := by
      dsimp only [sq]
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hq0.le hq1
    have hsq_sq : sq ^ 2 = q := Real.sq_sqrt hq0.le
    have hs_sq : s ^ 2 = χ ^ 2 + (1 - q) := Real.sq_sqrt (by positivity)
    have hχ_pos : 0 < χ := balancedChi_pos hq0 hq1 (m + 1) (by omega)
    have hsum_pos : 0 < χ + s := by linarith [Real.sqrt_nonneg (χ ^ 2 + (1 - q))]
    have h1msq_ne : 1 - sq ≠ 0 := (sub_pos.mpr hsq_lt).ne'
    have hqBar_ne : 1 - q ≠ 0 := hqBar.ne'
    have hsum_ne : χ + s ≠ 0 := hsum_pos.ne'
    have hs_sq' : s ^ 2 = χ ^ 2 + (1 - sq ^ 2) := by rw [hsq_sq]; exact hs_sq
    change χ / (1 - sq) + sq / (χ + s) = (χ + sq * s) / (1 - q)
    rw [← hsq_sq] at hqBar_ne ⊢
    field_simp
    linear_combination -(sq * (1 - sq)) * hs_sq'

/-- Rational parametrization of the paired backward sequence at radius `r = √q` (Eq. (B.7)):
`(a_{N+1-k}(√q), b_{N+1-k}(√q)) = ((χ_k^2 - 1)/(χ_k^2 + 1), 2 √q χ_k / (χ_k^2 + 1))`
for all `1 ≤ k ≤ N`. -/
lemma seqAB_sqrtq_eq {N : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ k : ℕ, 1 ≤ k → k ≤ N →
      seqA N q (Real.sqrt q) (N + 1 - k) =
        (balancedChi q k ^ 2 - 1) / (balancedChi q k ^ 2 + 1) ∧
      seqB N q (Real.sqrt q) (N + 1 - k) =
        2 * Real.sqrt q * balancedChi q k / (balancedChi q k ^ 2 + 1) := by
  intro k hk1 hkN
  set sq := Real.sqrt q
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hq0
  have hsq_lt : sq < 1 := by
    dsimp only [sq]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq0.le hq1
  have hsq_sq : sq ^ 2 = q := Real.sq_sqrt hq0.le
  have hqBar : 0 < 1 - q := sub_pos.mpr hq1
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hidx : N + 1 - 1 = N := by omega
      rw [hidx, seqA_terminal, seqB_terminal]
      have h1msq : 0 < 1 - sq := sub_pos.mpr hsq_lt
      have hχ1_pos : 0 < balancedChi q 1 := balancedChi_pos hq0 hq1 1 le_rfl
      have hχ1_sq : balancedChi q 1 ^ 2 = (1 + sq) / (1 - sq) := by
        simp only [balancedChi]
        exact Real.sq_sqrt (div_nonneg (by positivity) h1msq.le)
      have hden_ne : balancedChi q 1 ^ 2 + 1 ≠ 0 := by positivity
      constructor
      · rw [hχ1_sq]
        field_simp [h1msq.ne']
        ring
      · have hlhs_nn : 0 ≤ Real.sqrt (1 - q) * sq := by positivity
        have hrhs_nn : 0 ≤ 2 * sq * balancedChi q 1 / (balancedChi q 1 ^ 2 + 1) := by positivity
        have hsq_eq : (Real.sqrt (1 - q) * sq) ^ 2 =
            (2 * sq * balancedChi q 1 / (balancedChi q 1 ^ 2 + 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hqBar.le, div_pow, mul_pow, mul_pow, hχ1_sq, ← hsq_sq]
          field_simp [h1msq.ne']
          ring
        nlinarith
    | succ m' =>
      set k := m' + 1
      obtain ⟨ha, hb⟩ := ih (by omega) (by omega)
      set χ := balancedChi q k
      set χ' := balancedChi q (k + 1)
      set s := Real.sqrt (χ ^ 2 + (1 - q))
      have hχ_pos : 0 < χ := balancedChi_pos hq0 hq1 k (by omega)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hs_sq : s ^ 2 = χ ^ 2 + (1 - q) := Real.sq_sqrt (by positivity)
      have hχ'_eq : χ' = (χ + sq * s) / (1 - q) := balancedChi_succ_eq hq0 hq1 (by omega)
      have hden_pos : 0 < χ ^ 2 + 1 := by positivity
      have hden_ne : χ ^ 2 + 1 ≠ 0 := hden_pos.ne'
      have hidx_eq : N + 1 - (k + 1) = (N + 1 - k) - 1 := by omega
      have hge2 : 2 ≤ N + 1 - k := by omega
      have hleN : N + 1 - k ≤ N := by omega
      have hd_eq : seqD N q sq (N + 1 - k) = (χ ^ 2 + 1 - 2 * q) / (χ ^ 2 + 1) := by
        unfold seqD
        rw [ha]
        field_simp
        ring
      have hc_eq : seqC N q sq (N + 1 - k) = 2 * s / (χ ^ 2 + 1) := by
        unfold seqC
        rw [ha]
        have hrad : (1 - (χ ^ 2 - 1) / (χ ^ 2 + 1)) *
            (1 + (1 - q) + q * ((χ ^ 2 - 1) / (χ ^ 2 + 1))) =
            (2 * s / (χ ^ 2 + 1)) ^ 2 := by
          field_simp
          linear_combination -4 * hs_sq
        rw [hrad, Real.sqrt_sq (by positivity)]
      set P := (χ + sq * s) ^ 2
      have hP_eq : P = (1 + q) * χ ^ 2 + q * (1 - q) + 2 * sq * χ * s := by
        dsimp only [P]
        linear_combination q * hs_sq + s ^ 2 * hsq_sq
      have hden'_pos : 0 < P + (1 - q) ^ 2 := by positivity
      have hden'_ne : P + (1 - q) ^ 2 ≠ 0 := hden'_pos.ne'
      have hχ'2_pos : 0 < χ' ^ 2 + 1 := by positivity
      have hχ'2_ne : χ' ^ 2 + 1 ≠ 0 := hχ'2_pos.ne'
      have hqBar_ne : 1 - q ≠ 0 := hqBar.ne'
      constructor
      · rw [hidx_eq, seqA_pred hge2 hleN q sq, hd_eq, ha, hc_eq, hb, hχ'_eq]
        have hrhs : (((χ + sq * s) / (1 - q)) ^ 2 - 1) / (((χ + sq * s) / (1 - q)) ^ 2 + 1) =
            (P - (1 - q) ^ 2) / (P + (1 - q) ^ 2) := by
          dsimp only [P]
          field_simp
        rw [hrhs]
        field_simp
        rw [hP_eq]
        linear_combination 8 * q * χ ^ 2 * hs_sq + 8 * χ ^ 2 * s ^ 2 * hsq_sq
      · rw [hidx_eq, seqB_pred hge2 hleN q sq, hd_eq, ha, hc_eq, hb, hχ'_eq]
        have hrhs : 2 * sq * ((χ + sq * s) / (1 - q)) / (((χ + sq * s) / (1 - q)) ^ 2 + 1) =
            2 * sq * (1 - q) * (χ + sq * s) / (P + (1 - q) ^ 2) := by
          dsimp only [P]
          field_simp
        rw [hrhs]
        field_simp
        rw [hP_eq]
        have hs_sq' : s ^ 2 = χ ^ 2 + (1 - sq ^ 2) := by rw [hsq_sq]; exact hs_sq
        rw [← hsq_sq]
        ring_nf
        rw [hs_sq']
        ring

/-- **Lemma 4.4 (`L:sqrtq-membership`)**: For every `N ≥ 1` and `q ∈ (0, 1)`,
`√q ∈ 𝒪_N(q)`. -/
theorem sqrtq_mem_orderedRadii {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsOrderedRadius N q (Real.sqrt q) := by
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq_lt : Real.sqrt q < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq0.le hq1
  rw [isOrderedRadius_iff_strict hq0.le hq1]
  have h1 := seqAB_sqrtq_eq (N := N) hq0 hq1 N hN le_rfl
  rw [show N + 1 - N = 1 by omega] at h1
  have hχN_pos : 0 < balancedChi q N := balancedChi_pos hq0 hq1 N hN
  refine ⟨hsq_pos, hsq_lt, ?_, fun k hk ↦ ?_, by rw [seqA_terminal]; exact hsq_pos, ?_⟩
  · rw [h1.1, div_lt_one (by positivity)]
    linarith
  · rw [Finset.mem_Ico] at hk
    set m := N - k
    have hm1 : 1 ≤ m := by omega
    have hmN : m ≤ N := by omega
    have hprev := (seqAB_sqrtq_eq (N := N) hq0 hq1 m hm1 hmN).1
    have hcurr := (seqAB_sqrtq_eq (N := N) hq0 hq1 (m + 1) (by omega) (by omega)).1
    rw [show N + 1 - m = k + 1 by omega] at hprev
    rw [show N + 1 - (m + 1) = k by omega] at hcurr
    rw [hprev, hcurr, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hχm_pos : 0 < balancedChi q m := balancedChi_pos hq0 hq1 m hm1
    have hχ_lt : balancedChi q m < balancedChi q (m + 1) := balancedChi_strictMono hq0 hq1 hm1
    nlinarith
  · rw [h1.2]
    exact div_pos (by positivity) (by positivity)

/-- **Proposition B.2 (`P:balanced-risk-coefficient`)**: For `q ∈ (0, 1)`, `u ∈ [0, 1]`, and
`N ≥ 1`, `balancedRiskCoeff N q u` is a risk coefficient for `w(u) = (q u, (1 - q) u, 1 - u)`. -/
theorem balanced_slice_riskCoefficient
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {u : ℝ} (hu0 : 0 ≤ u) (_hu1 : u ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    IsRiskCoefficient N q (WeightVector.balanced q u) (balancedRiskCoeff N q u) := by
  set w := WeightVector.balanced q u
  set η := balancedRiskCoeff N q u
  set χ := balancedChi q N
  set sq := Real.sqrt q
  set qBar := 1 - q
  have hqBar : 0 < qBar := sub_pos.mpr hq1
  have hχ_pos : 0 < χ := balancedChi_pos hq0 hq1 N hN
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hq0
  have hsq_sq : sq ^ 2 = q := Real.sq_sqrt hq0.le
  set rad := q * χ ^ 2 + 2 * qBar * u * (1 + χ ^ 2)
  have hrad_nn : 0 ≤ rad := by positivity
  set D := sq * χ + Real.sqrt rad
  have hD_pos : 0 < D := by
    have h1 : 0 < sq * χ := mul_pos hsq_pos hχ_pos
    have h2 : 0 ≤ Real.sqrt rad := Real.sqrt_nonneg _
    linarith
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hη_eq : η = 4 * qBar / D ^ 2 := rfl
  have hη_pos : 0 < η := by
    rw [hη_eq]
    exact div_pos (by positivity) (sq_pos_of_pos hD_pos)
  have hr2_eq : inducedRadiusSq q w η = q := by
    simp only [inducedRadiusSq, w, WeightVector.balanced]
    ring
  have hr_eq : inducedRadius q w η = sq := by
    unfold inducedRadius
    rw [hr2_eq]
  have hord : IsOrderedRadius N q (inducedRadius q w η) := by
    rw [hr_eq]
    exact sqrtq_mem_orderedRadii hN hq0 hq1
  refine ⟨hη_pos.le, by rw [hr2_eq]; exact hq0, hord, ?_⟩
  have h1 := seqAB_sqrtq_eq (N := N) hq0 hq1 N hN le_rfl
  rw [show N + 1 - N = 1 by omega] at h1
  rw [hr_eq, h1.1, h1.2]
  have hwf : w.x + w.f = u := by
    simp only [w, WeightVector.balanced]
    ring
  rw [hwf]
  have hsqrt_η : Real.sqrt (η / (1 - q)) = 2 / D := by
    have hdiv : η / (1 - q) = (2 / D) ^ 2 := by
      rw [hη_eq]
      change 4 * qBar / D ^ 2 / qBar = (2 / D) ^ 2
      field_simp [hqBar.ne']
      ring
    rw [hdiv, Real.sqrt_sq (by positivity)]
  rw [hsqrt_η, hη_eq]
  have hrad_sq : Real.sqrt rad ^ 2 = rad := Real.sq_sqrt hrad_nn
  have hden_ne : χ ^ 2 + 1 ≠ 0 := by positivity
  change (χ ^ 2 - 1) / (χ ^ 2 + 1) + 4 * qBar / D ^ 2 * u +
    2 / D * (2 * sq * χ / (χ ^ 2 + 1)) = 1
  field_simp
  dsimp only [D]
  ring_nf
  rw [hrad_sq, hsq_sq]
  dsimp only [rad, qBar]
  ring

/-! ### Proposition B.3: ITEM-f rate correspondence (`q ∈ (0, 1)`, `w = w^f`) -/

/-- **Proposition B.3 (`P:gap-correspondence`)**: Given ITEM-f parameters `(Υ_N, α, β)`
satisfying Eqs. (B.10)–(B.14), `1 / Υ_N^2` is a risk coefficient for `w^f`. -/
theorem itemf_rate_correspondence
    {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (params : ItemfParameters N q) :
    IsRiskCoefficient N q WeightVector.wf (1 / params.upsilon ^ 2) := by
  set υ := params.upsilon
  have hυ_gt : 1 < υ := params.upsilon_gt_one
  have hυ_pos : 0 < υ := zero_lt_one.trans hυ_gt
  have hυ_ne : υ ≠ 0 := hυ_pos.ne'
  have hqBar : 0 < 1 - q := sub_pos.mpr hq1
  set η := 1 / υ ^ 2
  have hη_pos : 0 < η := by positivity
  have hυ2_sub : 0 < υ ^ 2 - 1 := by nlinarith
  have hr2_eq : inducedRadiusSq q WeightVector.wf η = q * (υ ^ 2 - 1) / υ ^ 2 := by
    simp only [inducedRadiusSq, WeightVector.wf, η]
    field_simp
    ring
  have hr2_pos : 0 < inducedRadiusSq q WeightVector.wf η := by
    rw [hr2_eq]
    positivity
  set r := inducedRadius q WeightVector.wf η
  have hr_eq : r = Real.sqrt q * Real.sqrt (υ ^ 2 - 1) / υ := by
    dsimp only [r]
    unfold inducedRadius
    rw [hr2_eq, Real.sqrt_div (by positivity), Real.sqrt_mul hq0.le, Real.sqrt_sq hυ_pos.le]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_lt : r < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hr2_pos.le (by
      rw [hr2_eq, div_lt_one (sq_pos_of_pos hυ_pos)]
      nlinarith)
  have hα_mono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ N → params.α i ≤ params.α j := by
    intro i j hi1 hij hjN
    induction hd : j - i generalizing j with
    | zero =>
      have : j = i := by omega
      subst this
      exact le_rfl
    | succ d ih =>
      have h1 := params.alpha_strictMono (j - 1) (by omega) (by omega)
      have h2 := ih (j - 1) (by omega) (by omega) (by omega)
      rw [show j - 1 + 1 = j by omega] at h1
      exact h2.trans h1.le
  have hα_bounds : ∀ k, 1 ≤ k → k ≤ N → 0 < params.α k ∧ params.α k < υ := by
    intro k hk1 hkN
    exact ⟨params.alpha_one_pos.trans_le (hα_mono 1 k le_rfl hk1 hkN),
      (hα_mono k N hk1 hkN le_rfl).trans_lt params.alpha_last_lt⟩
  have hseq : ∀ k, 1 ≤ k → k ≤ N →
      seqA N q r k = 1 - params.α k / υ ∧ seqB N q r k = Real.sqrt q * params.β k / υ := by
    intro k hk1 hkN
    induction hd : N - k generalizing k with
    | zero =>
      have hkEq : k = N := by omega
      subst hkEq
      constructor
      · rw [seqA_terminal, hr_eq, params.terminal_alpha]
        field_simp
        ring
      · rw [seqB_terminal, hr_eq, params.terminal_beta]
        field_simp
        ring
    | succ d ih =>
      have hklt : k < N := by omega
      obtain ⟨ha_succ, hb_succ⟩ := ih (k + 1) (by omega) (by omega) (by omega)
      obtain ⟨hα0, hα1⟩ := hα_bounds (k + 1) (by omega) hklt
      have ha_pos : 0 < seqA N q r (k + 1) := by
        rw [ha_succ, sub_pos, div_lt_one hυ_pos]
        exact hα1
      have ha_lt : seqA N q r (k + 1) < 1 := by
        rw [ha_succ]
        have : 0 < params.α (k + 1) / υ := div_pos hα0 hυ_pos
        linarith
      have hrad : 0 ≤ (1 - seqA N q r (k + 1)) * (1 + (1 - q) + q * seqA N q r (k + 1)) :=
        (radicand_pos_of_mem_Ioo hq0.le hq1 ha_pos ha_lt).le
      set dHat := 1 - q * params.α (k + 1) / υ
      set sHat := Real.sqrt (1 - dHat ^ 2)
      have hd_eq : seqD N q r (k + 1) = dHat := by
        unfold seqD
        rw [ha_succ]
        dsimp only [dHat]
        ring
      have hiso := seqD_sq_add_mul_seqC_sq hrad
      rw [hd_eq] at hiso
      have hsq_c : Real.sqrt q * seqC N q r (k + 1) = sHat := by
        have hlhs_nn : 0 ≤ Real.sqrt q * seqC N q r (k + 1) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hrhs_nn : 0 ≤ sHat := Real.sqrt_nonneg _
        have h1d2_nn : 0 ≤ 1 - dHat ^ 2 := by
          have : 0 ≤ q * seqC N q r (k + 1) ^ 2 := mul_nonneg hq0.le (sq_nonneg _)
          linarith
        have hsq_eq : (Real.sqrt q * seqC N q r (k + 1)) ^ 2 = sHat ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hq0.le, Real.sq_sqrt h1d2_nn]
          linarith
        nlinarith
      have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
      have hc_eq : seqC N q r (k + 1) = sHat / Real.sqrt q := by
        rw [eq_div_iff hsq_ne]
        linarith
      have hstep_a := params.step_alpha k hk1 hklt
      have hstep_b := params.step_beta k hk1 hklt
      dsimp only at hstep_a hstep_b
      constructor
      · rw [seqA_step hk1 hklt q r, hd_eq, ha_succ, hc_eq, hb_succ]
        have hcalc : dHat * (1 - params.α (k + 1) / υ) +
            sHat / Real.sqrt q * (Real.sqrt q * params.β (k + 1) / υ) =
            (dHat * (υ - params.α (k + 1)) + sHat * params.β (k + 1)) / υ := by
          field_simp
        rw [hcalc, ← hstep_a]
        field_simp
        rfl
      · rw [seqB_step hk1 hklt q r, hd_eq, ha_succ, hc_eq, hb_succ]
        have hsq_sq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
        have hcalc : -q * (sHat / Real.sqrt q) * (1 - params.α (k + 1) / υ) +
            dHat * (Real.sqrt q * params.β (k + 1) / υ) =
            Real.sqrt q * (-sHat * (υ - params.α (k + 1)) + dHat * params.β (k + 1)) / υ := by
          field_simp
          rw [hsq_sq]
          ring
        rw [hcalc, ← hstep_b]
  have hord : IsOrderedRadius N q r := by
    rw [isOrderedRadius_iff_strict hq0.le hq1]
    have h1 := hseq 1 le_rfl hN
    refine ⟨hr_pos, hr_lt, ?_, fun k hk ↦ ?_, by rw [seqA_terminal]; exact hr_pos, ?_⟩
    · rw [h1.1]
      have : 0 < params.α 1 / υ := div_pos params.alpha_one_pos hυ_pos
      linarith
    · rw [Finset.mem_Ico] at hk
      rw [(hseq (k + 1) (by omega) hk.2).1, (hseq k hk.1 (by omega)).1]
      have hlt : params.α k / υ < params.α (k + 1) / υ :=
        div_lt_div_of_pos_right (params.alpha_strictMono k hk.1 hk.2) hυ_pos
      linarith
    · rw [h1.2]
      exact div_pos (mul_pos (Real.sqrt_pos.mpr hq0) params.beta_one_pos) hυ_pos
  refine ⟨hη_pos.le, hr2_pos, hord, ?_⟩
  have h1 := hseq 1 le_rfl hN
  change seqA N q r 1 + η * (WeightVector.wf.x + WeightVector.wf.f) +
    Real.sqrt (η / (1 - q)) * seqB N q r 1 = 1
  rw [h1.1, h1.2, params.boundary_beta]
  simp only [WeightVector.wf, zero_add, mul_one]
  have hsqrt_η : Real.sqrt (η / (1 - q)) = 1 / (υ * Real.sqrt (1 - q)) := by
    dsimp only [η]
    rw [div_div, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (sq_nonneg υ),
      Real.sqrt_sq hυ_pos.le]
  rw [hsqrt_η, Real.sqrt_div hqBar.le]
  have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  have hsqBar_ne : Real.sqrt (1 - q) ≠ 0 := (Real.sqrt_pos.mpr hqBar).ne'
  dsimp only [η]
  field_simp
  ring

end WeightedOracleComplexity.Proofs.ExplicitCoefficients
