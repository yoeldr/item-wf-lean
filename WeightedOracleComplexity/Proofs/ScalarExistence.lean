module

public import WeightedOracleComplexity.Proofs.ExplicitCoefficients

/-!
# Proof of Proposition 4.7 (`P:mixed-existence`): Existence of a Risk Coefficient

This module proves Proposition 4.7 of [arXiv:2609.33360](https://arxiv.org/abs/2609.33360) using
`Proofs/RecurrenceProps.lean` and `Proofs/ExplicitCoefficients.lean`:

* For `q = 0` (where `w_x > 0` by nondegeneracy), Proposition B.1
  (`ExplicitCoefficients.convex_weighted_riskCoefficient`) gives an explicit risk coefficient.
* For `0 < q < 1`, starting from `r_{0,w} = √q ∈ 𝒪_N(q)` (Lemma 4.4) where `H_w(0) > 0`, a
  supremum continuation argument on `J = { η ≥ 0 | [0, η] ⊆ { t | r_{t,w} ∈ 𝒪_N(q) } }`
  using openness of `𝒪_N(q)` (Lemma 4.3(i)), the uniform margin under `H_w ≥ 0` (Lemma 4.6),
  and limit stability (Lemma 4.3(ii)) produces `η_+ ∈ J` with `H_w(η_+) < 0`, after which
  `intermediate_value_Icc'` yields a root `η ∈ [0, η_+]` of `H_w`.
-/

@[expose] public section

namespace WeightedOracleComplexity.Proofs

/-- Proof of Proposition 4.7 (`P:mixed-existence`). -/
theorem exists_riskCoefficient
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex)
    (hnondeg : 0 < q ∨ 0 < w.x) :
    ∃ η : ℝ, IsRiskCoefficient N q w η := by
  rcases hq0.eq_or_lt with rfl | hq_pos
  · have hwx : 0 < w.x := by
      rcases hnondeg with h | h
      · exact absurd h (lt_irrefl 0)
      · exact h
    exact ⟨convexRiskCoeff N w,
      ExplicitCoefficients.convex_weighted_riskCoefficient hN hw hwx⟩
  · set U : Set ℝ := { η | IsOrderedRadius N q (inducedRadius q w η) }
    set J : Set ℝ := { η | 0 ≤ η ∧ Set.Icc 0 η ⊆ U }
    have hU_open : IsOpen U :=
      (isOpen_orderedRadii hq0 hq1).preimage (continuous_inducedRadius q w)
    have hr0 : inducedRadius q w 0 = Real.sqrt q := by
      simp [inducedRadius, inducedRadiusSq]
    have h0U : (0 : ℝ) ∈ U := by
      change IsOrderedRadius N q (inducedRadius q w 0)
      rw [hr0]
      exact ExplicitCoefficients.sqrtq_mem_orderedRadii hN hq_pos hq1
    have h0J : (0 : ℝ) ∈ J := by
      refine ⟨le_rfl, fun x hx ↦ ?_⟩
      have hx0 : x = 0 := le_antisymm hx.2 hx.1
      rw [hx0]
      exact h0U
    have hH0_pos : 0 < matchingResidual N q w 0 := by
      have ha1_lt : seqA N q (inducedRadius q w 0) 1 < 1 := h0U.seqA_one_lt_one
      unfold matchingResidual
      simp only [zero_mul, zero_div, Real.sqrt_zero, sub_zero]
      linarith
    have h_exists_neg : ∃ ηPlus ∈ J, matchingResidual N q w ηPlus < 0 := by
      by_contra hno
      push Not at hno
      set M := w.x + q ^ 2 / (1 - q)
      have hqBar : 0 < 1 - q := sub_pos.mpr hq1
      have hM_pos : 0 < M := by
        have hq2 : 0 < q ^ 2 / (1 - q) := div_pos (sq_pos_of_pos hq_pos) hqBar
        linarith [hw.1]
      have hJ_bdd : BddAbove J := by
        refine ⟨M⁻¹, fun η hηJ ↦ ?_⟩
        rcases hηJ.1.eq_or_lt with rfl | hη_pos
        · exact (inv_pos.mpr hM_pos).le
        · have hηU : IsOrderedRadius N q (inducedRadius q w η) :=
            hηJ.2 ⟨hηJ.1, le_rfl⟩
          have hmargin := (existence_margin hN hq0 hq1 hw hη_pos hηU (hno η hηJ)).1
          have ha1_pos : 0 < seqA N q (inducedRadius q w η) 1 := hηU.seqA_pos le_rfl hN
          have hlt : η * M < 1 := by linarith
          have hle : η * M ≤ 1 := hlt.le
          rw [← one_div]
          exact (le_div_iff₀ hM_pos).mpr hle
      set ηStar := sSup J
      have hJ_ne : J.Nonempty := ⟨0, h0J⟩
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
      have hδ2_mem : δ / 2 ∈ J := by
        refine ⟨by linarith, fun x hx ↦ hδ_ball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
        linarith [hx.2]
      have hηStar_pos : 0 < ηStar :=
        lt_of_lt_of_le (by linarith) (le_csSup hJ_bdd hδ2_mem)
      have hIco_sub_J : Set.Ico 0 ηStar ⊆ J := by
        intro x hx
        obtain ⟨y, hyJ, hxy⟩ := exists_lt_of_lt_csSup hJ_ne hx.2
        exact ⟨hx.1, (Set.Icc_subset_Icc_right hxy.le).trans hyJ.2⟩
      set ηSeq : ℕ → ℝ := fun j ↦ ηStar * (1 - 1 / ((j : ℝ) + 2))
      have hηSeq_mem : ∀ j : ℕ, ηSeq j ∈ Set.Ico 0 ηStar := fun j ↦ by
        have hden : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
        have hinv_pos : 0 < 1 / ((j : ℝ) + 2) := by positivity
        have hinv_le : 1 / ((j : ℝ) + 2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        dsimp only [ηSeq]
        exact ⟨by nlinarith, by nlinarith⟩
      have hηSeq_ge : ∀ j : ℕ, ηStar / 2 ≤ ηSeq j := fun j ↦ by
        have hden : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
        have hinv_le : 1 / ((j : ℝ) + 2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        dsimp only [ηSeq]
        nlinarith
      have hηSeq_tendsto : Filter.Tendsto ηSeq Filter.atTop (nhds ηStar) := by
        have h1 : Filter.Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 2))
            Filter.atTop (nhds 0) := by
          have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (Filter.tendsto_add_atTop_nat 1)
          refine h.congr fun j ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        have h2 : Filter.Tendsto (fun j : ℕ ↦ ηStar * (1 - (1 : ℝ) / ((j : ℝ) + 2)))
            Filter.atTop (nhds (ηStar * (1 - 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
        simpa only [sub_zero, mul_one] using h2
      have hr_tendsto :
          Filter.Tendsto (fun j ↦ inducedRadius q w (ηSeq j)) Filter.atTop
            (nhds (inducedRadius q w ηStar)) :=
        ((continuous_inducedRadius q w).tendsto ηStar).comp hηSeq_tendsto
      set ε := ηStar / 2 * M
      have hε_pos : 0 < ε := by positivity
      have hord_seq : ∀ j, IsOrderedRadius N q (inducedRadius q w (ηSeq j)) := fun j ↦
        (hIco_sub_J (hηSeq_mem j)).2 ⟨(hηSeq_mem j).1, le_rfl⟩
      have hmargin_seq : ∀ j,
          ε ≤ 1 - seqA N q (inducedRadius q w (ηSeq j)) 1 ∧
          ε ≤ seqB N q (inducedRadius q w (ηSeq j)) 1 ^ 2 := fun j ↦ by
        have hηj_pos : 0 < ηSeq j := lt_of_lt_of_le (by linarith) (hηSeq_ge j)
        have hm := existence_margin hN hq0 hq1 hw hηj_pos (hord_seq j)
          (hno (ηSeq j) (hIco_sub_J (hηSeq_mem j)))
        have hle : ε ≤ ηSeq j * M := by
          dsimp only [ε]
          exact mul_le_mul_of_nonneg_right (hηSeq_ge j) hM_pos.le
        exact ⟨hle.trans hm.1, hle.trans hm.2.1⟩
      have hηStar_U : ηStar ∈ U :=
        isOrderedRadius_of_tendsto hN hq0 hq1 hord_seq hr_tendsto hε_pos
          (fun j ↦ (hmargin_seq j).1) (fun j ↦ (hmargin_seq j).2)
      obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.isOpen_iff.mp hU_open ηStar hηStar_U
      have hη'_mem : ηStar + ρ / 2 ∈ J := by
        refine ⟨by linarith, fun x hx ↦ ?_⟩
        by_cases hlt : x < ηStar
        · exact (hIco_sub_J ⟨hx.1, hlt⟩).2 ⟨hx.1, le_rfl⟩
        · have hge : ηStar ≤ x := not_lt.mp hlt
          refine hρ_ball ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
          linarith [hx.2]
      have hle : ηStar + ρ / 2 ≤ ηStar := le_csSup hJ_bdd hη'_mem
      linarith
    obtain ⟨ηPlus, hηPlus_J, hHPlus_neg⟩ := h_exists_neg
    have hcont : ContinuousOn (matchingResidual N q w) (Set.Icc 0 ηPlus) :=
      (continuous_matchingResidual N q w).continuousOn
    have h0_mem :
        (0 : ℝ) ∈ Set.Icc (matchingResidual N q w ηPlus) (matchingResidual N q w 0) :=
      ⟨hHPlus_neg.le, hH0_pos.le⟩
    obtain ⟨η, hη_Icc, hη_zero⟩ := intermediate_value_Icc' hηPlus_J.1 hcont h0_mem
    have hη_ord : IsOrderedRadius N q (inducedRadius q w η) := hηPlus_J.2 hη_Icc
    refine ⟨η, hη_Icc.1, inducedRadiusSq_pos_of_isOrderedRadius hη_ord, hη_ord, ?_⟩
    unfold matchingResidual at hη_zero
    linarith

end WeightedOracleComplexity.Proofs
