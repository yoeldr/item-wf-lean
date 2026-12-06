module

public import WeightedOracleComplexity.Proofs.CandidateChain
public import WeightedOracleComplexity.Proofs.ZeroChain

/-!
# Proof of Theorem 5.4 (`T:mixed-realization`): Candidate-Chain Lower Bound

This module combines the zero-chain hard-function framework (`Proofs/ZeroChain.lean`, Section 3)
with the scalar certificate decomposition and candidate chain (`Proofs/CandidateChain.lean`,
Section 5) to prove Theorem 5.4 (`lower_bound_of_nonneg_residual`) of
[arXiv:2609.33360](https://arxiv.org/abs/2609.33360).
-/

@[expose] public section

namespace WeightedOracleComplexity.Proofs

/-- Package the scalar candidate chain `(candD, candGamma, candDelta)` of Section 5.2
as a `ChainTuple N`. -/
noncomputable def candidateChainTuple (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ) :
    ChainTuple N where
  D k := CandidateChain.candD N q w η D₀ k.val
  γ k := CandidateChain.candGamma N q w η D₀ k.val
  δ k := CandidateChain.candDelta N q w η D₀ k.val

/-- Agreement between `chainPi` on `candidateChainTuple` and `CandidateChain.piSeq`
for `k ≤ N`. -/
lemma chainPi_candidateChainTuple (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ) :
    ∀ k : ℕ, k ≤ N →
      chainPi q (candidateChainTuple N q w η D₀) k =
        CandidateChain.piSeq q
          (CandidateChain.candD N q w η D₀)
          (CandidateChain.candGamma N q w η D₀)
          (CandidateChain.candDelta N q w η D₀) k := by
  intro k hkN
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm : m < N := by omega
    simp only [chainPi, hm, ↓reduceDIte, CandidateChain.piSeq_succ]
    rw [ih hm.le]
    rfl

/-- Agreement between `chainPhi` on `candidateChainTuple` and `CandidateChain.Phi`. -/
lemma chainPhi_candidateChainTuple (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ) :
    chainPhi q (candidateChainTuple N q w η D₀) =
      CandidateChain.Phi N q
        (CandidateChain.candD N q w η D₀)
        (CandidateChain.candGamma N q w η D₀)
        (CandidateChain.candDelta N q w η D₀) := by
  unfold chainPhi CandidateChain.Phi
  simp only [candidateChainTuple, Fin.val_last, Fin.val_castSucc]
  rw [Fin.sum_univ_eq_sum_range (fun l ↦
    (CandidateChain.candD N q w η D₀ l - CandidateChain.candDelta N q w η D₀ l) ^ 2)]

/-- Agreement between `chainBx` on `candidateChainTuple` and `CandidateChain.Bx`. -/
lemma chainBx_candidateChainTuple (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ) :
    chainBx (candidateChainTuple N q w η D₀) =
      CandidateChain.Bx N (CandidateChain.candD N q w η D₀) := by
  unfold chainBx CandidateChain.Bx
  simp only [candidateChainTuple]
  exact Fin.sum_univ_eq_sum_range (fun l ↦ CandidateChain.candD N q w η D₀ l ^ 2) (N + 1)

/-- Agreement between `chainBf` on `candidateChainTuple` and `CandidateChain.Bf`. -/
lemma chainBf_candidateChainTuple (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ) :
    chainBf q (candidateChainTuple N q w η D₀) =
      CandidateChain.Bf N q
        (CandidateChain.candD N q w η D₀)
        (CandidateChain.candGamma N q w η D₀) := by
  unfold chainBf CandidateChain.Bf
  simp only [candidateChainTuple, Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ CandidateChain.candD N q w η D₀ (l + 1) ^ 2)]
  have hsum :
      ∑ k ∈ Finset.range N, CandidateChain.candD N q w η D₀ (k + 1) ^ 2 =
        ∑ l ∈ Finset.Ico 1 (N + 1), CandidateChain.candD N q w η D₀ l ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub : N + 1 - 1 = N := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm]
  rw [hsum]

/-- Agreement between `chainBg` on `candidateChainTuple` and `CandidateChain.Bg`. -/
lemma chainBg_candidateChainTuple (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ) :
    chainBg (candidateChainTuple N q w η D₀) =
      CandidateChain.Bg (CandidateChain.candGamma N q w η D₀) := rfl

/-- **Lemma 5.3 (`L:candidate-admissible`)**: For every `D₀ > 0`, the candidate chain tuple
`candidateChainTuple N q w η D₀` is admissible in the sense of Definition 3.6. -/
lemma candidateChainTuple_admissible
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} (hw : w.IsSimplex) {η D₀ : ℝ} (hη : 0 < η) (hD0 : 0 < D₀)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (hH : 0 ≤ matchingResidual N q w η) :
    IsAdmissibleChain hN q (candidateChainTuple N q w η D₀) := by
  have hsigns := CandidateChain.cand_signs hN hq0 hq1 hw hη hD0 hord hH
  have hpi_anti :=
    (CandidateChain.cand_piSeq_le_one_and_antitone hN hq0 hq1 hw hη hD0 hord hH).2
  have hpi_pos := CandidateChain.cand_piSeq_pos hN hq0 hq1 hw hη hD0 hord hH
  have hterm := CandidateChain.cand_terminal_admissible hN hq0 hq1 hw hη hD0 hord hH
  refine
    { D_pos := fun k ↦ hsigns.1 k.val (Nat.lt_succ_iff.mp k.isLt)
      γ_gt_qδ := fun k ↦ sub_pos.mp (hsigns.2.1 k.val k.isLt).2.2.2
      δ_nonneg := fun k ↦ ((hsigns.2.1 k.val k.isLt).1.trans (hsigns.2.1 k.val k.isLt).2.1).le
      γ_last_pos := hsigns.2.2.1
      γ_last_lt_D := hsigns.2.2.2
      balance := fun k ↦ ?_
      pi_antitone := fun k hk ↦ ?_
      pi_last_pos := ?_
      terminal := ?_ }
  · dsimp only [candidateChainTuple, Fin.val_succ, Fin.val_castSucc]
    rw [mul_comm]
    exact (CandidateChain.cand_chain_eq hN k.isLt hq0 hq1 hw hη hD0 hord hH).le
  · rw [chainPi_candidateChainTuple N q w η D₀ (k + 1) hk.le,
      chainPi_candidateChainTuple N q w η D₀ k (by omega)]
    exact hpi_anti k hk
  · rw [chainPi_candidateChainTuple N q w η D₀ (N - 1) (by omega)]
    exact hpi_pos (N - 1) (by omega)
  · rw [chainPi_candidateChainTuple N q w η D₀ (N - 1) (by omega)]
    simpa only [candidateChainTuple, Fin.val_last] using hterm

/-- Proof of Theorem 5.4 (`T:mixed-realization`). -/
theorem lower_bound_of_nonneg_residual
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex)
    {η : ℝ} (hη : 0 < η)
    (hord : IsOrderedRadius N (μ / L) (inducedRadius (μ / L) w η))
    (hH : 0 ≤ matchingResidual N (μ / L) w η)
    {R : ℝ} (hR : 0 < R)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    ((L / 2 * η * R ^ 2 : ℝ) : EReal) ≤ minimaxRisk N (weightedClass μ L w R d) := by
  set q := μ / L
  have hq0 : 0 ≤ q := div_nonneg hμ0 hL.le
  have hq1 : q < 1 := (div_lt_one hL).mpr hμL
  -- Step 1: evaluate the positive weighted budget at unit initial scale `D₀ = 1`.
  set C₁ := candidateChainTuple N q w η 1
  have hadm₁ : IsAdmissibleChain hN q C₁ :=
    candidateChainTuple_admissible hN hq0 hq1 hw hη one_pos hord hH
  have hBx₁_pos : 0 < chainBx C₁ := chainBx_pos hadm₁
  have hBf₁_pos : 0 < chainBf q C₁ := chainBf_pos hadm₁ hq0 hq1
  have hBg₁_pos : 0 < chainBg C₁ := chainBg_pos hadm₁ hq0
  set B₁ := w.x * chainBx C₁ + w.f * chainBf q C₁ + w.g * chainBg C₁
  have hB₁_pos : 0 < B₁ := by
    set m := min (chainBx C₁) (min (chainBf q C₁) (chainBg C₁))
    have hm_pos : 0 < m := lt_min hBx₁_pos (lt_min hBf₁_pos hBg₁_pos)
    have hmx : m ≤ chainBx C₁ := min_le_left _ _
    have hmf : m ≤ chainBf q C₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hmg : m ≤ chainBg C₁ := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : w.x * m ≤ w.x * chainBx C₁ := mul_le_mul_of_nonneg_left hmx hw.1
    have h2 : w.f * m ≤ w.f * chainBf q C₁ := mul_le_mul_of_nonneg_left hmf hw.2.1
    have h3 : w.g * m ≤ w.g * chainBg C₁ := mul_le_mul_of_nonneg_left hmg hw.2.2.1
    have hsum : w.x * m + w.f * m + w.g * m = m := by
      have hw1 : w.x + w.f + w.g = 1 := hw.2.2.2
      linear_combination m * hw1
    linarith
  -- Step 2: rescale `D₀` by `t = R / √B₁` so the weighted initial budget equals `R^2`.
  set t := R / Real.sqrt B₁
  have ht_pos : 0 < t := div_pos hR (Real.sqrt_pos.mpr hB₁_pos)
  have ht_sq : t ^ 2 * B₁ = R ^ 2 := by
    dsimp only [t]
    rw [div_pow, Real.sq_sqrt hB₁_pos.le]
    field_simp [hB₁_pos.ne']
  set C := candidateChainTuple N q w η t
  have hadm : IsAdmissibleChain hN q C :=
    candidateChainTuple_admissible hN hq0 hq1 hw hη ht_pos hord hH
  have hBx_scale : chainBx C = t ^ 2 * chainBx C₁ := by
    rw [chainBx_candidateChainTuple, chainBx_candidateChainTuple]
    simpa only [mul_one] using CandidateChain.cand_Bx_scale N q w η 1 ht_pos.le
  have hBf_scale : chainBf q C = t ^ 2 * chainBf q C₁ := by
    rw [chainBf_candidateChainTuple, chainBf_candidateChainTuple]
    simpa only [mul_one] using CandidateChain.cand_Bf_scale N q w η 1 ht_pos.le
  have hBg_scale : chainBg C = t ^ 2 * chainBg C₁ := by
    rw [chainBg_candidateChainTuple, chainBg_candidateChainTuple]
    simpa only [mul_one] using CandidateChain.cand_Bg_scale N q w η 1 ht_pos.le
  have hbudget : w.x * chainBx C + w.f * chainBf q C + w.g * chainBg C = R ^ 2 := by
    rw [hBx_scale, hBf_scale, hBg_scale]
    calc
      w.x * (t ^ 2 * chainBx C₁) + w.f * (t ^ 2 * chainBf q C₁) + w.g * (t ^ 2 * chainBg C₁)
          = t ^ 2 * B₁ := by dsimp only [B₁]; ring
      _ = R ^ 2 := ht_sq
  -- Step 3: evaluate `Φ` via Eq. (5.6) and apply Proposition 3.10.
  have hPhi_eq :
      chainPhi q C =
        η * (w.x * chainBx C + w.f * chainBf q C + w.g * chainBg C) +
          2 * matchingResidual N q w η * CandidateChain.candGamma N q w η t 0 *
            (CandidateChain.candD N q w η t 0 - CandidateChain.candGamma N q w η t 0) := by
    rw [chainPhi_candidateChainTuple, chainBx_candidateChainTuple,
      chainBf_candidateChainTuple, chainBg_candidateChainTuple]
    exact CandidateChain.cand_certificate_identity hN hq0 hq1 hw hη ht_pos hord hH
  have hsigns := CandidateChain.cand_signs hN hq0 hq1 hw hη ht_pos hord hH
  have h0_signs := hsigns.2.1 0 hN
  have hγ0_pos : 0 < CandidateChain.candGamma N q w η t 0 := h0_signs.1
  have hD0_gt_γ0 : CandidateChain.candGamma N q w η t 0 < CandidateChain.candD N q w η t 0 :=
    h0_signs.2.1.trans h0_signs.2.2.1
  have hres_nn :
      0 ≤ 2 * matchingResidual N q w η * CandidateChain.candGamma N q w η t 0 *
        (CandidateChain.candD N q w η t 0 - CandidateChain.candGamma N q w η t 0) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hH) hγ0_pos.le) (sub_nonneg.mpr hD0_gt_γ0.le)
  have hPhi_ge : η * R ^ 2 ≤ chainPhi q C := by
    rw [hPhi_eq, hbudget]
    linarith
  have hlower := generic_hard_function_lower_bound hL hμ0 hμL hN hadm hbudget.le hd
  have hL2 : L / 2 * η * R ^ 2 ≤ L / 2 * chainPhi q C := by
    have hmul := mul_le_mul_of_nonneg_left hPhi_ge (show (0 : ℝ) ≤ L / 2 by positivity)
    linarith
  exact (EReal.coe_le_coe_iff.mpr hL2).trans hlower

end WeightedOracleComplexity.Proofs
