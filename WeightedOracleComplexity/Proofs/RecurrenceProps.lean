module

public import WeightedOracleComplexity.Proofs.Basic

/-!
# Properties of the Paired Backward Sequence (Section 4)

This file establishes the algebraic, positivity, continuity, stability, and boundary-coupling
properties of the paired backward sequence from Section 4 of
[arXiv:2609.33360](https://arxiv.org/abs/2609.33360):

* **Section 4.1**:
  - Step equations (`seqA_step`, `seqB_step`) and radicand positivity.
  - **Lemma 4.1 (`L:recurrence-interface`)**: one-step isometry (`seqD_sq_add_mul_seqC_sq`),
    quadratic invariant (`quadratic_invariant`), and inverse recurrence step
    (`seqA_succ_of_step`, `seqB_succ_of_step`).
  - **Corollary 4.2 (`C:recurrence-positive`)**: positivity of `a_k`, `c_k`, `b_k` and
    `b_k < c_k` for ordered radii.
  - **Lemma 4.3 (`L:backward-stability`)**: global continuity of `seqA`, `seqB`, `inducedRadius`,
    and `matchingResidual`; openness `isOpen_orderedRadii`; and limit stability
    `isOrderedRadius_of_tendsto`.
* **Section 4.2**:
  - **Lemma 4.6 (`L:existence-margin`)**: uniform lower bound `η * (w.x + q^2 / (1 - q))` on
    `1 - a_1` and `b_1^2` under a nonnegative matching residual (`existence_margin`).
* **Section 4.3**:
  - Boundary continuation `boundaryA` (`a_0`), `boundaryB` (`b_0`), and extended sequences
    `extSeqA`, `extSeqB` (Eq. (4.7)).
  - **Lemma 4.8 (`L:recurrence-interface-matched`)**: weighted initial identities (Eqs. (4.8a–c))
    and positivity `boundaryB_pos`.
  - **Lemma 4.9 (`L:recurrence-boundary-identities`)**: boundary continuation identities
    `extSeq_cross_identity` (Eq. (4.9)) and `extSeq_product_identity` (Eq. (4.10)).
-/

@[expose] public section

namespace WeightedOracleComplexity

/-! ### Step equations and radicand helpers -/

/-- First-coordinate backward step for `2 ≤ k ≤ N`:
`a_{k-1} = d_k a_k + c_k b_k` (Eq. (2.6)). -/
lemma seqA_pred {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) (q r : ℝ) :
    seqA N q r (k - 1) =
      seqD N q r k * seqA N q r k + seqC N q r k * seqB N q r k := by
  have h := congrArg Prod.fst (backwardPair_pred hk2 hkN q r)
  simpa [seqA, seqB, seqC, seqD, backwardStep] using h

/-- Second-coordinate backward step for `2 ≤ k ≤ N`:
`b_{k-1} = -q c_k a_k + d_k b_k` (Eq. (2.6)). -/
lemma seqB_pred {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) (q r : ℝ) :
    seqB N q r (k - 1) =
      -q * seqC N q r k * seqA N q r k + seqD N q r k * seqB N q r k := by
  have h := congrArg Prod.snd (backwardPair_pred hk2 hkN q r)
  simpa [seqA, seqB, seqC, seqD, backwardStep] using h

/-- First-coordinate backward step indexed by `1 ≤ k < N`:
`a_k = d_{k+1} a_{k+1} + c_{k+1} b_{k+1}`. -/
lemma seqA_step {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) (q r : ℝ) :
    seqA N q r k =
      seqD N q r (k + 1) * seqA N q r (k + 1) +
        seqC N q r (k + 1) * seqB N q r (k + 1) := by
  simpa using seqA_pred (N := N) (k := k + 1) (by omega) hkN q r

/-- Second-coordinate backward step indexed by `1 ≤ k < N`:
`b_k = -q c_{k+1} a_{k+1} + d_{k+1} b_{k+1}`. -/
lemma seqB_step {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) (q r : ℝ) :
    seqB N q r k =
      -q * seqC N q r (k + 1) * seqA N q r (k + 1) +
        seqD N q r (k + 1) * seqB N q r (k + 1) := by
  simpa using seqB_pred (N := N) (k := k + 1) (by omega) hkN q r

/-- Whenever the radicand at index `k` is nonnegative, `c_k^2 = (1 - a_k)(1 + q̄ + q a_k)`. -/
lemma seqC_sq {N k : ℕ} {q r : ℝ}
    (hrad : 0 ≤ (1 - seqA N q r k) * (1 + (1 - q) + q * seqA N q r k)) :
    seqC N q r k ^ 2 = (1 - seqA N q r k) * (1 + (1 - q) + q * seqA N q r k) :=
  Real.sq_sqrt hrad

/-- Equivalent form `c_k^2 = (1 - a_k)(1 + d_k)` when the radicand is nonnegative. -/
lemma seqC_sq_eq_mul_one_add_seqD {N k : ℕ} {q r : ℝ}
    (hrad : 0 ≤ (1 - seqA N q r k) * (1 + (1 - q) + q * seqA N q r k)) :
    seqC N q r k ^ 2 = (1 - seqA N q r k) * (1 + seqD N q r k) := by
  rw [seqC_sq hrad, seqD]
  ring

/-- When `0 ≤ q < 1` and `0 < a < 1`, the recurrence radicand `(1 - a)(1 + q̄ + q a)` is
strictly positive. -/
lemma radicand_pos_of_mem_Ioo {q a : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) :
    0 < (1 - a) * (1 + (1 - q) + q * a) := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha1
  have h2 : 0 < 1 + (1 - q) + q * a := by nlinarith
  exact mul_pos h1 h2

/-! ### Lemma 4.1 (`L:recurrence-interface`): Quadratic invariant and inverse step -/

/-- **Lemma 4.1, Eq. (4.1)**: One-step isometry `d_k^2 + q c_k^2 = 1` whenever the radicand
at index `k` is nonnegative. -/
lemma seqD_sq_add_mul_seqC_sq {N k : ℕ} {q r : ℝ}
    (hrad : 0 ≤ (1 - seqA N q r k) * (1 + (1 - q) + q * seqA N q r k)) :
    seqD N q r k ^ 2 + q * seqC N q r k ^ 2 = 1 := by
  rw [seqC_sq hrad, seqD]
  ring

/-- One-step preservation of the quadratic form `q a_k^2 + b_k^2`. -/
lemma quadratic_form_step {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) {q r : ℝ}
    (hrad : 0 ≤ (1 - seqA N q r (k + 1)) * (1 + (1 - q) + q * seqA N q r (k + 1))) :
    q * seqA N q r k ^ 2 + seqB N q r k ^ 2 =
      q * seqA N q r (k + 1) ^ 2 + seqB N q r (k + 1) ^ 2 := by
  have hiso := seqD_sq_add_mul_seqC_sq hrad
  rw [seqA_step hk1 hkN, seqB_step hk1 hkN]
  linear_combination (q * seqA N q r (k + 1) ^ 2 + seqB N q r (k + 1) ^ 2) * hiso

/-- **Lemma 4.1, Eq. (4.2)**: Quadratic invariant `q a_j^2 + b_j^2 = r^2` along any well-defined
suffix of the backward sequence. -/
lemma quadratic_invariant {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) {q r : ℝ} (hq1 : q ≤ 1)
    (hrads : ∀ m, j + 1 ≤ m → m ≤ N →
      0 ≤ (1 - seqA N q r m) * (1 + (1 - q) + q * seqA N q r m)) :
    q * seqA N q r j ^ 2 + seqB N q r j ^ 2 = r ^ 2 := by
  induction hd : N - j generalizing j with
  | zero =>
    have hEq : j = N := by omega
    subst hEq
    rw [seqA_terminal, seqB_terminal, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hq1)]
    ring
  | succ d ih =>
    have hjlt : j < N := by omega
    have hstep := quadratic_form_step hj1 hjlt (hrads (j + 1) le_rfl (by omega))
    rw [hstep]
    exact ih (by omega) (by omega) (fun m hm1 hmN ↦ hrads m (by omega) hmN) (by omega)

/-- **Lemma 4.1, Eq. (4.3), first row**: Inverse recurrence step
`a_{j+1} = d_{j+1} a_j - c_{j+1} b_j`. -/
lemma seqA_succ_of_step {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) {q r : ℝ}
    (hrad : 0 ≤ (1 - seqA N q r (j + 1)) * (1 + (1 - q) + q * seqA N q r (j + 1))) :
    seqA N q r (j + 1) =
      seqD N q r (j + 1) * seqA N q r j - seqC N q r (j + 1) * seqB N q r j := by
  have hiso := seqD_sq_add_mul_seqC_sq hrad
  rw [seqA_step hj1 hjN, seqB_step hj1 hjN]
  linear_combination -seqA N q r (j + 1) * hiso

/-- **Lemma 4.1, Eq. (4.3), second row**: Inverse recurrence step
`b_{j+1} = q c_{j+1} a_j + d_{j+1} b_j`. -/
lemma seqB_succ_of_step {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) {q r : ℝ}
    (hrad : 0 ≤ (1 - seqA N q r (j + 1)) * (1 + (1 - q) + q * seqA N q r (j + 1))) :
    seqB N q r (j + 1) =
      q * seqC N q r (j + 1) * seqA N q r j + seqD N q r (j + 1) * seqB N q r j := by
  have hiso := seqD_sq_add_mul_seqC_sq hrad
  rw [seqA_step hj1 hjN, seqB_step hj1 hjN]
  linear_combination -seqB N q r (j + 1) * hiso

/-! ### Ordering consequences and Corollary 4.2 (`C:recurrence-positive`) -/

namespace IsOrderedRadius

lemma r_pos {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r) : 0 < r :=
  hord.1

lemma r_lt_one {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r) : r < 1 :=
  hord.2.1

lemma radicand_nonneg {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    {k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    0 ≤ (1 - seqA N q r k) * (1 + (1 - q) + q * seqA N q r k) :=
  hord.2.2.1 k hk2 hkN

lemma seqA_one_lt_one {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r) :
    seqA N q r 1 < 1 :=
  hord.2.2.2.1

lemma seqA_strictAnti_step {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    seqA N q r (k + 1) < seqA N q r k :=
  hord.2.2.2.2.1 k hk1 hkN

lemma seqA_terminal_pos {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r) :
    0 < seqA N q r N :=
  hord.2.2.2.2.2.1

lemma seqB_one_pos {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r) :
    0 < seqB N q r 1 :=
  hord.2.2.2.2.2.2

/-- Strict monotonicity (decreasing) of `a_k` across indices `1 ≤ i < j ≤ N`. -/
lemma seqA_strictAnti {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjN : j ≤ N) :
    seqA N q r j < seqA N q r i := by
  induction hd : j - i generalizing j with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hlt
    · exact hord.seqA_strictAnti_step hi1 hjN
    · have h1 := hord.seqA_strictAnti_step (k := j - 1) (by omega) (by omega)
      have h2 := ih (j := j - 1) (by omega) (by omega) (by omega)
      rw [show j - 1 + 1 = j by omega] at h1
      exact h1.trans h2

/-- Weak monotonicity (nonincreasing) of `a_k` across indices `1 ≤ i ≤ j ≤ N`. -/
lemma seqA_antitone {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjN : j ≤ N) :
    seqA N q r j ≤ seqA N q r i := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (hord.seqA_strictAnti hi1 hlt hjN).le

/-- Every coordinate `a_k` (`1 ≤ k ≤ N`) of an ordered sequence is strictly positive. -/
lemma seqA_pos {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    0 < seqA N q r k :=
  hord.seqA_terminal_pos.trans_le (hord.seqA_antitone hk1 hkN le_rfl)

/-- Every coordinate `a_k` (`1 ≤ k ≤ N`) of an ordered sequence is strictly less than `1`. -/
lemma seqA_lt_one {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    seqA N q r k < 1 :=
  (hord.seqA_antitone le_rfl hk1 hkN).trans_lt hord.seqA_one_lt_one

/-- Every coefficient `d_k = (1 - q) + q a_k` (`1 ≤ k ≤ N`) is strictly positive. -/
lemma seqD_pos {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    (hq0 : 0 ≤ q) (hq1 : q < 1) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    0 < seqD N q r k := by
  have ha := hord.seqA_pos hk1 hkN
  unfold seqD
  nlinarith

/-- Every radicand `(1 - a_k)(1 + q̄ + q a_k)` (`1 ≤ k ≤ N`) is strictly positive. -/
lemma radicand_pos {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    (hq0 : 0 ≤ q) (hq1 : q < 1) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    0 < (1 - seqA N q r k) * (1 + (1 - q) + q * seqA N q r k) :=
  radicand_pos_of_mem_Ioo hq0 hq1 (hord.seqA_pos hk1 hkN) (hord.seqA_lt_one hk1 hkN)

/-- Every coefficient `c_k` (`1 ≤ k ≤ N`) is strictly positive. -/
lemma seqC_pos {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    (hq0 : 0 ≤ q) (hq1 : q < 1) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    0 < seqC N q r k :=
  Real.sqrt_pos.mpr (hord.radicand_pos hq0 hq1 hk1 hkN)

/-- One-step isometry `d_k^2 + q c_k^2 = 1` for an ordered radius (`2 ≤ k ≤ N`). -/
lemma seqD_sq_add_mul_seqC_sq {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    {k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    seqD N q r k ^ 2 + q * seqC N q r k ^ 2 = 1 :=
  WeightedOracleComplexity.seqD_sq_add_mul_seqC_sq (hord.radicand_nonneg hk2 hkN)

/-- Quadratic invariant `q a_j^2 + b_j^2 = r^2` for an ordered radius (`1 ≤ j ≤ N`). -/
lemma quadratic_invariant {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    (hq1 : q ≤ 1) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    q * seqA N q r j ^ 2 + seqB N q r j ^ 2 = r ^ 2 :=
  WeightedOracleComplexity.quadratic_invariant hj1 hjN hq1
    (fun m hm1 hmN ↦ hord.radicand_nonneg (by omega) hmN)

/-- Inverse step `a_{j+1} = d_{j+1} a_j - c_{j+1} b_j` for an ordered radius (`1 ≤ j < N`). -/
lemma seqA_succ {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) :
    seqA N q r (j + 1) =
      seqD N q r (j + 1) * seqA N q r j - seqC N q r (j + 1) * seqB N q r j :=
  seqA_succ_of_step hj1 hjN (hord.radicand_nonneg (by omega) hjN)

/-- Inverse step `b_{j+1} = q c_{j+1} a_j + d_{j+1} b_j` for an ordered radius (`1 ≤ j < N`). -/
lemma seqB_succ {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) :
    seqB N q r (j + 1) =
      q * seqC N q r (j + 1) * seqA N q r j + seqD N q r (j + 1) * seqB N q r j :=
  seqB_succ_of_step hj1 hjN (hord.radicand_nonneg (by omega) hjN)

/-- **Corollary 4.2 (`C:recurrence-positive`)**: Every ordered paired backward sequence satisfies
`b_k > 0` for all `1 ≤ k ≤ N`. -/
lemma seqB_pos {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    (hq0 : 0 ≤ q) (hq1 : q < 1) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    0 < seqB N q r k := by
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · exact hord.seqB_one_pos
  · have hpred := seqA_pred hk2 hkN q r
    have hdiff : 0 < seqA N q r (k - 1) - seqA N q r k := by
      have hst := hord.seqA_strictAnti_step (k := k - 1) (by omega) (by omega)
      rw [show k - 1 + 1 = k by omega] at hst
      linarith
    have ha0 := hord.seqA_pos hk1 hkN
    have ha1 := hord.seqA_lt_one hk1 hkN
    have hcb : seqC N q r k * seqB N q r k =
        (seqA N q r (k - 1) - seqA N q r k) + q * seqA N q r k * (1 - seqA N q r k) := by
      unfold seqD at hpred
      linarith
    have hq_term : 0 ≤ q * seqA N q r k * (1 - seqA N q r k) :=
      mul_nonneg (mul_nonneg hq0 ha0.le) (sub_nonneg.mpr ha1.le)
    have hcb_pos : 0 < seqC N q r k * seqB N q r k := by linarith
    have hc_pos := hord.seqC_pos hq0 hq1 hk1 hkN
    nlinarith

/-- For every interior index `2 ≤ k ≤ N` of an ordered sequence, `b_k < c_k`
(used in Lemma 5.3). -/
lemma seqB_lt_seqC {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    (hq0 : 0 ≤ q) (hq1 : q < 1) {k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    seqB N q r k < seqC N q r k := by
  have hpred := seqA_pred hk2 hkN q r
  have hcsq := seqC_sq (hord.radicand_nonneg hk2 hkN)
  have hdiff : seqC N q r k * (seqC N q r k - seqB N q r k) =
      (1 - seqA N q r (k - 1)) + (1 - q) * (1 - seqA N q r k) := by
    unfold seqD at hpred
    nlinarith
  have ha_prev := hord.seqA_lt_one (k := k - 1) (by omega) (by omega)
  have ha_k := hord.seqA_lt_one (by omega) hkN
  have hpos : 0 < seqC N q r k * (seqC N q r k - seqB N q r k) := by nlinarith
  have hc_pos := hord.seqC_pos hq0 hq1 (by omega) hkN
  nlinarith

/-- Ratio identity `c_k / (1 + d_k) = (1 - a_k) / c_k` for `2 ≤ k ≤ N` (used in Lemma 6.3). -/
lemma seqC_div_one_add_seqD {N : ℕ} {q r : ℝ} (hord : IsOrderedRadius N q r)
    (hq0 : 0 ≤ q) (hq1 : q < 1) {k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    seqC N q r k / (1 + seqD N q r k) = (1 - seqA N q r k) / seqC N q r k := by
  have hc_ne : seqC N q r k ≠ 0 := (hord.seqC_pos hq0 hq1 (by omega) hkN).ne'
  have hd_pos : 0 < 1 + seqD N q r k := by linarith [hord.seqD_pos hq0 hq1 (by omega) hkN]
  have hd_ne : 1 + seqD N q r k ≠ 0 := hd_pos.ne'
  have hcsq := seqC_sq_eq_mul_one_add_seqD (hord.radicand_nonneg hk2 hkN)
  rw [div_eq_div_iff hd_ne hc_ne]
  linarith [sq (seqC N q r k)]

end IsOrderedRadius

/-! ### Lemma 4.3 (`L:backward-stability`): Continuity, openness, and limit stability -/

lemma continuous_backwardStep (q : ℝ) : Continuous (backwardStep q) := by
  unfold backwardStep
  have hc : Continuous (fun p : ℝ × ℝ ↦
      Real.sqrt ((1 - p.1) * (1 + (1 - q) + q * p.1))) :=
    Real.continuous_sqrt.comp
      ((continuous_const.sub continuous_fst).mul
        (continuous_const.add (continuous_const.mul continuous_fst)))
  have hd : Continuous (fun p : ℝ × ℝ ↦ (1 - q) + q * p.1) :=
    continuous_const.add (continuous_const.mul continuous_fst)
  exact ((hd.mul continuous_fst).add (hc.mul continuous_snd)).prodMk
    (((continuous_const.mul hc).mul continuous_fst).add (hd.mul continuous_snd))

lemma continuous_backwardPair (N : ℕ) (q : ℝ) (k : ℕ) :
    Continuous (fun r ↦ backwardPair N q r k) := by
  unfold backwardPair
  exact ((continuous_backwardStep q).iterate (N - k)).comp
    (continuous_id.prodMk (continuous_const.mul continuous_id))

lemma continuous_seqA (N : ℕ) (q : ℝ) (k : ℕ) : Continuous (fun r ↦ seqA N q r k) :=
  continuous_fst.comp (continuous_backwardPair N q k)

lemma continuous_seqB (N : ℕ) (q : ℝ) (k : ℕ) : Continuous (fun r ↦ seqB N q r k) :=
  continuous_snd.comp (continuous_backwardPair N q k)

lemma continuous_seqC (N : ℕ) (q : ℝ) (k : ℕ) : Continuous (fun r ↦ seqC N q r k) :=
  Real.continuous_sqrt.comp
    ((continuous_const.sub (continuous_seqA N q k)).mul
      (continuous_const.add (continuous_const.mul (continuous_seqA N q k))))

lemma continuous_seqD (N : ℕ) (q : ℝ) (k : ℕ) : Continuous (fun r ↦ seqD N q r k) :=
  continuous_const.add (continuous_const.mul (continuous_seqA N q k))

lemma continuous_inducedRadiusSq (q : ℝ) (w : WeightVector) :
    Continuous (inducedRadiusSq q w) :=
  continuous_const.add (continuous_id.mul continuous_const)

lemma continuous_inducedRadius (q : ℝ) (w : WeightVector) :
    Continuous (inducedRadius q w) :=
  Real.continuous_sqrt.comp (continuous_inducedRadiusSq q w)

lemma continuous_matchingResidual (N : ℕ) (q : ℝ) (w : WeightVector) :
    Continuous (matchingResidual N q w) := by
  unfold matchingResidual
  have h1 : Continuous (fun η ↦ 1 - seqA N q (inducedRadius q w η) 1) :=
    continuous_const.sub ((continuous_seqA N q 1).comp (continuous_inducedRadius q w))
  have h2 : Continuous (fun η ↦ η * (w.x + w.f)) :=
    continuous_id.mul continuous_const
  have h3 : Continuous (fun η ↦ Real.sqrt (η / (1 - q)) * seqB N q (inducedRadius q w η) 1) :=
    (Real.continuous_sqrt.comp (continuous_id.div_const (1 - q))).mul
      ((continuous_seqB N q 1).comp (continuous_inducedRadius q w))
  exact (h1.sub h2).sub h3

/-- Characterization of `IsOrderedRadius` via strict inequalities alone when `0 ≤ q < 1`:
the strict ordering `0 < a_N < ... < a_1 < 1` automatically forces strict positivity of all
radicands. -/
lemma isOrderedRadius_iff_strict {N : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (r : ℝ) :
    IsOrderedRadius N q r ↔
      0 < r ∧ r < 1 ∧
      seqA N q r 1 < 1 ∧
      (∀ k ∈ Finset.Ico 1 N, seqA N q r (k + 1) < seqA N q r k) ∧
      0 < seqA N q r N ∧
      0 < seqB N q r 1 := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.2.1, fun k hk ↦ ?_, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
    rw [Finset.mem_Ico] at hk
    exact h.2.2.2.2.1 k hk.1 hk.2
  · rintro ⟨hr0, hr1, ha1, hstep, haN, hb1⟩
    have hstep' : ∀ k, 1 ≤ k → k < N → seqA N q r (k + 1) < seqA N q r k :=
      fun k hk1 hkN ↦ hstep k (Finset.mem_Ico.mpr ⟨hk1, hkN⟩)
    have hanti : ∀ i j, 1 ≤ i → i ≤ j → j ≤ N → seqA N q r j ≤ seqA N q r i := by
      intro i j hi1 hij hjN
      induction hd : j - i generalizing j with
      | zero =>
        have : j = i := by omega
        subst this
        exact le_rfl
      | succ d ih =>
        have h1 := hstep' (j - 1) (by omega) (by omega)
        have h2 := ih (j - 1) (by omega) (by omega) (by omega)
        rw [show j - 1 + 1 = j by omega] at h1
        exact h1.le.trans h2
    refine ⟨hr0, hr1, fun k hk2 hkN ↦ ?_, ha1, hstep', haN, hb1⟩
    have hak0 : 0 < seqA N q r k := haN.trans_le (hanti k N (by omega) hkN le_rfl)
    have hak1 : seqA N q r k < 1 := (hanti 1 k le_rfl (by omega) hkN).trans_lt ha1
    exact (radicand_pos_of_mem_Ioo hq0 hq1 hak0 hak1).le

/-- **Lemma 4.3(i) (`L:backward-stability`)**: The set `𝒪_N(q)` of ordered radii is open. -/
lemma isOpen_orderedRadii {N : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IsOpen (orderedRadii N q) := by
  have heq : orderedRadii N q =
      { r | 0 < r } ∩ { r | r < 1 } ∩ { r | seqA N q r 1 < 1 } ∩
      (⋂ k ∈ Finset.Ico 1 N, { r | seqA N q r (k + 1) < seqA N q r k }) ∩
      { r | 0 < seqA N q r N } ∩ { r | 0 < seqB N q r 1 } := by
    ext r
    simp only [orderedRadii, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      isOrderedRadius_iff_strict hq0 hq1]
    tauto
  rw [heq]
  refine (((((isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_id continuous_const)).inter
    (isOpen_lt (continuous_seqA N q 1) continuous_const)).inter ?_).inter
    (isOpen_lt continuous_const (continuous_seqA N q N))).inter
    (isOpen_lt continuous_const (continuous_seqB N q 1))
  exact isOpen_biInter_finset fun k _ ↦
    isOpen_lt (continuous_seqA N q (k + 1)) (continuous_seqA N q k)

/-- **Lemma 4.3(ii) (`L:backward-stability`)**: Limit stability of `𝒪_N(q)` under a uniform
positive margin on `1 - a_1(r_j)` and `b_1(r_j)^2`. -/
lemma isOrderedRadius_of_tendsto {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {r : ℕ → ℝ} {rStar : ℝ}
    (hord : ∀ j, IsOrderedRadius N q (r j))
    (htend : Filter.Tendsto r Filter.atTop (nhds rStar))
    {ε : ℝ} (hε : 0 < ε)
    (hboundA : ∀ j, ε ≤ 1 - seqA N q (r j) 1)
    (hboundB : ∀ j, ε ≤ seqB N q (r j) 1 ^ 2) :
    IsOrderedRadius N q rStar := by
  have hr_ge : ∀ j, Real.sqrt ε ≤ r j := fun j ↦ by
    have hinv := (hord j).quadratic_invariant hq1.le le_rfl hN
    have hr_sq : ε ≤ r j ^ 2 := by
      have h1 : 0 ≤ q * seqA N q (r j) 1 ^ 2 := mul_nonneg hq0 (sq_nonneg _)
      linarith [hboundB j]
    calc
      Real.sqrt ε ≤ Real.sqrt (r j ^ 2) := Real.sqrt_le_sqrt hr_sq
      _ = r j := Real.sqrt_sq (hord j).r_pos.le
  have ha_bounds : ∀ k, 1 ≤ k → k ≤ N →
      ∀ j, Real.sqrt ε ≤ seqA N q (r j) k ∧ seqA N q (r j) k ≤ 1 - ε := by
    intro k hk1 hkN j
    have h1 : r j ≤ seqA N q (r j) k := by
      simpa [seqA_terminal] using (hord j).seqA_antitone hk1 hkN le_rfl
    have h2 : seqA N q (r j) k ≤ seqA N q (r j) 1 := (hord j).seqA_antitone le_rfl hk1 hkN
    exact ⟨(hr_ge j).trans h1, h2.trans (by linarith [hboundA j])⟩
  have hb_lower : ∀ k, 1 ≤ k → k ≤ N → ∀ j, Real.sqrt ε ≤ seqB N q (r j) k := by
    intro k hk1 hkN j
    have hinv1 := (hord j).quadratic_invariant hq1.le le_rfl hN
    have hinvk := (hord j).quadratic_invariant hq1.le hk1 hkN
    have ha_le : seqA N q (r j) k ≤ seqA N q (r j) 1 := (hord j).seqA_antitone le_rfl hk1 hkN
    have ha_pos : 0 ≤ seqA N q (r j) k := ((hord j).seqA_pos hk1 hkN).le
    have hsq_le : seqA N q (r j) k ^ 2 ≤ seqA N q (r j) 1 ^ 2 :=
      pow_le_pow_left₀ ha_pos ha_le 2
    have hbk_sq : ε ≤ seqB N q (r j) k ^ 2 := by
      have hqmul : q * seqA N q (r j) k ^ 2 ≤ q * seqA N q (r j) 1 ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le hq0
      linarith [hboundB j]
    calc
      Real.sqrt ε ≤ Real.sqrt (seqB N q (r j) k ^ 2) := Real.sqrt_le_sqrt hbk_sq
      _ = seqB N q (r j) k := Real.sqrt_sq ((hord j).seqB_pos hq0 hq1 hk1 hkN).le
  have haStar_bounds : ∀ k, 1 ≤ k → k ≤ N →
      Real.sqrt ε ≤ seqA N q rStar k ∧ seqA N q rStar k ≤ 1 - ε := by
    intro k hk1 hkN
    have ht : Filter.Tendsto (fun j ↦ seqA N q (r j) k) Filter.atTop (nhds (seqA N q rStar k)) :=
      ((continuous_seqA N q k).tendsto rStar).comp htend
    exact ⟨ge_of_tendsto ht (Filter.Eventually.of_forall fun j ↦ (ha_bounds k hk1 hkN j).1),
      le_of_tendsto ht (Filter.Eventually.of_forall fun j ↦ (ha_bounds k hk1 hkN j).2)⟩
  have hbStar_lower : ∀ k, 1 ≤ k → k ≤ N → Real.sqrt ε ≤ seqB N q rStar k := by
    intro k hk1 hkN
    have ht : Filter.Tendsto (fun j ↦ seqB N q (r j) k) Filter.atTop (nhds (seqB N q rStar k)) :=
      ((continuous_seqB N q k).tendsto rStar).comp htend
    exact ge_of_tendsto ht (Filter.Eventually.of_forall fun j ↦ hb_lower k hk1 hkN j)
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hrStar_bounds : Real.sqrt ε ≤ rStar ∧ rStar ≤ 1 - ε := by
    simpa [seqA_terminal] using haStar_bounds N hN le_rfl
  have hrads : ∀ k, 1 ≤ k → k ≤ N →
      0 < (1 - seqA N q rStar k) * (1 + (1 - q) + q * seqA N q rStar k) := fun k hk1 hkN ↦ by
    obtain ⟨hlo, hhi⟩ := haStar_bounds k hk1 hkN
    exact radicand_pos_of_mem_Ioo hq0 hq1 (hsqrt_pos.trans_le hlo) (by linarith)
  refine ⟨hsqrt_pos.trans_le hrStar_bounds.1, by linarith,
    fun k hk2 hkN ↦ (hrads k (by omega) hkN).le,
    by linarith [(haStar_bounds 1 le_rfl hN).2],
    fun k hk1 hkN ↦ ?_,
    hsqrt_pos.trans_le (haStar_bounds N hN le_rfl).1,
    hsqrt_pos.trans_le (hbStar_lower 1 le_rfl hN)⟩
  have hinv := seqA_succ_of_step hk1 hkN (hrads (k + 1) (by omega) hkN).le
  have hdiff : seqA N q rStar k - seqA N q rStar (k + 1) =
      q * (1 - seqA N q rStar (k + 1)) * seqA N q rStar k +
        seqC N q rStar (k + 1) * seqB N q rStar k := by
    unfold seqD at hinv
    linarith
  have ha_k_pos : 0 < seqA N q rStar k :=
    hsqrt_pos.trans_le (haStar_bounds k hk1 (by omega)).1
  have ha_succ_lt : seqA N q rStar (k + 1) < 1 := by
    linarith [(haStar_bounds (k + 1) (by omega) hkN).2]
  have hc_pos : 0 < seqC N q rStar (k + 1) :=
    Real.sqrt_pos.mpr (hrads (k + 1) (by omega) hkN)
  have hb_pos : 0 < seqB N q rStar k :=
    hsqrt_pos.trans_le (hbStar_lower k hk1 (by omega))
  have hterm1 : 0 ≤ q * (1 - seqA N q rStar (k + 1)) * seqA N q rStar k := by
    have : 0 < 1 - seqA N q rStar (k + 1) := sub_pos.mpr ha_succ_lt
    positivity
  have hterm2 : 0 < seqC N q rStar (k + 1) * seqB N q rStar k := mul_pos hc_pos hb_pos
  linarith

/-! ### Lemma 4.6 (`L:existence-margin`): Margin under a nonnegative residual -/

/-- Auxiliary square-root scaling identity `(1 - q) * √(η / (1 - q)) = √((1 - q) * η)`. -/
lemma mul_sqrt_div_eq_sqrt_mul {q η : ℝ} (hq1 : q < 1) (hη : 0 ≤ η) :
    (1 - q) * Real.sqrt (η / (1 - q)) = Real.sqrt ((1 - q) * η) := by
  have hqBar : 0 < 1 - q := sub_pos.mpr hq1
  rw [Real.sqrt_div hη, Real.sqrt_mul hqBar.le]
  have hs : Real.sqrt (1 - q) ≠ 0 := (Real.sqrt_pos.mpr hqBar).ne'
  have hsq : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt hqBar.le
  field_simp
  rw [hsq]
  ring

/-- Explicit formula `b_1^2 = q (1 - a_1^2) + η ((1 - q) w_x - q w_f)` from the quadratic
invariant at `j = 1`. -/
lemma seqB_one_sq_eq {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq1 : q ≤ 1)
    {w : WeightVector} {η : ℝ}
    (hord : IsOrderedRadius N q (inducedRadius q w η)) :
    seqB N q (inducedRadius q w η) 1 ^ 2 =
      q * (1 - seqA N q (inducedRadius q w η) 1 ^ 2) +
        η * ((1 - q) * w.x - q * w.f) := by
  have hinv := hord.quadratic_invariant hq1 le_rfl hN
  have hr2 : inducedRadius q w η ^ 2 = inducedRadiusSq q w η :=
    Real.sq_sqrt (inducedRadiusSq_pos_of_isOrderedRadius hord).le
  rw [hr2, inducedRadiusSq] at hinv
  linarith

/-- **Lemma 4.6 (`L:existence-margin`)**: Uniform positive margin on `1 - a_1` and `b_1^2`
when `η > 0`, `r_{η,w} ∈ 𝒪_N(q)`, and `H_w(η) ≥ 0`. -/
lemma existence_margin {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} (hw : w.IsSimplex) {η : ℝ} (hη : 0 < η)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (hH : 0 ≤ matchingResidual N q w η) :
    η * (w.x + q ^ 2 / (1 - q)) ≤ 1 - seqA N q (inducedRadius q w η) 1 ∧
    η * (w.x + q ^ 2 / (1 - q)) ≤ seqB N q (inducedRadius q w η) 1 ^ 2 ∧
    0 < η * (w.x + q ^ 2 / (1 - q)) := by
  set r := inducedRadius q w η
  set a₁ := seqA N q r 1
  set b₁ := seqB N q r 1
  set s := Real.sqrt (η / (1 - q))
  have hqBar : 0 < 1 - q := sub_pos.mpr hq1
  have ha0 : 0 < a₁ := hord.seqA_pos le_rfl hN
  have ha1 : a₁ < 1 := hord.seqA_one_lt_one
  have hb0 : 0 < b₁ := hord.seqB_one_pos
  have hH_def : matchingResidual N q w η = 1 - a₁ - η * (w.x + w.f) - s * b₁ := rfl
  have h1a : η * w.x + s * b₁ ≤ 1 - a₁ := by
    have hwf : 0 ≤ η * w.f := mul_nonneg hη.le hw.2.1
    linarith
  have hb_sq_eq := seqB_one_sq_eq hN hq1.le hord
  have ha_sq_le : a₁ ^ 2 ≤ a₁ := by nlinarith
  have hb_sq_ge : η * w.x + q * s * b₁ ≤ b₁ ^ 2 := by
    have h1 : q * (1 - a₁) ≤ q * (1 - a₁ ^ 2) := by nlinarith
    have h2 : q * (1 - a₁) + η * ((1 - q) * w.x - q * w.f) =
        q * matchingResidual N q w η + η * w.x + q * s * b₁ := by
      rw [hH_def]
      ring
    nlinarith
  have hb_ge_qs : q * s ≤ b₁ := by
    have hwx : 0 ≤ η * w.x := mul_nonneg hη.le hw.1
    nlinarith
  have hs_sq : s ^ 2 = η / (1 - q) := Real.sq_sqrt (div_nonneg hη.le hqBar.le)
  have hb_sq_bound : η * (w.x + q ^ 2 / (1 - q)) ≤ b₁ ^ 2 := by
    have hstep : η * w.x + q * s * (q * s) ≤ b₁ ^ 2 := by
      have : 0 ≤ q * s := mul_nonneg hq0 (Real.sqrt_nonneg _)
      nlinarith
    have heq : η * (w.x + q ^ 2 / (1 - q)) = η * w.x + q * s * (q * s) := by
      calc
        η * (w.x + q ^ 2 / (1 - q)) = η * w.x + q ^ 2 * (η / (1 - q)) := by ring
        _ = η * w.x + q ^ 2 * s ^ 2 := by rw [hs_sq]
        _ = η * w.x + q * s * (q * s) := by ring
    linarith
  have ha_bound : η * (w.x + q ^ 2 / (1 - q)) ≤ 1 - a₁ := by
    have hstep : η * w.x + s * (q * s) ≤ 1 - a₁ := by
      have : 0 ≤ s := Real.sqrt_nonneg _
      nlinarith
    have hq2_le : q ^ 2 ≤ q := by nlinarith
    have hdiv_le : q ^ 2 / (1 - q) ≤ q / (1 - q) :=
      div_le_div_of_nonneg_right hq2_le hqBar.le
    have heq : η * (w.x + q / (1 - q)) = η * w.x + s * (q * s) := by
      calc
        η * (w.x + q / (1 - q)) = η * w.x + q * (η / (1 - q)) := by ring
        _ = η * w.x + q * s ^ 2 := by rw [hs_sq]
        _ = η * w.x + s * (q * s) := by ring
    have hle : η * (w.x + q ^ 2 / (1 - q)) ≤ η * (w.x + q / (1 - q)) :=
      mul_le_mul_of_nonneg_left (by linarith) hη.le
    linarith
  have hpos : 0 < η * (w.x + q ^ 2 / (1 - q)) := by
    rcases hq0.eq_or_lt with rfl | hq_pos
    · have hr2_pos : 0 < inducedRadiusSq 0 w η := inducedRadiusSq_pos_of_isOrderedRadius hord
      simp only [inducedRadiusSq, zero_add, sub_zero, one_mul, zero_mul, sub_zero] at hr2_pos
      have hwx_pos : 0 < w.x := by nlinarith
      have h0 : (0 : ℝ) ^ 2 / (1 - 0) = 0 := by norm_num
      rw [h0, add_zero]
      exact mul_pos hη hwx_pos
    · have hq2_pos : 0 < q ^ 2 / (1 - q) := div_pos (sq_pos_of_pos hq_pos) hqBar
      exact mul_pos hη (by linarith [hw.1])
  exact ⟨ha_bound, hb_sq_bound, hpos⟩

/-! ### Section 4.3: Initial coupling, boundary quantities, and Lemmas 4.8–4.9 -/

/-- Initial boundary first coordinate `a_0 := d_1 a_1 + c_1 b_1` (Eq. (4.7)). -/
noncomputable def boundaryA (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ) : ℝ :=
  let r := inducedRadius q w η
  seqD N q r 1 * seqA N q r 1 + boundaryC N q w η * seqB N q r 1

/-- Initial boundary second coordinate `b_0 := -q c_1 a_1 + d_1 b_1` (Eq. (4.7)). -/
noncomputable def boundaryB (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ) : ℝ :=
  let r := inducedRadius q w η;
  -q * boundaryC N q w η * seqA N q r 1 + seqD N q r 1 * seqB N q r 1

/-- Extended first coordinate `a_k` for `0 ≤ k ≤ N`: `boundaryA` at `k = 0` and `seqA`
for `k ≥ 1`. -/
noncomputable def extSeqA (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then boundaryA N q w η else seqA N q (inducedRadius q w η) k

/-- Extended second coordinate `b_k` for `0 ≤ k ≤ N`: `boundaryB` at `k = 0` and `seqB`
for `k ≥ 1`. -/
noncomputable def extSeqB (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then boundaryB N q w η else seqB N q (inducedRadius q w η) k

@[simp]
lemma extSeqA_zero (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ) :
    extSeqA N q w η 0 = boundaryA N q w η := rfl

@[simp]
lemma extSeqA_succ (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ) (k : ℕ) :
    extSeqA N q w η (k + 1) = seqA N q (inducedRadius q w η) (k + 1) := rfl

@[simp]
lemma extSeqB_zero (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ) :
    extSeqB N q w η 0 = boundaryB N q w η := rfl

@[simp]
lemma extSeqB_succ (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ) (k : ℕ) :
    extSeqB N q w η (k + 1) = seqB N q (inducedRadius q w η) (k + 1) := rfl

/-- **Lemma 4.8 (`L:recurrence-interface-matched`), product identity**:
`c_1 b_1 = (1 - a_1)(1 + q a_1) - η w_f - q̄ H_w(η)`. -/
lemma boundaryC_mul_seqB_one {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq1 : q < 1)
    {w : WeightVector} {η : ℝ} (hη : 0 ≤ η)
    (hord : IsOrderedRadius N q (inducedRadius q w η)) :
    boundaryC N q w η * seqB N q (inducedRadius q w η) 1 =
      (1 - seqA N q (inducedRadius q w η) 1) * (1 + q * seqA N q (inducedRadius q w η) 1) -
        η * w.f - (1 - q) * matchingResidual N q w η := by
  set r := inducedRadius q w η
  have hb_sq := seqB_one_sq_eq hN hq1.le hord
  have hsqrt : Real.sqrt ((1 - q) * η) * seqB N q r 1 =
      (1 - q) * (1 - seqA N q r 1 - η * (w.x + w.f) - matchingResidual N q w η) := by
    rw [← mul_sqrt_div_eq_sqrt_mul hq1 hη]
    unfold matchingResidual
    dsimp only [r]
    ring
  unfold boundaryC
  dsimp only [r]
  linarith [show (seqB N q r 1 + Real.sqrt ((1 - q) * η)) * seqB N q r 1 =
    seqB N q r 1 ^ 2 + Real.sqrt ((1 - q) * η) * seqB N q r 1 by ring]

/-- **Lemma 4.8 (`L:recurrence-interface-matched`), Eq. (4.8a)**:
`a_0 = 1 - η w_f - q̄ H_w(η)`. -/
lemma boundaryA_eq {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq1 : q < 1)
    {w : WeightVector} {η : ℝ} (hη : 0 ≤ η)
    (hord : IsOrderedRadius N q (inducedRadius q w η)) :
    boundaryA N q w η = 1 - η * w.f - (1 - q) * matchingResidual N q w η := by
  have hcb := boundaryC_mul_seqB_one hN hq1 hη hord
  unfold boundaryA seqD
  linarith

/-- **Lemma 4.8 (`L:recurrence-interface-matched`), Eq. (4.8b)**:
`b_0 = q̄ b_1 - q a_1 √(q̄ η)`. -/
lemma boundaryB_eq (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ) :
    boundaryB N q w η =
      (1 - q) * seqB N q (inducedRadius q w η) 1 -
        q * seqA N q (inducedRadius q w η) 1 * Real.sqrt ((1 - q) * η) := by
  unfold boundaryB boundaryC seqD
  ring

/-- **Lemma 4.8 (`L:recurrence-interface-matched`), Eq. (4.8c)**:
`c_1^2 = (1 - a_1)(1 + d_1) + η (q̄ w_g - w_f) - 2 q̄ H_w(η)`. -/
lemma boundaryC_sq {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq1 : q < 1)
    {w : WeightVector} (hw : w.IsSimplex) {η : ℝ} (hη : 0 ≤ η)
    (hord : IsOrderedRadius N q (inducedRadius q w η)) :
    boundaryC N q w η ^ 2 =
      (1 - seqA N q (inducedRadius q w η) 1) * (1 + seqD N q (inducedRadius q w η) 1) +
        η * ((1 - q) * w.g - w.f) - 2 * (1 - q) * matchingResidual N q w η := by
  set r := inducedRadius q w η
  have hcb := boundaryC_mul_seqB_one hN hq1 hη hord
  have hb_sq := seqB_one_sq_eq hN hq1.le hord
  have hqBar : 0 ≤ (1 - q) * η := mul_nonneg (sub_nonneg.mpr hq1.le) hη
  have hsq : boundaryC N q w η ^ 2 =
      2 * (boundaryC N q w η * seqB N q r 1) - seqB N q r 1 ^ 2 + (1 - q) * η := by
    have hdiff : boundaryC N q w η - seqB N q r 1 = Real.sqrt ((1 - q) * η) := by
      unfold boundaryC
      dsimp only [r]
      ring
    have hsq' : (boundaryC N q w η - seqB N q r 1) ^ 2 = (1 - q) * η := by
      rw [hdiff, Real.sq_sqrt hqBar]
    linarith
  have hwsum : w.x + w.f + w.g = 1 := hw.2.2.2
  rw [hsq, hcb, hb_sq]
  unfold seqD
  dsimp only [r]
  linear_combination -η * (1 - q) * hwsum

/-- Positivity of the initial boundary coefficient `c_1` and strict inequality `b_1 < c_1`. -/
lemma seqB_one_lt_boundaryC {N : ℕ} {q : ℝ} (hq1 : q < 1) {w : WeightVector}
    {η : ℝ} (hη : 0 < η) :
    seqB N q (inducedRadius q w η) 1 < boundaryC N q w η := by
  unfold boundaryC
  have hpos : 0 < Real.sqrt ((1 - q) * η) := Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hq1) hη)
  linarith

/-- Positivity of `c_1 = b_1 + √(q̄ η)` when `r_{η,w} ∈ 𝒪_N(q)` and `η > 0`. -/
lemma boundaryC_pos {N : ℕ} {q : ℝ} (hq1 : q < 1) {w : WeightVector}
    {η : ℝ} (hη : 0 < η) (hord : IsOrderedRadius N q (inducedRadius q w η)) :
    0 < boundaryC N q w η :=
  hord.seqB_one_pos.trans (seqB_one_lt_boundaryC hq1 hη)

/-- Unified strict inequality `b_{k+1} < itemwfC (k+1)` for `0 ≤ k < N` (used in Lemma 5.3). -/
lemma seqB_lt_itemwfC {N : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} {η : ℝ} (hη : 0 < η)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    {k : ℕ} (hkN : k < N) :
    seqB N q (inducedRadius q w η) (k + 1) < itemwfC N q w η (k + 1) := by
  cases k with
  | zero =>
    simpa [itemwfC] using seqB_one_lt_boundaryC hq1 hη
  | succ k' =>
    have hne : k' + 1 + 1 ≠ 1 := by omega
    simp only [itemwfC, hne, ↓reduceIte]
    exact hord.seqB_lt_seqC hq0 hq1 (by omega) hkN

/-- Unified positivity `0 < itemwfC (k+1)` for `0 ≤ k < N`. -/
lemma itemwfC_pos {N : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} {η : ℝ} (hη : 0 < η)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    {k : ℕ} (hkN : k < N) :
    0 < itemwfC N q w η (k + 1) :=
  (hord.seqB_pos hq0 hq1 (by omega) hkN).trans (seqB_lt_itemwfC hq0 hq1 hη hord hkN)

/-- Positivity of `b_0` under a nonnegative matching residual (Eq. (5.5), used in Lemma 5.3). -/
lemma boundaryB_pos {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} (hw : w.IsSimplex) {η : ℝ} (hη : 0 < η)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (hH : 0 ≤ matchingResidual N q w η) :
    0 < boundaryB N q w η := by
  rw [boundaryB_eq]
  have hqBar : 0 < 1 - q := sub_pos.mpr hq1
  have hb1 : 0 < seqB N q (inducedRadius q w η) 1 := hord.seqB_one_pos
  rcases hq0.eq_or_lt with rfl | hq_pos
  · simp [hb1]
  · have hm := (existence_margin hN hq0 hq1 hw hη hord hH).2.1
    have hwx : 0 ≤ η * w.x := mul_nonneg hη.le hw.1
    have hsq : (q * Real.sqrt (η / (1 - q))) ^ 2 ≤ seqB N q (inducedRadius q w η) 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hη.le hqBar.le)]
      have heq : η * (w.x + q ^ 2 / (1 - q)) = η * w.x + q ^ 2 * (η / (1 - q)) := by ring
      linarith
    have hb_ge : q * Real.sqrt (η / (1 - q)) ≤ seqB N q (inducedRadius q w η) 1 := by
      have hnn : 0 ≤ q * Real.sqrt (η / (1 - q)) := mul_nonneg hq_pos.le (Real.sqrt_nonneg _)
      nlinarith
    have hmul : q * Real.sqrt ((1 - q) * η) ≤ (1 - q) * seqB N q (inducedRadius q w η) 1 := by
      calc
        q * Real.sqrt ((1 - q) * η)
            = q * ((1 - q) * Real.sqrt (η / (1 - q))) := by
              rw [mul_sqrt_div_eq_sqrt_mul hq1 hη.le]
        _ = (1 - q) * (q * Real.sqrt (η / (1 - q))) := by ring
        _ ≤ (1 - q) * seqB N q (inducedRadius q w η) 1 :=
              mul_le_mul_of_nonneg_left hb_ge hqBar.le
    have ha1 : seqA N q (inducedRadius q w η) 1 < 1 := hord.seqA_one_lt_one
    have hsqrt_pos : 0 < Real.sqrt ((1 - q) * η) := Real.sqrt_pos.mpr (mul_pos hqBar hη)
    have hpos : 0 < q * (1 - seqA N q (inducedRadius q w η) 1) * Real.sqrt ((1 - q) * η) :=
      mul_pos (mul_pos hq_pos (sub_pos.mpr ha1)) hsqrt_pos
    have hdist : q * (1 - seqA N q (inducedRadius q w η) 1) * Real.sqrt ((1 - q) * η) =
        q * Real.sqrt ((1 - q) * η) -
          q * seqA N q (inducedRadius q w η) 1 * Real.sqrt ((1 - q) * η) := by ring
    linarith

/-- Boundary radius identity `r^2 - q a_0 = q̄ (η w_x + q H_w(η))` (used in Lemma 5.3). -/
lemma inducedRadiusSq_sub_mul_boundaryA {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq1 : q < 1)
    {w : WeightVector} {η : ℝ} (hη : 0 ≤ η)
    (hord : IsOrderedRadius N q (inducedRadius q w η)) :
    inducedRadiusSq q w η - q * boundaryA N q w η =
      (1 - q) * (η * w.x + q * matchingResidual N q w η) := by
  rw [boundaryA_eq hN hq1 hη hord, inducedRadiusSq]
  ring

/-- Unified first-coordinate step `a_k = d_{k+1} a_{k+1} + c_{k+1} b_{k+1}` for `0 ≤ k < N`
(combining Eq. (4.7) at `k = 0` and Eq. (2.6) for `1 ≤ k < N`). -/
lemma extSeqA_step {N k : ℕ} (hkN : k < N) (q : ℝ) (w : WeightVector) (η : ℝ) :
    extSeqA N q w η k =
      seqD N q (inducedRadius q w η) (k + 1) * seqA N q (inducedRadius q w η) (k + 1) +
        itemwfC N q w η (k + 1) * seqB N q (inducedRadius q w η) (k + 1) := by
  cases k with
  | zero =>
    simp [extSeqA, boundaryA, itemwfC]
  | succ k' =>
    have hne : k' + 1 + 1 ≠ 1 := by omega
    simp only [extSeqA_succ, itemwfC, hne, ↓reduceIte]
    exact seqA_step (by omega) hkN q (inducedRadius q w η)

/-- Unified second-coordinate step `b_k = -q c_{k+1} a_{k+1} + d_{k+1} b_{k+1}` for `0 ≤ k < N`
(combining Eq. (4.7) at `k = 0` and Eq. (2.6) for `1 ≤ k < N`). -/
lemma extSeqB_step {N k : ℕ} (hkN : k < N) (q : ℝ) (w : WeightVector) (η : ℝ) :
    extSeqB N q w η k =
      -q * itemwfC N q w η (k + 1) * seqA N q (inducedRadius q w η) (k + 1) +
        seqD N q (inducedRadius q w η) (k + 1) * seqB N q (inducedRadius q w η) (k + 1) := by
  cases k with
  | zero =>
    simp [extSeqB, boundaryB, itemwfC]
  | succ k' =>
    have hne : k' + 1 + 1 ≠ 1 := by omega
    simp only [extSeqB_succ, itemwfC, hne, ↓reduceIte]
    exact seqB_step (by omega) hkN q (inducedRadius q w η)

/-- **Lemma 4.9 (`L:recurrence-boundary-identities`), Eq. (4.9)**:
`a_k b_{k+1} - a_{k+1} b_k = r_{η,w}^2 c_{k+1}` for every `0 ≤ k < N`. -/
lemma extSeq_cross_identity {N k : ℕ} (hkN : k < N) {q : ℝ} (hq1 : q ≤ 1)
    {w : WeightVector} {η : ℝ}
    (hord : IsOrderedRadius N q (inducedRadius q w η)) :
    extSeqA N q w η k * seqB N q (inducedRadius q w η) (k + 1) -
        seqA N q (inducedRadius q w η) (k + 1) * extSeqB N q w η k =
      inducedRadiusSq q w η * itemwfC N q w η (k + 1) := by
  have hinv := hord.quadratic_invariant hq1 (j := k + 1) (by omega) hkN
  have hr2 : inducedRadius q w η ^ 2 = inducedRadiusSq q w η :=
    Real.sq_sqrt (inducedRadiusSq_pos_of_isOrderedRadius hord).le
  rw [extSeqA_step hkN, extSeqB_step hkN]
  linear_combination itemwfC N q w η (k + 1) * (hinv.trans hr2)

/-- **Lemma 4.9 (`L:recurrence-boundary-identities`), Eq. (4.10)**:
`(1 - a_{k+1})(1 + q a_{k+1}) - (1 - a_k) = b_{k+1} c_{k+1}` for every `0 ≤ k < N`. -/
lemma extSeq_product_identity {N k : ℕ} (hkN : k < N) (q : ℝ) (w : WeightVector) (η : ℝ) :
    (1 - seqA N q (inducedRadius q w η) (k + 1)) *
        (1 + q * seqA N q (inducedRadius q w η) (k + 1)) -
        (1 - extSeqA N q w η k) =
      seqB N q (inducedRadius q w η) (k + 1) * itemwfC N q w η (k + 1) := by
  rw [extSeqA_step hkN]
  unfold seqD
  ring

end WeightedOracleComplexity
