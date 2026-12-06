module

public import WeightedOracleComplexity.Proofs.RecurrenceProps

/-!
# Certificate Decomposition and Candidate Chain (Section 5 & Appendix A.3)

This file develops the pure scalar theory of Section 5 and Appendix A.3 of
[arXiv:2609.33360](https://arxiv.org/abs/2609.33360) without any Hilbert-space or zero-chain
dependencies:

* **Scalar certificate and initial-condition data** (Definition 3.8, Eqs. (3.16)–(3.17)) and the
  associated weight sequence `piSeq` (Definition 3.6, Eq. (3.13)): `Phi`, `Bx`, `Bf`, `Bg`,
  `piSeq`.
* **Lemma A.2 (`L:certificate-local-identity`)**: `certificate_local_identity`.
* **Lemma 5.1 (`L:certificate-decomposition`)**: `certificate_decomposition`.
* **Candidate chain construction** (Eqs. (5.2)–(5.4)): `candD`, `candGamma`, `candDelta`.
* **Lemma 5.3 (`L:candidate-admissible`)**: positivity/sign conditions (`cand_signs`), exact chain
  equality (`cand_chain_eq`, Eq. (5.5)), explicit weight formula (`cand_piSeq_eq`), monotonicity
  and positivity of `π_k` (`cand_piSeq_pos`, `cand_piSeq_antitone`), and terminal admissibility
  (`cand_terminal_admissible`).
* **Certificate identity (Eq. (5.6))** (`cand_certificate_identity`) and **quadratic homogeneity**
  of `Phi, Bx, Bf, Bg` in `D₀` (`candD_scale`, `candGamma_scale`, `candDelta_scale`,
  `cand_Phi_scale`, `cand_Bx_scale`, `cand_Bf_scale`, `cand_Bg_scale`).
-/

@[expose] public section

open scoped BigOperators

namespace WeightedOracleComplexity.Proofs.CandidateChain

/-! ### Scalar certificate data (Eqs. (3.16)–(3.17)) and weight sequence (Eq. (3.13)) -/

/-- Certificate value `Φ` (Definition 3.8, Eq. (3.16)):
`D_N^2 - ((D_N - γ_N)^2 + q ∑_{l=0}^{N-1} (D_l - δ_l)^2) / (1 - q)`. -/
noncomputable def Phi (N : ℕ) (q : ℝ) (D γ δ : ℕ → ℝ) : ℝ :=
  D N ^ 2 -
    ((D N - γ N) ^ 2 + q * ∑ l ∈ Finset.range N, (D l - δ l) ^ 2) / (1 - q)

/-- Initial squared-distance quantity `B_x = ∑_{l=0}^N D_l^2` (Eq. (3.17)). -/
def Bx (N : ℕ) (D : ℕ → ℝ) : ℝ :=
  ∑ l ∈ Finset.range (N + 1), D l ^ 2

/-- Initial scaled-suboptimality quantity
`B_f = D_0^2 - ((D_0 - γ_0)^2 + q ∑_{l=1}^N D_l^2) / (1 - q)` (Eq. (3.17)). -/
noncomputable def Bf (N : ℕ) (q : ℝ) (D γ : ℕ → ℝ) : ℝ :=
  D 0 ^ 2 -
    ((D 0 - γ 0) ^ 2 + q * ∑ l ∈ Finset.Ico 1 (N + 1), D l ^ 2) / (1 - q)

/-- Initial scaled-gradient-norm quantity `B_g = γ_0^2` (Eq. (3.17)). -/
def Bg (γ : ℕ → ℝ) : ℝ :=
  γ 0 ^ 2

/-- Associated weight sequence `π_k` (Definition 3.6, Eq. (3.13)):
`π_0 = 1`, `π_{k+1} = (π_k γ_k - q D_k) / (γ_k - q δ_k)`. -/
noncomputable def piSeq (q : ℝ) (D γ δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (piSeq q D γ δ k * γ k - q * D k) / (γ k - q * δ k)

@[simp]
lemma piSeq_zero (q : ℝ) (D γ δ : ℕ → ℝ) : piSeq q D γ δ 0 = 1 := rfl

lemma piSeq_succ (q : ℝ) (D γ δ : ℕ → ℝ) (k : ℕ) :
    piSeq q D γ δ (k + 1) = (piSeq q D γ δ k * γ k - q * D k) / (γ k - q * δ k) := rfl

/-- Scaled formula `(1 - q) Φ = (1 - q) D_N^2 - (D_N - γ_N)^2 - q ∑_{k<N} (D_k - δ_k)^2`. -/
lemma mul_Phi_eq {N : ℕ} {q : ℝ} (hq1 : q < 1) (D γ δ : ℕ → ℝ) :
    (1 - q) * Phi N q D γ δ =
      (1 - q) * D N ^ 2 - (D N - γ N) ^ 2 -
        q * ∑ l ∈ Finset.range N, (D l - δ l) ^ 2 := by
  have hqBar_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  unfold Phi
  field_simp
  ring

/-- Split `Bx N D = D 0 ^ 2 + ∑ l ∈ Finset.Ico 1 (N + 1), D l ^ 2`. -/
lemma Bx_eq_zero_add_Ico (N : ℕ) (D : ℕ → ℝ) :
    Bx N D = D 0 ^ 2 + ∑ l ∈ Finset.Ico 1 (N + 1), D l ^ 2 := by
  unfold Bx
  have hsplit : Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]

/-- Scaled formula `(1 - q) B_f = -q B_x + 2 D_0 γ_0 - γ_0^2`. -/
lemma mul_Bf_eq {N : ℕ} {q : ℝ} (hq1 : q < 1) (D γ : ℕ → ℝ) :
    (1 - q) * Bf N q D γ = -q * Bx N D + 2 * D 0 * γ 0 - γ 0 ^ 2 := by
  have hqBar_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hBx := Bx_eq_zero_add_Ico N D
  unfold Bf
  rw [hBx]
  field_simp
  ring

/-! ### Lemma A.2 (`L:certificate-local-identity`) and Lemma 5.1 (`L:certificate-decomposition`) -/

/-- **Lemma A.2 (`L:certificate-local-identity`)**: Local quadratic algebraic identity for
every `0 ≤ k < N` and arbitrary scalars `D, γ, δ ∈ ℝ`. -/
lemma certificate_local_identity
    {N k : ℕ} (hkN : k < N) {q : ℝ} (hq1 : q ≤ 1)
    {w : WeightVector} {η : ℝ}
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (D γ δ : ℝ) :
    let r := inducedRadius q w η
    let a0 := extSeqA N q w η k
    let a1 := seqA N q r (k + 1)
    let b1 := seqB N q r (k + 1)
    let c1 := itemwfC N q w η (k + 1)
    (b1 * D - c1 * γ) ^ 2 +
      q * (δ - a1 * D - (1 - a1) * γ) ^ 2 +
      2 * (1 - a1) * (γ - q * δ) * (D - γ) =
    (inducedRadiusSq q w η - q) * D ^ 2 +
      q * (D - δ) ^ 2 +
      2 * (1 - a0) * D * γ +
      (c1 ^ 2 - (1 - a1) * (1 + (1 - q) + q * a1)) * γ ^ 2 := by
  dsimp only
  have hinv := hord.quadratic_invariant hq1 (j := k + 1) (by omega) hkN
  have hr2 : inducedRadius q w η ^ 2 = inducedRadiusSq q w η :=
    Real.sq_sqrt (inducedRadiusSq_pos_of_isOrderedRadius hord).le
  have hinv' : q * seqA N q (inducedRadius q w η) (k + 1) ^ 2 +
      seqB N q (inducedRadius q w η) (k + 1) ^ 2 = inducedRadiusSq q w η :=
    hinv.trans hr2
  have hprod := extSeq_product_identity hkN q w η
  linear_combination D ^ 2 * hinv' + 2 * D * γ * hprod

/-- **Lemma 5.1 (`L:certificate-decomposition`)**: Exact sum-of-squares and chain-slack
decomposition of `η (w_x B_x + w_f B_f + w_g B_g) - Φ`. -/
theorem certificate_decomposition
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq1 : q < 1)
    {w : WeightVector} (hw : w.IsSimplex) {η : ℝ} (hη : 0 ≤ η)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (D γ δ : ℕ → ℝ) :
    let r := inducedRadius q w η
    η * (w.x * Bx N D + w.f * Bf N q D γ + w.g * Bg γ) - Phi N q D γ δ =
      (1 / (1 - q)) *
        ((∑ k ∈ Finset.range N,
            (seqB N q r (k + 1) * D k - itemwfC N q w η (k + 1) * γ k) ^ 2) +
          (γ N - seqA N q r N * D N) ^ 2 +
          q * (∑ k ∈ Finset.range N,
            (δ k - seqA N q r (k + 1) * D k - (1 - seqA N q r (k + 1)) * γ k) ^ 2) +
          2 * (∑ k ∈ Finset.range N,
            (1 - seqA N q r (k + 1)) *
              ((γ k - q * δ k) * (D k - γ k) - D (k + 1) * γ (k + 1)))) -
        2 * matchingResidual N q w η * γ 0 * (D 0 - γ 0) := by
  dsimp only
  set r := inducedRadius q w η
  set H := matchingResidual N q w η
  have hqBar_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hqBar_ne : 1 - q ≠ 0 := hqBar_pos.ne'
  have h_sum_local :
      (∑ k ∈ Finset.range N,
        (seqB N q r (k + 1) * D k - itemwfC N q w η (k + 1) * γ k) ^ 2) +
      q * (∑ k ∈ Finset.range N,
        (δ k - seqA N q r (k + 1) * D k - (1 - seqA N q r (k + 1)) * γ k) ^ 2) +
      2 * (∑ k ∈ Finset.range N,
        (1 - seqA N q r (k + 1)) * ((γ k - q * δ k) * (D k - γ k))) =
      (inducedRadiusSq q w η - q) * (∑ k ∈ Finset.range N, D k ^ 2) +
      q * (∑ k ∈ Finset.range N, (D k - δ k) ^ 2) +
      (∑ k ∈ Finset.range N, 2 * (1 - extSeqA N q w η k) * D k * γ k) +
      (∑ k ∈ Finset.range N,
        (itemwfC N q w η (k + 1) ^ 2 -
          (1 - seqA N q r (k + 1)) * (1 + (1 - q) + q * seqA N q r (k + 1))) * γ k ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have hloc := certificate_local_identity hkN hq1.le hord (D k) (γ k) (δ k)
    dsimp only at hloc
    linarith
  have h_c_sum :
      (∑ k ∈ Finset.range N,
        (itemwfC N q w η (k + 1) ^ 2 -
          (1 - seqA N q r (k + 1)) * (1 + (1 - q) + q * seqA N q r (k + 1))) * γ k ^ 2) =
      (η * ((1 - q) * w.g - w.f) - 2 * (1 - q) * H) * γ 0 ^ 2 := by
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.zero_add, itemwfC, ↓reduceIte]
      have hc1 := boundaryC_sq hN hq1 hw hη hord
      unfold seqD at hc1
      have hdiff : boundaryC N q w η ^ 2 -
          (1 - seqA N q r 1) * (1 + (1 - q) + q * seqA N q r 1) =
          η * ((1 - q) * w.g - w.f) - 2 * (1 - q) * H := by
        dsimp only [r, H]
        linarith
      rw [hdiff]
    · intro k hk hne
      have hkN : k < N := Finset.mem_range.mp hk
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hne
      have hne1 : k + 1 ≠ 1 := by omega
      simp only [itemwfC, hne1, ↓reduceIte]
      have hcsq := seqC_sq (hord.radicand_nonneg (k := k + 1) (by omega) hkN)
      dsimp only [r]
      rw [hcsq, sub_self, zero_mul]
    · intro h0
      exact absurd (Finset.mem_range.mpr hN) h0
  have h_tele :
      (∑ k ∈ Finset.range N, 2 * (1 - extSeqA N q w η k) * D k * γ k) -
      2 * (∑ k ∈ Finset.range N, (1 - seqA N q r (k + 1)) * (D (k + 1) * γ (k + 1))) =
      2 * (1 - boundaryA N q w η) * D 0 * γ 0 - 2 * (1 - seqA N q r N) * D N * γ N := by
    have h2 : 2 * (∑ k ∈ Finset.range N,
          (1 - seqA N q r (k + 1)) * (D (k + 1) * γ (k + 1))) =
        ∑ k ∈ Finset.range N, 2 * (1 - extSeqA N q w η (k + 1)) * D (k + 1) * γ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [extSeqA_succ]
      ring
    rw [h2, ← Finset.sum_sub_distrib]
    have hsub := Finset.sum_range_sub' (fun k ↦ 2 * (1 - extSeqA N q w η k) * D k * γ k) N
    have hN0 : N ≠ 0 := by omega
    simp only [extSeqA, hN0, ↓reduceIte] at hsub
    exact hsub
  have h_split_cross :
      2 * (∑ k ∈ Finset.range N,
        (1 - seqA N q r (k + 1)) *
          ((γ k - q * δ k) * (D k - γ k) - D (k + 1) * γ (k + 1))) =
      2 * (∑ k ∈ Finset.range N,
        (1 - seqA N q r (k + 1)) * ((γ k - q * δ k) * (D k - γ k))) -
      2 * (∑ k ∈ Finset.range N,
        (1 - seqA N q r (k + 1)) * (D (k + 1) * γ (k + 1))) := by
    have hcongr :
        (∑ k ∈ Finset.range N,
          (1 - seqA N q r (k + 1)) *
            ((γ k - q * δ k) * (D k - γ k) - D (k + 1) * γ (k + 1))) =
        (∑ k ∈ Finset.range N,
          (1 - seqA N q r (k + 1)) * ((γ k - q * δ k) * (D k - γ k))) -
        (∑ k ∈ Finset.range N,
          (1 - seqA N q r (k + 1)) * (D (k + 1) * γ (k + 1))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcongr]
    ring
  have h_term_block :
      (inducedRadiusSq q w η - q) * D N ^ 2 - (1 - q) * D N ^ 2 +
        (D N - γ N) ^ 2 + 2 * (1 - seqA N q r N) * D N * γ N =
      (γ N - seqA N q r N * D N) ^ 2 := by
    have hr2 : inducedRadiusSq q w η = r ^ 2 :=
      (Real.sq_sqrt (inducedRadiusSq_pos_of_isOrderedRadius hord).le).symm
    rw [hr2, seqA_terminal]
    ring
  have h_Bx_split : Bx N D = (∑ k ∈ Finset.range N, D k ^ 2) + D N ^ 2 := by
    unfold Bx
    exact Finset.sum_range_succ (fun l ↦ D l ^ 2) N
  have h_scaled :
      (1 - q) * (η * (w.x * Bx N D + w.f * Bf N q D γ + w.g * Bg γ) - Phi N q D γ δ) =
      (inducedRadiusSq q w η - q) * (∑ k ∈ Finset.range N, D k ^ 2) +
      (inducedRadiusSq q w η - q) * D N ^ 2 +
      q * (∑ k ∈ Finset.range N, (D k - δ k) ^ 2) -
      (1 - q) * D N ^ 2 + (D N - γ N) ^ 2 +
      η * w.f * (2 * D 0 * γ 0 - γ 0 ^ 2) + (1 - q) * η * w.g * γ 0 ^ 2 := by
    have hBf := mul_Bf_eq (N := N) hq1 D γ
    have hPhi := mul_Phi_eq (N := N) hq1 D γ δ
    have hrad : inducedRadiusSq q w η - q = η * ((1 - q) * w.x - q * w.f) := by
      unfold inducedRadiusSq
      ring
    unfold Bg
    linear_combination η * w.f * hBf - hPhi +
      (η * ((1 - q) * w.x - q * w.f)) * h_Bx_split -
      ((∑ k ∈ Finset.range N, D k ^ 2) + D N ^ 2) * hrad
  have ha0 := boundaryA_eq hN hq1 hη hord
  have h_scaled_rhs :
      (1 - q) * (η * (w.x * Bx N D + w.f * Bf N q D γ + w.g * Bg γ) - Phi N q D γ δ) =
      ((∑ k ∈ Finset.range N,
          (seqB N q r (k + 1) * D k - itemwfC N q w η (k + 1) * γ k) ^ 2) +
        (γ N - seqA N q r N * D N) ^ 2 +
        q * (∑ k ∈ Finset.range N,
          (δ k - seqA N q r (k + 1) * D k - (1 - seqA N q r (k + 1)) * γ k) ^ 2) +
        2 * (∑ k ∈ Finset.range N,
          (1 - seqA N q r (k + 1)) *
            ((γ k - q * δ k) * (D k - γ k) - D (k + 1) * γ (k + 1)))) -
      (1 - q) * (2 * H * γ 0 * (D 0 - γ 0)) := by
    dsimp only [H] at ha0 h_c_sum ⊢
    linear_combination h_scaled - h_sum_local - h_c_sum - h_tele - h_split_cross +
      h_term_block + (2 * D 0 * γ 0) * ha0
  apply mul_left_cancel₀ hqBar_ne
  calc
    (1 - q) * (η * (w.x * Bx N D + w.f * Bf N q D γ + w.g * Bg γ) - Phi N q D γ δ)
        = ((∑ k ∈ Finset.range N,
            (seqB N q r (k + 1) * D k - itemwfC N q w η (k + 1) * γ k) ^ 2) +
          (γ N - seqA N q r N * D N) ^ 2 +
          q * (∑ k ∈ Finset.range N,
            (δ k - seqA N q r (k + 1) * D k - (1 - seqA N q r (k + 1)) * γ k) ^ 2) +
          2 * (∑ k ∈ Finset.range N,
            (1 - seqA N q r (k + 1)) *
              ((γ k - q * δ k) * (D k - γ k) - D (k + 1) * γ (k + 1)))) -
          (1 - q) * (2 * H * γ 0 * (D 0 - γ 0)) := h_scaled_rhs
    _ = (1 - q) * ((1 / (1 - q)) *
          ((∑ k ∈ Finset.range N,
              (seqB N q r (k + 1) * D k - itemwfC N q w η (k + 1) * γ k) ^ 2) +
            (γ N - seqA N q r N * D N) ^ 2 +
            q * (∑ k ∈ Finset.range N,
              (δ k - seqA N q r (k + 1) * D k - (1 - seqA N q r (k + 1)) * γ k) ^ 2) +
            2 * (∑ k ∈ Finset.range N,
              (1 - seqA N q r (k + 1)) *
                ((γ k - q * δ k) * (D k - γ k) - D (k + 1) * γ (k + 1)))) -
          2 * H * γ 0 * (D 0 - γ 0)) := by
        field_simp

/-! ### Candidate chain construction (Section 5.2, Eqs. (5.2)–(5.4)) -/

/-- Candidate coordinate scales `D_k` (`0 ≤ k ≤ N`) constructed recursively from `D₀`
(Eqs. (5.3)–(5.4)). -/
noncomputable def candD (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ) : ℕ → ℝ
  | 0 => D₀
  | k + 1 =>
    let r := inducedRadius q w η
    let Dk := candD N q w η D₀ k
    let γk := (seqB N q r (k + 1) / itemwfC N q w η (k + 1)) * Dk
    let δk := seqA N q r (k + 1) * Dk + (1 - seqA N q r (k + 1)) * γk
    if k + 1 < N then
      Real.sqrt ((itemwfC N q w η (k + 2) / seqB N q r (k + 2)) *
        (γk - q * δk) * (Dk - γk))
    else
      Real.sqrt (((γk - q * δk) * (Dk - γk)) / seqA N q r N)

/-- Candidate gradient scales `γ_k` (`0 ≤ k ≤ N`) (Eqs. (5.2), (5.4)). -/
noncomputable def candGamma (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ)
    (k : ℕ) : ℝ :=
  let r := inducedRadius q w η
  if k < N then
    (seqB N q r (k + 1) / itemwfC N q w η (k + 1)) * candD N q w η D₀ k
  else
    seqA N q r N * candD N q w η D₀ k

/-- Candidate chain displacements `δ_k` (`0 ≤ k < N`) (Eq. (5.2)). -/
noncomputable def candDelta (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ)
    (k : ℕ) : ℝ :=
  let r := inducedRadius q w η
  seqA N q r (k + 1) * candD N q w η D₀ k +
    (1 - seqA N q r (k + 1)) * candGamma N q w η D₀ k

@[simp]
lemma candD_zero (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ) :
    candD N q w η D₀ 0 = D₀ := rfl

lemma candGamma_of_lt {N k : ℕ} (hk : k < N) (q : ℝ) (w : WeightVector) (η D₀ : ℝ) :
    candGamma N q w η D₀ k =
      (seqB N q (inducedRadius q w η) (k + 1) / itemwfC N q w η (k + 1)) *
        candD N q w η D₀ k := by
  simp [candGamma, hk]

lemma candGamma_terminal (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ) :
    candGamma N q w η D₀ N =
      seqA N q (inducedRadius q w η) N * candD N q w η D₀ N := by
  simp [candGamma]

lemma candD_succ_of_lt {N k : ℕ} (hk : k + 1 < N) (q : ℝ) (w : WeightVector) (η D₀ : ℝ) :
    candD N q w η D₀ (k + 1) =
      Real.sqrt ((itemwfC N q w η (k + 2) / seqB N q (inducedRadius q w η) (k + 2)) *
        (candGamma N q w η D₀ k - q * candDelta N q w η D₀ k) *
        (candD N q w η D₀ k - candGamma N q w η D₀ k)) := by
  have hk' : k < N := by omega
  simp [candD, candDelta, candGamma, hk, hk']

lemma candD_terminal {N : ℕ} (hN : 1 ≤ N) (q : ℝ) (w : WeightVector) (η D₀ : ℝ) :
    candD N q w η D₀ N =
      Real.sqrt (((candGamma N q w η D₀ (N - 1) - q * candDelta N q w η D₀ (N - 1)) *
        (candD N q w η D₀ (N - 1) - candGamma N q w η D₀ (N - 1))) /
        seqA N q (inducedRadius q w η) N) := by
  cases N with
  | zero => omega
  | succ m =>
    have hlt : m < m + 1 := Nat.lt_succ_self m
    simp [candD, candDelta, candGamma, hlt]

/-! ### Lemma 5.3 (`L:candidate-admissible`): Well-definedness and admissibility -/

/-- Key recurrence relation `c_{k+1} γ_k = b_{k+1} D_k` for `0 ≤ k < N`. -/
lemma itemwfC_mul_candGamma {N k : ℕ} (hkN : k < N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} {η D₀ : ℝ} (hη : 0 < η)
    (hord : IsOrderedRadius N q (inducedRadius q w η)) :
    itemwfC N q w η (k + 1) * candGamma N q w η D₀ k =
      seqB N q (inducedRadius q w η) (k + 1) * candD N q w η D₀ k := by
  have hc_ne : itemwfC N q w η (k + 1) ≠ 0 := (itemwfC_pos hq0 hq1 hη hord hkN).ne'
  rw [candGamma_of_lt hkN]
  field_simp

/-- Key recurrence relation `c_{k+1} (γ_k - q δ_k) = b_k D_k` for `0 ≤ k < N`. -/
lemma itemwfC_mul_candGamma_sub_mul_candDelta
    {N k : ℕ} (hkN : k < N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} {η D₀ : ℝ} (hη : 0 < η)
    (hord : IsOrderedRadius N q (inducedRadius q w η)) :
    itemwfC N q w η (k + 1) * (candGamma N q w η D₀ k - q * candDelta N q w η D₀ k) =
      extSeqB N q w η k * candD N q w η D₀ k := by
  have hcg := itemwfC_mul_candGamma (D₀ := D₀) hkN hq0 hq1 hη hord
  have hstep := extSeqB_step hkN q w η
  unfold candDelta
  unfold seqD at hstep
  linear_combination (1 - q + q * seqA N q (inducedRadius q w η) (k + 1)) * hcg -
    candD N q w η D₀ k * hstep

/-- Positivity of `extSeqB k` for every `0 ≤ k < N` under `H_w(η) ≥ 0`. -/
lemma extSeqB_pos {N k : ℕ} (hN : 1 ≤ N) (hkN : k < N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} (hw : w.IsSimplex) {η : ℝ} (hη : 0 < η)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (hH : 0 ≤ matchingResidual N q w η) :
    0 < extSeqB N q w η k := by
  cases k with
  | zero => exact boundaryB_pos hN hq0 hq1 hw hη hord hH
  | succ m => exact hord.seqB_pos hq0 hq1 (by omega) hkN.le

/-- **Lemma 5.3(i), positivity of scales**: `0 < candD k` for every `0 ≤ k ≤ N`. -/
lemma candD_pos {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} (hw : w.IsSimplex) {η D₀ : ℝ} (hη : 0 < η) (hD0 : 0 < D₀)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (hH : 0 ≤ matchingResidual N q w η) :
    ∀ k : ℕ, k ≤ N → 0 < candD N q w η D₀ k := by
  intro k hkN
  induction k with
  | zero => exact hD0
  | succ m ih =>
    have hmN : m < N := by omega
    have hDm : 0 < candD N q w η D₀ m := ih (by omega)
    have hb_pos : 0 < seqB N q (inducedRadius q w η) (m + 1) :=
      hord.seqB_pos hq0 hq1 (by omega) hmN
    have hc_pos : 0 < itemwfC N q w η (m + 1) := itemwfC_pos hq0 hq1 hη hord hmN
    have hbc_lt : seqB N q (inducedRadius q w η) (m + 1) < itemwfC N q w η (m + 1) :=
      seqB_lt_itemwfC hq0 hq1 hη hord hmN
    have hγm_lt : candGamma N q w η D₀ m < candD N q w η D₀ m := by
      rw [candGamma_of_lt hmN]
      have hrat : seqB N q (inducedRadius q w η) (m + 1) / itemwfC N q w η (m + 1) < 1 :=
        (div_lt_one hc_pos).mpr hbc_lt
      nlinarith
    have hbm_pos : 0 < extSeqB N q w η m := extSeqB_pos hN hmN hq0 hq1 hw hη hord hH
    have hsub_pos : 0 < candGamma N q w η D₀ m - q * candDelta N q w η D₀ m := by
      have hrel := itemwfC_mul_candGamma_sub_mul_candDelta (D₀ := D₀) hmN hq0 hq1 hη hord
      have hprod_pos : 0 < extSeqB N q w η m * candD N q w η D₀ m := mul_pos hbm_pos hDm
      nlinarith
    have hdiff_pos : 0 < candD N q w η D₀ m - candGamma N q w η D₀ m := sub_pos.mpr hγm_lt
    by_cases hlt : m + 1 < N
    · rw [candD_succ_of_lt hlt]
      have hb2_pos : 0 < seqB N q (inducedRadius q w η) (m + 2) :=
        hord.seqB_pos hq0 hq1 (by omega) hlt
      have hc2_pos : 0 < itemwfC N q w η (m + 2) := itemwfC_pos hq0 hq1 hη hord hlt
      exact Real.sqrt_pos.mpr (mul_pos (mul_pos (div_pos hc2_pos hb2_pos) hsub_pos) hdiff_pos)
    · have hmEq : m + 1 = N := by omega
      rw [hmEq, candD_terminal hN]
      have hmSub : N - 1 = m := by omega
      rw [hmSub]
      have haN_pos : 0 < seqA N q (inducedRadius q w η) N := hord.seqA_terminal_pos
      exact Real.sqrt_pos.mpr (div_pos (mul_pos hsub_pos hdiff_pos) haN_pos)

/-- **Lemma 5.3(i), sign conditions (Eq. (3.11))**:
- `0 < D_k` for `0 ≤ k ≤ N`,
- `0 < γ_k < δ_k < D_k` and `0 < γ_k - q δ_k` for `0 ≤ k < N`,
- `0 < γ_N < D_N`. -/
lemma cand_signs {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} (hw : w.IsSimplex) {η D₀ : ℝ} (hη : 0 < η) (hD0 : 0 < D₀)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (hH : 0 ≤ matchingResidual N q w η) :
    (∀ k, k ≤ N → 0 < candD N q w η D₀ k) ∧
    (∀ k, k < N →
      0 < candGamma N q w η D₀ k ∧
      candGamma N q w η D₀ k < candDelta N q w η D₀ k ∧
      candDelta N q w η D₀ k < candD N q w η D₀ k ∧
      0 < candGamma N q w η D₀ k - q * candDelta N q w η D₀ k) ∧
    (0 < candGamma N q w η D₀ N ∧ candGamma N q w η D₀ N < candD N q w η D₀ N) := by
  have hDpos := candD_pos hN hq0 hq1 hw hη hD0 hord hH
  refine ⟨hDpos, fun k hkN ↦ ?_, ?_⟩
  · have hDk : 0 < candD N q w η D₀ k := hDpos k (by omega)
    have hb_pos : 0 < seqB N q (inducedRadius q w η) (k + 1) :=
      hord.seqB_pos hq0 hq1 (by omega) hkN
    have hc_pos : 0 < itemwfC N q w η (k + 1) := itemwfC_pos hq0 hq1 hη hord hkN
    have hbc_lt : seqB N q (inducedRadius q w η) (k + 1) < itemwfC N q w η (k + 1) :=
      seqB_lt_itemwfC hq0 hq1 hη hord hkN
    have hγ_pos : 0 < candGamma N q w η D₀ k := by
      rw [candGamma_of_lt hkN]
      exact mul_pos (div_pos hb_pos hc_pos) hDk
    have hγ_lt : candGamma N q w η D₀ k < candD N q w η D₀ k := by
      rw [candGamma_of_lt hkN]
      have hrat : seqB N q (inducedRadius q w η) (k + 1) / itemwfC N q w η (k + 1) < 1 :=
        (div_lt_one hc_pos).mpr hbc_lt
      nlinarith
    have ha_pos : 0 < seqA N q (inducedRadius q w η) (k + 1) :=
      hord.seqA_pos (by omega) hkN
    have ha_lt : seqA N q (inducedRadius q w η) (k + 1) < 1 :=
      hord.seqA_lt_one (by omega) hkN
    have hγ_lt_δ : candGamma N q w η D₀ k < candDelta N q w η D₀ k := by
      unfold candDelta
      nlinarith
    have hδ_lt_D : candDelta N q w η D₀ k < candD N q w η D₀ k := by
      unfold candDelta
      nlinarith
    have hsub_pos : 0 < candGamma N q w η D₀ k - q * candDelta N q w η D₀ k := by
      have hrel := itemwfC_mul_candGamma_sub_mul_candDelta (D₀ := D₀) hkN hq0 hq1 hη hord
      have hbk : 0 < extSeqB N q w η k := extSeqB_pos hN hkN hq0 hq1 hw hη hord hH
      have hprod : 0 < extSeqB N q w η k * candD N q w η D₀ k := mul_pos hbk hDk
      nlinarith
    exact ⟨hγ_pos, hγ_lt_δ, hδ_lt_D, hsub_pos⟩
  · have hDN : 0 < candD N q w η D₀ N := hDpos N le_rfl
    have haN_pos : 0 < seqA N q (inducedRadius q w η) N := hord.seqA_terminal_pos
    have haN_lt : seqA N q (inducedRadius q w η) N < 1 := by
      rw [seqA_terminal]
      exact hord.r_lt_one
    rw [candGamma_terminal]
    exact ⟨mul_pos haN_pos hDN, by nlinarith⟩

/-- **Lemma 5.3(i), exact chain equality (Eq. (5.5))**:
`D_{k+1} γ_{k+1} = (γ_k - q δ_k) (D_k - γ_k)` for every `0 ≤ k < N`. -/
lemma cand_chain_eq {N k : ℕ} (hN : 1 ≤ N) (hkN : k < N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} (hw : w.IsSimplex) {η D₀ : ℝ} (hη : 0 < η) (hD0 : 0 < D₀)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (hH : 0 ≤ matchingResidual N q w η) :
    candD N q w η D₀ (k + 1) * candGamma N q w η D₀ (k + 1) =
      (candGamma N q w η D₀ k - q * candDelta N q w η D₀ k) *
        (candD N q w η D₀ k - candGamma N q w η D₀ k) := by
  have hs := (cand_signs hN hq0 hq1 hw hη hD0 hord hH).2.1 k hkN
  have hprod_nn : 0 ≤ (candGamma N q w η D₀ k - q * candDelta N q w η D₀ k) *
      (candD N q w η D₀ k - candGamma N q w η D₀ k) :=
    mul_nonneg hs.2.2.2.le (by linarith [hs.2.1, hs.2.2.1])
  by_cases hlt : k + 1 < N
  · rw [candGamma_of_lt hlt]
    have hb2_pos : 0 < seqB N q (inducedRadius q w η) (k + 2) :=
      hord.seqB_pos hq0 hq1 (by omega) hlt
    have hc2_pos : 0 < itemwfC N q w η (k + 2) := itemwfC_pos hq0 hq1 hη hord hlt
    have hsq : candD N q w η D₀ (k + 1) ^ 2 =
        (itemwfC N q w η (k + 2) / seqB N q (inducedRadius q w η) (k + 2)) *
          (candGamma N q w η D₀ k - q * candDelta N q w η D₀ k) *
          (candD N q w η D₀ k - candGamma N q w η D₀ k) := by
      rw [candD_succ_of_lt hlt]
      exact Real.sq_sqrt (by
        have hrat : 0 ≤ itemwfC N q w η (k + 2) / seqB N q (inducedRadius q w η) (k + 2) :=
          div_nonneg hc2_pos.le hb2_pos.le
        have : (itemwfC N q w η (k + 2) / seqB N q (inducedRadius q w η) (k + 2)) *
            (candGamma N q w η D₀ k - q * candDelta N q w η D₀ k) *
            (candD N q w η D₀ k - candGamma N q w η D₀ k) =
            (itemwfC N q w η (k + 2) / seqB N q (inducedRadius q w η) (k + 2)) *
              ((candGamma N q w η D₀ k - q * candDelta N q w η D₀ k) *
                (candD N q w η D₀ k - candGamma N q w η D₀ k)) := by ring
        rw [this]
        exact mul_nonneg hrat hprod_nn)
    have hmul : candD N q w η D₀ (k + 1) *
        (seqB N q (inducedRadius q w η) (k + 2) / itemwfC N q w η (k + 2) *
          candD N q w η D₀ (k + 1)) =
        (seqB N q (inducedRadius q w η) (k + 2) / itemwfC N q w η (k + 2)) *
          candD N q w η D₀ (k + 1) ^ 2 := by ring
    rw [hmul, hsq]
    have hb2_ne : seqB N q (inducedRadius q w η) (k + 2) ≠ 0 := hb2_pos.ne'
    have hc2_ne : itemwfC N q w η (k + 2) ≠ 0 := hc2_pos.ne'
    field_simp
  · have hkEq : k + 1 = N := by omega
    rw [hkEq, candGamma_terminal]
    have haN_pos : 0 < seqA N q (inducedRadius q w η) N := hord.seqA_terminal_pos
    have hsq : candD N q w η D₀ N ^ 2 =
        ((candGamma N q w η D₀ k - q * candDelta N q w η D₀ k) *
          (candD N q w η D₀ k - candGamma N q w η D₀ k)) /
          seqA N q (inducedRadius q w η) N := by
      rw [candD_terminal hN]
      have hkSub : N - 1 = k := by omega
      rw [hkSub]
      exact Real.sq_sqrt (div_nonneg hprod_nn haN_pos.le)
    have hmul :
        candD N q w η D₀ N * (seqA N q (inducedRadius q w η) N * candD N q w η D₀ N) =
        seqA N q (inducedRadius q w η) N * candD N q w η D₀ N ^ 2 := by ring
    rw [hmul, hsq]
    field_simp [haN_pos.ne']

/-- Nonnegative boundary ratio `λ := (r^2 - q a_0) / b_0` (Section 5.2, Lemma 5.3(ii)). -/
noncomputable def boundaryLambda (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ) : ℝ :=
  (inducedRadiusSq q w η - q * boundaryA N q w η) / boundaryB N q w η

lemma boundaryLambda_nonneg {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} (hw : w.IsSimplex) {η : ℝ} (hη : 0 < η)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (hH : 0 ≤ matchingResidual N q w η) :
    0 ≤ boundaryLambda N q w η := by
  unfold boundaryLambda
  rw [inducedRadiusSq_sub_mul_boundaryA hN hq1 hη.le hord]
  have hb0 : 0 < boundaryB N q w η := boundaryB_pos hN hq0 hq1 hw hη hord hH
  have hqBar : 0 < 1 - q := sub_pos.mpr hq1
  have hnum : 0 ≤ (1 - q) * (η * w.x + q * matchingResidual N q w η) :=
    mul_nonneg hqBar.le (add_nonneg (mul_nonneg hη.le hw.1) (mul_nonneg hq0 hH))
  exact div_nonneg hnum hb0.le

/-- Coupled recurrence `b_k π_{k+1} = b_{k+1} π_k - q c_{k+1}` for `0 ≤ k < N`. -/
lemma cand_piSeq_coupled {N k : ℕ} (hN : 1 ≤ N) (hkN : k < N) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) {w : WeightVector} (hw : w.IsSimplex) {η D₀ : ℝ} (hη : 0 < η) (hD0 : 0 < D₀)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (hH : 0 ≤ matchingResidual N q w η) :
    extSeqB N q w η k *
      piSeq q (candD N q w η D₀) (candGamma N q w η D₀) (candDelta N q w η D₀) (k + 1) =
    seqB N q (inducedRadius q w η) (k + 1) *
      piSeq q (candD N q w η D₀) (candGamma N q w η D₀) (candDelta N q w η D₀) k -
    q * itemwfC N q w η (k + 1) := by
  set D := candD N q w η D₀
  set γ := candGamma N q w η D₀
  set δ := candDelta N q w η D₀
  have hsigns := cand_signs hN hq0 hq1 hw hη hD0 hord hH
  have hDk_ne : D k ≠ 0 := (hsigns.1 k (by omega)).ne'
  have hden_ne : γ k - q * δ k ≠ 0 := (hsigns.2.1 k hkN).2.2.2.ne'
  have hc_ne : itemwfC N q w η (k + 1) ≠ 0 := (itemwfC_pos hq0 hq1 hη hord hkN).ne'
  have hcg := itemwfC_mul_candGamma (D₀ := D₀) hkN hq0 hq1 hη hord
  have hcb := itemwfC_mul_candGamma_sub_mul_candDelta (D₀ := D₀) hkN hq0 hq1 hη hord
  rw [piSeq_succ]
  apply mul_left_cancel₀ hDk_ne
  have h1 :
      D k * (extSeqB N q w η k * ((piSeq q D γ δ k * γ k - q * D k) / (γ k - q * δ k))) =
      (extSeqB N q w η k * D k) * ((piSeq q D γ δ k * γ k - q * D k) / (γ k - q * δ k)) := by
    ring
  rw [h1, ← hcb]
  have h2 : itemwfC N q w η (k + 1) * (γ k - q * δ k) *
      ((piSeq q D γ δ k * γ k - q * D k) / (γ k - q * δ k)) =
      piSeq q D γ δ k * (itemwfC N q w η (k + 1) * γ k) -
        q * itemwfC N q w η (k + 1) * D k := by
    field_simp
  rw [h2, hcg]
  ring

/-- **Lemma 5.3(ii), explicit weight formula (Eq. (5.7))**:
`π_k = (q a_k + λ b_k) / r^2` for every `0 ≤ k < N`. -/
lemma cand_piSeq_eq {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} (hw : w.IsSimplex) {η D₀ : ℝ} (hη : 0 < η) (hD0 : 0 < D₀)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (hH : 0 ≤ matchingResidual N q w η) :
    ∀ k : ℕ, k < N →
      piSeq q (candD N q w η D₀) (candGamma N q w η D₀) (candDelta N q w η D₀) k =
        (q * extSeqA N q w η k + boundaryLambda N q w η * extSeqB N q w η k) /
          inducedRadiusSq q w η := by
  set D := candD N q w η D₀
  set γ := candGamma N q w η D₀
  set δ := candDelta N q w η D₀
  set r2 := inducedRadiusSq q w η
  have hr2_pos : 0 < r2 := inducedRadiusSq_pos_of_isOrderedRadius hord
  have hr2_ne : r2 ≠ 0 := hr2_pos.ne'
  intro k hkN
  induction k with
  | zero =>
    rw [piSeq_zero, extSeqA_zero, extSeqB_zero, eq_div_iff hr2_ne]
    unfold boundaryLambda
    have hb0_ne : boundaryB N q w η ≠ 0 := (boundaryB_pos hN hq0 hq1 hw hη hord hH).ne'
    dsimp only [r2]
    field_simp
    ring
  | succ m ih =>
    have hmN : m < N := by omega
    have hih := ih hmN
    have hbm_ne : extSeqB N q w η m ≠ 0 := (extSeqB_pos hN hmN hq0 hq1 hw hη hord hH).ne'
    have hcoup := cand_piSeq_coupled (D₀ := D₀) hN hmN hq0 hq1 hw hη hD0 hord hH
    have hcross := extSeq_cross_identity hmN hq1.le hord
    have hkey :
        extSeqB N q w η m *
          (r2 * piSeq q D γ δ (m + 1) - q * seqA N q (inducedRadius q w η) (m + 1)) =
        seqB N q (inducedRadius q w η) (m + 1) *
          (r2 * piSeq q D γ δ m - q * extSeqA N q w η m) := by
      dsimp only [r2, D, γ, δ] at hcoup ⊢
      linear_combination r2 * hcoup + q * hcross
    have hprev : r2 * piSeq q D γ δ m - q * extSeqA N q w η m =
        boundaryLambda N q w η * extSeqB N q w η m := by
      rw [hih]
      field_simp
      ring
    rw [hprev] at hkey
    have hcancel : r2 * piSeq q D γ δ (m + 1) - q * seqA N q (inducedRadius q w η) (m + 1) =
        boundaryLambda N q w η * seqB N q (inducedRadius q w η) (m + 1) := by
      apply mul_left_cancel₀ hbm_ne
      linarith
    rw [extSeqA_succ, extSeqB_succ, eq_div_iff hr2_ne]
    linarith

/-- **Lemma 5.3(ii), positivity of `π_k`**: `0 < π_k` for every `0 ≤ k < N`. -/
lemma cand_piSeq_pos {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} (hw : w.IsSimplex) {η D₀ : ℝ} (hη : 0 < η) (hD0 : 0 < D₀)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (hH : 0 ≤ matchingResidual N q w η) :
    ∀ k : ℕ, k < N →
      0 < piSeq q (candD N q w η D₀) (candGamma N q w η D₀) (candDelta N q w η D₀) k := by
  intro k hkN
  cases k with
  | zero =>
    rw [piSeq_zero]
    exact zero_lt_one
  | succ m =>
    rw [cand_piSeq_eq hN hq0 hq1 hw hη hD0 hord hH (m + 1) hkN, extSeqA_succ, extSeqB_succ]
    have hr2_pos : 0 < inducedRadiusSq q w η := inducedRadiusSq_pos_of_isOrderedRadius hord
    have ha_pos : 0 < seqA N q (inducedRadius q w η) (m + 1) :=
      hord.seqA_pos (by omega) hkN.le
    have hb_pos : 0 < seqB N q (inducedRadius q w η) (m + 1) :=
      hord.seqB_pos hq0 hq1 (by omega) hkN.le
    have hlam_nn : 0 ≤ boundaryLambda N q w η := boundaryLambda_nonneg hN hq0 hq1 hw hη hord hH
    apply div_pos _ hr2_pos
    rcases hq0.eq_or_lt with rfl | hq_pos
    · have hr2_0 : inducedRadiusSq 0 w η = η * w.x := by simp [inducedRadiusSq]
      have hwx_pos : 0 < w.x := by
        rw [hr2_0] at hr2_pos
        nlinarith
      have hb0_pos : 0 < boundaryB N 0 w η := boundaryB_pos hN le_rfl hq1 hw hη hord hH
      have hlam_pos : 0 < boundaryLambda N 0 w η := by
        unfold boundaryLambda
        rw [inducedRadiusSq_sub_mul_boundaryA hN hq1 hη.le hord]
        simp only [sub_zero, one_mul, zero_mul, add_zero]
        exact div_pos (mul_pos hη hwx_pos) hb0_pos
      have : 0 < boundaryLambda N 0 w η * seqB N 0 (inducedRadius 0 w η) (m + 1) :=
        mul_pos hlam_pos hb_pos
      linarith
    · have h1 : 0 < q * seqA N q (inducedRadius q w η) (m + 1) := mul_pos hq_pos ha_pos
      have h2 : 0 ≤ boundaryLambda N q w η * seqB N q (inducedRadius q w η) (m + 1) :=
        mul_nonneg hlam_nn hb_pos.le
      linarith

/-- **Lemma 5.3(ii), monotonicity of `π_k` (Eq. (3.14))**:
`π_k ≤ 1` for `0 ≤ k < N` and `π_{k+1} ≤ π_k` for `0 ≤ k < N - 1`. -/
lemma cand_piSeq_le_one_and_antitone {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) {w : WeightVector} (hw : w.IsSimplex) {η D₀ : ℝ} (hη : 0 < η) (hD0 : 0 < D₀)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (hH : 0 ≤ matchingResidual N q w η) :
    (∀ k, k < N →
      piSeq q (candD N q w η D₀) (candGamma N q w η D₀) (candDelta N q w η D₀) k ≤ 1) ∧
    (∀ k, k + 1 < N →
      piSeq q (candD N q w η D₀) (candGamma N q w η D₀) (candDelta N q w η D₀) (k + 1) ≤
        piSeq q (candD N q w η D₀) (candGamma N q w η D₀) (candDelta N q w η D₀) k) := by
  set D := candD N q w η D₀
  set γ := candGamma N q w η D₀
  set δ := candDelta N q w η D₀
  have hsigns := cand_signs hN hq0 hq1 hw hη hD0 hord hH
  have hstep : ∀ k, k < N → piSeq q D γ δ k ≤ 1 →
      piSeq q D γ δ (k + 1) ≤ piSeq q D γ δ k := by
    intro k hkN hle1
    have hsk := hsigns.2.1 k hkN
    have hden_pos : 0 < γ k - q * δ k := hsk.2.2.2
    have hdiff : piSeq q D γ δ (k + 1) - piSeq q D γ δ k =
        q * (piSeq q D γ δ k * δ k - D k) / (γ k - q * δ k) := by
      rw [piSeq_succ]
      field_simp [hden_pos.ne']
      ring
    have hδ_pos : 0 < δ k := hsk.1.trans hsk.2.1
    have hnum_le : piSeq q D γ δ k * δ k - D k ≤ 0 := by
      have h1 : piSeq q D γ δ k * δ k ≤ 1 * δ k := mul_le_mul_of_nonneg_right hle1 hδ_pos.le
      linarith [hsk.2.2.1]
    have hfrac_le : q * (piSeq q D γ δ k * δ k - D k) / (γ k - q * δ k) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq0 hnum_le) hden_pos.le
    linarith
  have hle1 : ∀ k, k < N → piSeq q D γ δ k ≤ 1 := by
    intro k hkN
    induction k with
    | zero => rw [piSeq_zero]
    | succ m ih => exact (hstep m (by omega) (ih (by omega))).trans (ih (by omega))
  exact ⟨hle1, fun k hk ↦ hstep k (by omega) (hle1 k (by omega))⟩

/-- **Lemma 5.3(ii), terminal admissibility (Eq. (3.15))**:
`(π_{N-1} γ_{N-1} - q D_{N-1}) (D_{N-1} - γ_{N-1}) ≥ q D_N^2`. -/
lemma cand_terminal_admissible {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} (hw : w.IsSimplex) {η D₀ : ℝ} (hη : 0 < η) (hD0 : 0 < D₀)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (hH : 0 ≤ matchingResidual N q w η) :
    q * candD N q w η D₀ N ^ 2 ≤
      (piSeq q (candD N q w η D₀) (candGamma N q w η D₀) (candDelta N q w η D₀) (N - 1) *
          candGamma N q w η D₀ (N - 1) - q * candD N q w η D₀ (N - 1)) *
        (candD N q w η D₀ (N - 1) - candGamma N q w η D₀ (N - 1)) := by
  set D := candD N q w η D₀
  set γ := candGamma N q w η D₀
  set δ := candDelta N q w η D₀
  set r := inducedRadius q w η
  set r2 := inducedRadiusSq q w η
  set lam := boundaryLambda N q w η
  have hkN : N - 1 < N := by omega
  have hk_succ : N - 1 + 1 = N := by omega
  have hsigns := cand_signs hN hq0 hq1 hw hη hD0 hord hH
  have hden_pos : 0 < γ (N - 1) - q * δ (N - 1) := (hsigns.2.1 (N - 1) hkN).2.2.2
  have hden_ne : γ (N - 1) - q * δ (N - 1) ≠ 0 := hden_pos.ne'
  have hb_prev_pos : 0 < extSeqB N q w η (N - 1) := extSeqB_pos hN hkN hq0 hq1 hw hη hord hH
  have hb_prev_ne : extSeqB N q w η (N - 1) ≠ 0 := hb_prev_pos.ne'
  have hr2_pos : 0 < r2 := inducedRadiusSq_pos_of_isOrderedRadius hord
  have hr2_ne : r2 ≠ 0 := hr2_pos.ne'
  have hr2_eq : r ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
  have hratio :
      (piSeq q D γ δ (N - 1) * γ (N - 1) - q * D (N - 1)) / (γ (N - 1) - q * δ (N - 1)) =
        (q * seqA N q r N + lam * seqB N q r N) / r2 := by
    have hcoup := cand_piSeq_coupled (D₀ := D₀) hN hkN hq0 hq1 hw hη hD0 hord hH
    have hpi := cand_piSeq_eq (D₀ := D₀) hN hq0 hq1 hw hη hD0 hord hH (N - 1) hkN
    have hcross := extSeq_cross_identity hkN hq1.le hord
    rw [hk_succ] at hcoup hcross
    have hpi_next :
        (piSeq q D γ δ (N - 1) * γ (N - 1) - q * D (N - 1)) / (γ (N - 1) - q * δ (N - 1)) =
          piSeq q D γ δ N := by
      rw [← hk_succ]
      rfl
    rw [hpi_next]
    have heq1 : extSeqB N q w η (N - 1) * piSeq q D γ δ N =
        seqB N q r N * ((q * extSeqA N q w η (N - 1) + lam * extSeqB N q w η (N - 1)) / r2) -
          q * itemwfC N q w η N := by
      dsimp only [D, γ, δ, r, r2, lam] at hcoup hpi ⊢
      rw [← hpi]
      exact hcoup
    have heq2 : extSeqB N q w η (N - 1) *
        (r2 * piSeq q D γ δ N - (q * seqA N q r N + lam * seqB N q r N)) = 0 := by
      have hmul : r2 * (extSeqB N q w η (N - 1) * piSeq q D γ δ N) =
          seqB N q r N * (q * extSeqA N q w η (N - 1) + lam * extSeqB N q w η (N - 1)) -
            q * r2 * itemwfC N q w η N := by
        rw [heq1]
        field_simp
      dsimp only [r, r2] at hcross hmul ⊢
      linear_combination hmul + q * hcross
    have hzero : r2 * piSeq q D γ δ N - (q * seqA N q r N + lam * seqB N q r N) = 0 :=
      (mul_eq_zero.mp heq2).resolve_left hb_prev_ne
    rw [eq_div_iff hr2_ne]
    linarith
  have hchain : (γ (N - 1) - q * δ (N - 1)) * (D (N - 1) - γ (N - 1)) =
      seqA N q r N * D N ^ 2 := by
    have hc := cand_chain_eq (D₀ := D₀) hN hkN hq0 hq1 hw hη hD0 hord hH
    rw [hk_succ, candGamma_terminal] at hc
    dsimp only [D, γ, δ, r] at hc ⊢
    linarith
  have hdiff_eq :
      (piSeq q D γ δ (N - 1) * γ (N - 1) - q * D (N - 1)) * (D (N - 1) - γ (N - 1)) -
        q * D N ^ 2 =
      Real.sqrt (1 - q) * lam * D N ^ 2 := by
    have h1 : (piSeq q D γ δ (N - 1) * γ (N - 1) - q * D (N - 1)) * (D (N - 1) - γ (N - 1)) =
        ((q * seqA N q r N + lam * seqB N q r N) / r2) * (seqA N q r N * D N ^ 2) := by
      rw [← hchain, ← hratio]
      field_simp
    rw [h1, seqA_terminal, seqB_terminal]
    field_simp
    linear_combination q * D N ^ 2 * hr2_eq + Real.sqrt (1 - q) * lam * D N ^ 2 * hr2_eq
  have hlam_nn : 0 ≤ lam := boundaryLambda_nonneg hN hq0 hq1 hw hη hord hH
  have hrhs_nn : 0 ≤ Real.sqrt (1 - q) * lam * D N ^ 2 :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hlam_nn) (sq_nonneg _)
  linarith

/-! ### Certificate identity (Eq. (5.6)) and quadratic homogeneity in `D₀` -/

/-- **Theorem 5.4, Eq. (5.6)**: Exact evaluation of the candidate chain certificate value:
`Φ = η (w_x B_x + w_f B_f + w_g B_g) + 2 H_w(η) γ_0 (D_0 - γ_0)`. -/
theorem cand_certificate_identity
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {w : WeightVector} (hw : w.IsSimplex) {η D₀ : ℝ} (hη : 0 < η) (hD0 : 0 < D₀)
    (hord : IsOrderedRadius N q (inducedRadius q w η))
    (hH : 0 ≤ matchingResidual N q w η) :
    let D := candD N q w η D₀
    let γ := candGamma N q w η D₀
    let δ := candDelta N q w η D₀
    Phi N q D γ δ =
      η * (w.x * Bx N D + w.f * Bf N q D γ + w.g * Bg γ) +
        2 * matchingResidual N q w η * γ 0 * (D 0 - γ 0) := by
  dsimp only
  set D := candD N q w η D₀
  set γ := candGamma N q w η D₀
  set δ := candDelta N q w η D₀
  set r := inducedRadius q w η
  have hdecomp := certificate_decomposition hN hq1 hw hη.le hord D γ δ
  dsimp only at hdecomp
  have hsum1 : ∑ k ∈ Finset.range N,
      (seqB N q r (k + 1) * D k - itemwfC N q w η (k + 1) * γ k) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have hcg := itemwfC_mul_candGamma (D₀ := D₀) hkN hq0 hq1 hη hord
    dsimp only [D, γ, r]
    rw [hcg, sub_self, zero_pow two_ne_zero]
  have hterm : (γ N - seqA N q r N * D N) ^ 2 = 0 := by
    dsimp only [D, γ, r]
    rw [candGamma_terminal, sub_self, zero_pow two_ne_zero]
  have hsum2 : ∑ k ∈ Finset.range N,
      (δ k - seqA N q r (k + 1) * D k - (1 - seqA N q r (k + 1)) * γ k) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp only [D, γ, δ, r]
    unfold candDelta
    ring_nf
  have hsum3 : ∑ k ∈ Finset.range N,
      (1 - seqA N q r (k + 1)) *
        ((γ k - q * δ k) * (D k - γ k) - D (k + 1) * γ (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have hc := cand_chain_eq (D₀ := D₀) hN hkN hq0 hq1 hw hη hD0 hord hH
    dsimp only [D, γ, δ]
    rw [hc, sub_self, mul_zero]
  dsimp only [r] at hsum1 hterm hsum2 hsum3
  rw [hsum1, hterm, hsum2, hsum3] at hdecomp
  linarith

/-- Positive homogeneity of `candD` in the initial scale `D₀` (for `t ≥ 0`). -/
lemma candD_scale (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ k : ℕ, candD N q w η (t * D₀) k = t * candD N q w η D₀ k := by
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [candD, ih]
    set r := inducedRadius q w η
    set Dm := candD N q w η D₀ m
    set γm := seqB N q r (m + 1) / itemwfC N q w η (m + 1) * Dm
    set δm := seqA N q r (m + 1) * Dm + (1 - seqA N q r (m + 1)) * γm
    have hγ : seqB N q r (m + 1) / itemwfC N q w η (m + 1) * (t * Dm) = t * γm := by
      dsimp only [γm]; ring
    have hδ : seqA N q r (m + 1) * (t * Dm) +
        (1 - seqA N q r (m + 1)) * (t * γm) = t * δm := by
      dsimp only [δm]; ring
    by_cases hlt : m + 1 < N
    · simp only [hlt, ↓reduceIte]
      have hfactor : itemwfC N q w η (m + 2) / seqB N q r (m + 2) *
          (seqB N q r (m + 1) / itemwfC N q w η (m + 1) * (t * Dm) -
            q * (seqA N q r (m + 1) * (t * Dm) + (1 - seqA N q r (m + 1)) *
              (seqB N q r (m + 1) / itemwfC N q w η (m + 1) * (t * Dm)))) *
          (t * Dm - seqB N q r (m + 1) / itemwfC N q w η (m + 1) * (t * Dm)) =
          t ^ 2 * (itemwfC N q w η (m + 2) / seqB N q r (m + 2) *
            (γm - q * δm) * (Dm - γm)) := by
        rw [hγ, hδ]; ring
      rw [hfactor, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
    · simp only [hlt, ↓reduceIte]
      have hfactor : (seqB N q r (m + 1) / itemwfC N q w η (m + 1) * (t * Dm) -
            q * (seqA N q r (m + 1) * (t * Dm) + (1 - seqA N q r (m + 1)) *
              (seqB N q r (m + 1) / itemwfC N q w η (m + 1) * (t * Dm)))) *
          (t * Dm - seqB N q r (m + 1) / itemwfC N q w η (m + 1) * (t * Dm)) /
            seqA N q r N =
          t ^ 2 * (((γm - q * δm) * (Dm - γm)) / seqA N q r N) := by
        rw [hγ, hδ]; ring
      rw [hfactor, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

/-- Positive homogeneity of `candGamma` in `D₀` (for `t ≥ 0`). -/
lemma candGamma_scale (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    candGamma N q w η (t * D₀) k = t * candGamma N q w η D₀ k := by
  unfold candGamma
  split_ifs <;> rw [candD_scale N q w η D₀ ht] <;> ring

/-- Positive homogeneity of `candDelta` in `D₀` (for `t ≥ 0`). -/
lemma candDelta_scale (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    candDelta N q w η (t * D₀) k = t * candDelta N q w η D₀ k := by
  unfold candDelta
  rw [candD_scale N q w η D₀ ht, candGamma_scale N q w η D₀ ht]
  ring

/-- Quadratic homogeneity of `Phi` under uniform scaling of `(D, γ, δ)`. -/
lemma Phi_scale (N : ℕ) (q : ℝ) (D γ δ : ℕ → ℝ) (t : ℝ) :
    Phi N q (fun k ↦ t * D k) (fun k ↦ t * γ k) (fun k ↦ t * δ k) =
      t ^ 2 * Phi N q D γ δ := by
  unfold Phi
  have hsum : ∑ l ∈ Finset.range N, (t * D l - t * δ l) ^ 2 =
      t ^ 2 * ∑ l ∈ Finset.range N, (D l - δ l) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]
  ring

/-- Quadratic homogeneity of `Bx` under uniform scaling of `D`. -/
lemma Bx_scale (N : ℕ) (D : ℕ → ℝ) (t : ℝ) :
    Bx N (fun k ↦ t * D k) = t ^ 2 * Bx N D := by
  unfold Bx
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Quadratic homogeneity of `Bf` under uniform scaling of `(D, γ)`. -/
lemma Bf_scale (N : ℕ) (q : ℝ) (D γ : ℕ → ℝ) (t : ℝ) :
    Bf N q (fun k ↦ t * D k) (fun k ↦ t * γ k) = t ^ 2 * Bf N q D γ := by
  unfold Bf
  have hsum : ∑ l ∈ Finset.Ico 1 (N + 1), (t * D l) ^ 2 =
      t ^ 2 * ∑ l ∈ Finset.Ico 1 (N + 1), D l ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]
  ring

/-- Quadratic homogeneity of `Bg` under uniform scaling of `γ`. -/
lemma Bg_scale (γ : ℕ → ℝ) (t : ℝ) :
    Bg (fun k ↦ t * γ k) = t ^ 2 * Bg γ := by
  unfold Bg
  ring

/-- Quadratic homogeneity of the candidate chain's `Phi` in `D₀` (for `t ≥ 0`). -/
lemma cand_Phi_scale (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    Phi N q (candD N q w η (t * D₀)) (candGamma N q w η (t * D₀))
        (candDelta N q w η (t * D₀)) =
      t ^ 2 * Phi N q (candD N q w η D₀) (candGamma N q w η D₀)
        (candDelta N q w η D₀) := by
  have hD : candD N q w η (t * D₀) = fun k ↦ t * candD N q w η D₀ k :=
    funext (candD_scale N q w η D₀ ht)
  have hγ : candGamma N q w η (t * D₀) = fun k ↦ t * candGamma N q w η D₀ k :=
    funext (candGamma_scale N q w η D₀ ht)
  have hδ : candDelta N q w η (t * D₀) = fun k ↦ t * candDelta N q w η D₀ k :=
    funext (candDelta_scale N q w η D₀ ht)
  rw [hD, hγ, hδ, Phi_scale]

/-- Quadratic homogeneity of the candidate chain's `Bx` in `D₀` (for `t ≥ 0`). -/
lemma cand_Bx_scale (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    Bx N (candD N q w η (t * D₀)) = t ^ 2 * Bx N (candD N q w η D₀) := by
  have hD : candD N q w η (t * D₀) = fun k ↦ t * candD N q w η D₀ k :=
    funext (candD_scale N q w η D₀ ht)
  rw [hD, Bx_scale]

/-- Quadratic homogeneity of the candidate chain's `Bf` in `D₀` (for `t ≥ 0`). -/
lemma cand_Bf_scale (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    Bf N q (candD N q w η (t * D₀)) (candGamma N q w η (t * D₀)) =
      t ^ 2 * Bf N q (candD N q w η D₀) (candGamma N q w η D₀) := by
  have hD : candD N q w η (t * D₀) = fun k ↦ t * candD N q w η D₀ k :=
    funext (candD_scale N q w η D₀ ht)
  have hγ : candGamma N q w η (t * D₀) = fun k ↦ t * candGamma N q w η D₀ k :=
    funext (candGamma_scale N q w η D₀ ht)
  rw [hD, hγ, Bf_scale]

/-- Quadratic homogeneity of the candidate chain's `Bg` in `D₀` (for `t ≥ 0`). -/
lemma cand_Bg_scale (N : ℕ) (q : ℝ) (w : WeightVector) (η D₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    Bg (candGamma N q w η (t * D₀)) = t ^ 2 * Bg (candGamma N q w η D₀) := by
  have hγ : candGamma N q w η (t * D₀) = fun k ↦ t * candGamma N q w η D₀ k :=
    funext (candGamma_scale N q w η D₀ ht)
  rw [hγ, Bg_scale]

end WeightedOracleComplexity.Proofs.CandidateChain
