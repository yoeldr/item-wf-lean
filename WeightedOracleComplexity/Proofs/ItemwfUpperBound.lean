module

public import WeightedOracleComplexity.Proofs.Basic
public import WeightedOracleComplexity.Proofs.ConvexAnalysis
public import WeightedOracleComplexity.Proofs.RecurrenceProps

/-!
# Proof of Theorem 6.5 (`T:itemw-performance`): ITEM-wf Upper Bound

This module contains the potential-function analysis of Section 6 of
[arXiv:2609.33360](https://arxiv.org/abs/2609.33360) (Definition 6.1, Lemmas 6.2–6.4, and
Theorem 6.5), together with its consequence for `worstCaseRisk` on `weightedClass`:

* **Lemma 6.2 (`L:three-point`)**: `interpSlack_three_point` (Eq. (6.2a)/(E:itemw-delta-identity)).
* **Scaled states & potential (Eqs. (6.3)–(6.5))**: `itemwfQueryPt`, `itemwfScaledX`,
  `itemwfScaledY`, `itemwfPotential`.
* **Lemma 6.3 (`L:itemw-decrease`)**: `itemwfPotential_sub_succ` and `itemwfPotential_succ_le`
  (Eq. (6.6)).
* **Lemma 6.4 (`L:itemw-boundaries`)**: `itemwf_initial_boundary` (Eq. (6.7)) and
  `itemwf_terminal_boundary` (Eq. (6.8)).
* **Theorem 6.5 (`T:itemw-performance`)**: `itemwf_upper_bound` and `itemwf_worstCaseRisk_le`.
-/

@[expose] public section

open scoped Gradient

namespace WeightedOracleComplexity.Proofs

/-! ### Auxiliary interpolation-slack identities and Lemma 6.2 (`L:three-point`) -/

section ThreePoint

variable {d : ℕ}

/-- The interpolation slack vanishes on the diagonal: `Δ(x, x) = 0`. -/
@[simp]
lemma interpSlack_self (μ L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    interpSlack μ L f x x = 0 := by
  simp [interpSlack]

/-- **Lemma 6.2 (`L:three-point`)**, Eq. `(E:itemw-delta-identity)`:
`(1 / q̄) ⟪x^+ - x_*, ∇ f(z) - μ (z - x_*)⟫ = Δ(x, x_*) - Δ(x, z) + Δ(x_*, z)`. -/
lemma interpSlack_three_point
    {μ L : ℝ} (hL : 0 < L) (hμL : μ < L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinimizer f xStar)
    (x z : EuclideanSpace ℝ (Fin d)) :
    (1 / (1 - μ / L)) * inner ℝ (gradStep L f x - xStar) (∇ f z - μ • (z - xStar)) =
      interpSlack μ L f x xStar - interpSlack μ L f x z + interpSlack μ L f xStar z := by
  have hgStar : ∇ f xStar = 0 := hf.gradient_eq_zero_of_isMinimizer hxStar
  have hstepStar : gradStep L f xStar = xStar := gradStep_eq_self_of_isMinimizer hf hxStar
  have hLne : L ≠ 0 := hL.ne'
  have hqBar_ne : 1 - μ / L ≠ 0 := (sub_pos.mpr ((div_lt_one hL).mpr hμL)).ne'
  set px := gradStep L f x - xStar
  set pz := gradStep L f z - xStar
  have hpx_sub_pz : gradStep L f x - gradStep L f z = px - pz := by
    simp only [px, pz]
    abel
  have hneg_pz : xStar - gradStep L f z = -pz := by
    simp only [pz]
    abel
  have hxz_add : inner ℝ (∇ f z) (x - z) - inner ℝ (∇ f z) (xStar - z) =
      inner ℝ (∇ f z) (x - xStar) := by
    rw [← inner_sub_right]
    congr 1
    abel
  have hgrad_sq : ‖∇ f x‖ ^ 2 - ‖∇ f x - ∇ f z‖ ^ 2 + ‖∇ f z‖ ^ 2 =
      2 * inner ℝ (∇ f x) (∇ f z) := by
    rw [norm_sub_sq_real]
    ring
  have hp_sq : ‖px‖ ^ 2 - ‖px - pz‖ ^ 2 + ‖pz‖ ^ 2 = 2 * inner ℝ px pz := by
    rw [norm_sub_sq_real px pz]
    ring
  have hpx_gz : inner ℝ px (∇ f z) =
      inner ℝ (∇ f z) (x - xStar) - L⁻¹ * inner ℝ (∇ f x) (∇ f z) := by
    have hpx_def : px = (x - xStar) - L⁻¹ • ∇ f x := by
      simp only [px, gradStep]
      abel
    rw [hpx_def, inner_sub_left, real_inner_smul_left, real_inner_comm (x - xStar) (∇ f z)]
  have hpx_pz : inner ℝ px pz =
      inner ℝ px (z - xStar) - L⁻¹ * inner ℝ px (∇ f z) := by
    have hpz_def : pz = (z - xStar) - L⁻¹ • ∇ f z := by
      simp only [pz, gradStep]
      abel
    rw [hpz_def, inner_sub_right, real_inner_smul_right]
  have hrhs :
      interpSlack μ L f x xStar - interpSlack μ L f x z + interpSlack μ L f xStar z =
        inner ℝ px (∇ f z) - (μ / (1 - μ / L)) * inner ℝ px pz := by
    simp only [interpSlack, hgStar, hstepStar, inner_zero_left, sub_zero, zero_sub, norm_neg,
      hpx_sub_pz, hneg_pz]
    have hnorm_px : ‖gradStep L f x - xStar‖ = ‖px‖ := rfl
    rw [hnorm_px]
    have hcomb1 :
        inner ℝ (∇ f z) (x - z) - inner ℝ (∇ f z) (xStar - z) -
          (1 / (2 * L)) * ‖∇ f x‖ ^ 2 + (1 / (2 * L)) * ‖∇ f x - ∇ f z‖ ^ 2 -
          (1 / (2 * L)) * ‖∇ f z‖ ^ 2 = inner ℝ px (∇ f z) := by
      rw [hpx_gz]
      have h1 : inner ℝ (∇ f z) (x - z) - inner ℝ (∇ f z) (xStar - z) =
          inner ℝ (∇ f z) (x - xStar) := hxz_add
      have h2 : -(1 / (2 * L)) * ‖∇ f x‖ ^ 2 + (1 / (2 * L)) * ‖∇ f x - ∇ f z‖ ^ 2 -
          (1 / (2 * L)) * ‖∇ f z‖ ^ 2 = -L⁻¹ * inner ℝ (∇ f x) (∇ f z) := by
        have : -(1 / (2 * L)) * (‖∇ f x‖ ^ 2 - ‖∇ f x - ∇ f z‖ ^ 2 + ‖∇ f z‖ ^ 2) =
            -(1 / (2 * L)) * (2 * inner ℝ (∇ f x) (∇ f z)) := by rw [hgrad_sq]
        field_simp at this ⊢
        linarith
      linarith
    have hcomb2 :
        -(μ / (2 * (1 - μ / L))) * ‖px‖ ^ 2 + (μ / (2 * (1 - μ / L))) * ‖px - pz‖ ^ 2 -
          (μ / (2 * (1 - μ / L))) * ‖pz‖ ^ 2 = -(μ / (1 - μ / L)) * inner ℝ px pz := by
      have : -(μ / (2 * (1 - μ / L))) * (‖px‖ ^ 2 - ‖px - pz‖ ^ 2 + ‖pz‖ ^ 2) =
          -(μ / (2 * (1 - μ / L))) * (2 * inner ℝ px pz) := by rw [hp_sq]
      field_simp at this ⊢
      linarith
    linarith
  rw [hrhs, hpx_pz, inner_sub_right, real_inner_smul_right]
  field_simp
  ring

/-- Special case of `interpSlack` at `(x_*, z)` (used in both halves of Lemma 6.4):
`Δ(x_*, z) = -(f(z) - f(x_*)) + (L / (2 q̄)) (q̄ ‖z - x_*‖^2 - ‖z^+ - x_*‖^2)`. -/
lemma interpSlack_xStar_left
    {μ L : ℝ} (hL : 0 < L) (hμL : μ < L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinimizer f xStar)
    (z : EuclideanSpace ℝ (Fin d)) :
    interpSlack μ L f xStar z =
      -(f z - f xStar)
        + (L / (2 * (1 - μ / L))) *
            ((1 - μ / L) * ‖z - xStar‖ ^ 2 - ‖gradStep L f z - xStar‖ ^ 2) := by
  have hgStar : ∇ f xStar = 0 := hf.gradient_eq_zero_of_isMinimizer hxStar
  have hstepStar : gradStep L f xStar = xStar := gradStep_eq_self_of_isMinimizer hf hxStar
  have hLne : L ≠ 0 := hL.ne'
  have hqBar_ne : 1 - μ / L ≠ 0 := (sub_pos.mpr ((div_lt_one hL).mpr hμL)).ne'
  have hstep_sq : ‖gradStep L f z - xStar‖ ^ 2 =
      ‖z - xStar‖ ^ 2 - 2 * L⁻¹ * inner ℝ (∇ f z) (z - xStar) + L⁻¹ ^ 2 * ‖∇ f z‖ ^ 2 := by
    have hsplit : gradStep L f z - xStar = (z - xStar) - L⁻¹ • ∇ f z := by
      simp only [gradStep]
      abel
    rw [hsplit, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (z - xStar) (∇ f z),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow]
    ring
  have hinner_neg : inner ℝ (∇ f z) (xStar - z) = -inner ℝ (∇ f z) (z - xStar) := by
    rw [← neg_sub z xStar, inner_neg_right]
  have hnorm_rev : ‖xStar - gradStep L f z‖ = ‖gradStep L f z - xStar‖ := norm_sub_rev _ _
  simp only [interpSlack, hgStar, hstepStar, zero_sub, norm_neg, hinner_neg, hnorm_rev]
  rw [hstep_sq]
  field_simp
  ring

/-- Special case of Lemma 6.2 at `z = x` written in terms of `p^+ = x^+ - x_*` and
`h = L⁻¹ • ∇ f(x)` (used in Lemma 6.4(i)):
`L ⟪x^+ - x_*, L⁻¹ • ∇ f(x)⟫ = Δ(x, x_*) + Δ(x_*, x) + (q L / q̄) ‖x^+ - x_*‖^2`. -/
lemma inner_gradStep_inv_grad_eq
    {μ L : ℝ} (hL : 0 < L) (hμL : μ < L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinimizer f xStar)
    (x : EuclideanSpace ℝ (Fin d)) :
    L * inner ℝ (gradStep L f x - xStar) (L⁻¹ • ∇ f x) =
      interpSlack μ L f x xStar + interpSlack μ L f xStar x
        + ((μ / L) * L / (1 - μ / L)) * ‖gradStep L f x - xStar‖ ^ 2 := by
  have h3 := interpSlack_three_point hL hμL hf hxStar x x
  rw [interpSlack_self, sub_zero] at h3
  have hLne : L ≠ 0 := hL.ne'
  have hqBar_ne : 1 - μ / L ≠ 0 := (sub_pos.mpr ((div_lt_one hL).mpr hμL)).ne'
  have hsplit : ∇ f x - μ • (x - xStar) =
      (1 - μ / L) • ∇ f x - μ • (gradStep L f x - xStar) := by
    have hx : x - xStar = (gradStep L f x - xStar) + L⁻¹ • ∇ f x := by
      simp only [gradStep]
      abel
    rw [hx, smul_add, smul_smul, sub_smul, one_smul]
    have hμL : μ * L⁻¹ = μ / L := by rw [div_eq_mul_inv]
    rw [hμL]
    abel
  rw [hsplit, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h3
  rw [real_inner_smul_right]
  field_simp at h3 ⊢
  linarith

end ThreePoint

/-! ### Scaled states (Eqs. (6.3)–(6.4)) and potential (Eq. (6.5)) -/

section PotentialDefs

variable {d : ℕ}

/-- The `k`-th query point `x_k` evaluated by ITEM-wf (`0 ≤ k < N`). -/
noncomputable def itemwfQueryPt (N : ℕ) (L q : ℝ) (w : WeightVector) (η : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  itemwfQuery N q w η k (itemwfState N L q w η f x₀ k)

/-- First scaled state `X_k := (z_k - x_*) - a_k (v_{k-1} - x_*)` (Eq. (6.3)). -/
noncomputable def itemwfScaledX (N : ℕ) (L q : ℝ) (w : WeightVector) (η : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  let s := itemwfState N L q w η f x₀ k
  let r := inducedRadius q w η
  (s.z - xStar) - seqA N q r k • (s.v - xStar)

/-- Second scaled state `Y_k := b_k (v_{k-1} - x_*)` (Eq. (6.3)). -/
noncomputable def itemwfScaledY (N : ℕ) (L q : ℝ) (w : WeightVector) (η : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  let s := itemwfState N L q w η f x₀ k
  let r := inducedRadius q w η
  seqB N q r k • (s.v - xStar)

/-- Potential function `V_k` for `1 ≤ k ≤ N` (Eq. (6.5)):
`V_k := (1 - a_k) Δ(x_{k-1}, x_*) + (L / (2 q̄)) (q ‖X_k‖^2 + ‖Y_k‖^2)`. -/
noncomputable def itemwfPotential (N : ℕ) (L μ : ℝ) (w : WeightVector) (η : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : ℝ :=
  let q := μ / L
  let r := inducedRadius q w η
  (1 - seqA N q r k) * interpSlack μ L f (itemwfQueryPt N L q w η f x₀ (k - 1)) xStar
    + (L / (2 * (1 - q))) *
        (q * ‖itemwfScaledX N L q w η f x₀ xStar k‖ ^ 2
          + ‖itemwfScaledY N L q w η f x₀ xStar k‖ ^ 2)

/-- Weighted initial quantity `ℰ_0` appearing in Theorem 6.5 and Lemma 6.4(i). -/
noncomputable def weightedInitialEnergy (L : ℝ) (w : WeightVector)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  L * w.x / 2 * ‖x₀ - xStar‖ ^ 2
    + w.f * (f x₀ - f xStar)
    + w.g / (2 * L) * ‖∇ f x₀‖ ^ 2

@[simp]
lemma itemwfQueryPt_zero (N : ℕ) (L q : ℝ) (w : WeightVector) (η : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    itemwfQueryPt N L q w η f x₀ 0 = x₀ := by
  simp [itemwfQueryPt, itemwfState, itemwfQuery_zero]

/-- Equivalent representation Eq. (6.4): `X_{k+1} = (1 - a_{k+1}) (x_k^+ - x_*)`. -/
lemma itemwfScaledX_succ (N : ℕ) (L q : ℝ) (w : WeightVector) (η : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    itemwfScaledX N L q w η f x₀ xStar (k + 1) =
      (1 - seqA N q (inducedRadius q w η) (k + 1)) •
        (gradStep L f (itemwfQueryPt N L q w η f x₀ k) - xStar) := by
  simp only [itemwfScaledX, itemwfState, itemwfStep, itemwfQueryPt, gradStep]
  module

end PotentialDefs

/-! ### Lemma 6.3 (`L:itemw-decrease`): One-step potential decrease -/

section PotentialDecrease

variable {d : ℕ}

/-- Linearized state recurrence for `X_{k+1}` and `Y_{k+1}` (`1 ≤ k < N`) in terms of
`G_k := (x_k - x_k^+) - q (x_k - x_*)`. -/
lemma itemwfScaled_step_eq
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N)
    {w : WeightVector} {η : ℝ}
    (hord : IsOrderedRadius N (μ / L) (inducedRadius (μ / L) w η))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin d)) :
    let q := μ / L
    let r := inducedRadius q w η
    let xk := itemwfQueryPt N L q w η f x₀ k
    let Gk := (xk - gradStep L f xk) - q • (xk - xStar)
    let Xk := itemwfScaledX N L q w η f x₀ xStar k
    let Yk := itemwfScaledY N L q w η f x₀ xStar k
    itemwfScaledX N L q w η f x₀ xStar (k + 1) =
      seqD N q r (k + 1) • Xk + seqC N q r (k + 1) • Yk - (1 - seqA N q r (k + 1)) • Gk ∧
    itemwfScaledY N L q w η f x₀ xStar (k + 1) =
      -(q * seqC N q r (k + 1)) • Xk + seqD N q r (k + 1) • Yk - seqC N q r (k + 1) • Gk := by
  intro q r xk Gk Xk Yk
  set s := itemwfState N L q w η f x₀ k
  set a := seqA N q r k
  set a' := seqA N q r (k + 1)
  set b := seqB N q r k
  set b' := seqB N q r (k + 1)
  set c' := seqC N q r (k + 1)
  set d' := seqD N q r (k + 1)
  have hq0 : 0 ≤ q := div_nonneg hμ0 hL.le
  have hq1 : q < 1 := (div_lt_one hL).mpr hμL
  have hqBar_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have ha'_lt : a' < 1 := hord.seqA_lt_one (by omega) hkN
  have h1a'_ne : 1 - a' ≠ 0 := (sub_pos.mpr ha'_lt).ne'
  have hb'_ne : b' ≠ 0 := (hord.seqB_pos hq0 hq1 (by omega) hkN).ne'
  have hda : d' * a - a' = c' * b := by
    have h := hord.seqA_succ hk1 hkN
    linarith
  have hdb : b' - q * c' * a = d' * b := by
    have h := hord.seqB_succ hk1 hkN
    linarith
  have hz_eq : s.z - xStar = Xk + a • (s.v - xStar) := by
    simp only [Xk, itemwfScaledX, s, a, r]
    abel
  have hxk_scaled : ((1 - q) * (1 - a')) • (xk - xStar) = d' • Xk + c' • Yk := by
    have hxk_sub : xk - xStar =
        (s.z - xStar) + (a' / ((1 - q) * (1 - a'))) • ((s.z - xStar) - (s.v - xStar)) := by
      simp only [xk, itemwfQueryPt, itemwfQuery, s, a', r]
      have hzv : s.z - s.v = (s.z - xStar) - (s.v - xStar) := by abel
      rw [hzv]
      abel
    have hden_ne : (1 - q) * (1 - a') ≠ 0 := mul_ne_zero hqBar_ne h1a'_ne
    have hcancel : (1 - q) * (1 - a') * (a' / ((1 - q) * (1 - a'))) = a' :=
      mul_div_cancel₀ a' hden_ne
    have hd'_eq : (1 - q) * (1 - a') + a' = d' := by
      simp only [d', seqD, a']
      ring
    calc
      ((1 - q) * (1 - a')) • (xk - xStar)
          = ((1 - q) * (1 - a')) • (s.z - xStar)
              + ((1 - q) * (1 - a') * (a' / ((1 - q) * (1 - a')))) •
                  ((s.z - xStar) - (s.v - xStar)) := by
            rw [hxk_sub, smul_add, smul_smul]
      _ = ((1 - q) * (1 - a') + a') • (s.z - xStar) - a' • (s.v - xStar) := by
            rw [hcancel]
            module
      _ = d' • (Xk + a • (s.v - xStar)) - a' • (s.v - xStar) := by
            rw [hd'_eq, hz_eq]
      _ = d' • Xk + (d' * a - a') • (s.v - xStar) := by module
      _ = d' • Xk + (c' * b) • (s.v - xStar) := by rw [hda]
      _ = d' • Xk + c' • Yk := by
            simp only [Yk, itemwfScaledY, s, b, r, mul_smul]
  constructor
  · rw [itemwfScaledX_succ]
    have hxplus : gradStep L f xk - xStar = (1 - q) • (xk - xStar) - Gk := by
      simp only [Gk]
      module
    rw [hxplus, smul_sub, smul_smul, show (1 - a') * (1 - q) = (1 - q) * (1 - a') by ring,
      hxk_scaled]
  · have hc_eq : itemwfC N q w η (k + 1) = c' := by
      have hne : k + 1 ≠ 1 := by omega
      simp only [itemwfC, hne, ↓reduceIte, c', r]
    have hv_next : (itemwfState N L q w η f x₀ (k + 1)).v =
        s.v - (c' / b') • ((xk - gradStep L f xk) - q • (xk - s.z)) := by
      simp only [itemwfState, itemwfStep, itemwfQueryPt, gradStep, hc_eq, s, xk, b', r]
    have hhk : (xk - gradStep L f xk) - q • (xk - s.z) = Gk + q • (s.z - xStar) := by
      simp only [Gk]
      module
    have hbc : b' * (c' / b') = c' := mul_div_cancel₀ c' hb'_ne
    change b' • ((itemwfState N L q w η f x₀ (k + 1)).v - xStar) = _
    rw [hv_next, hhk]
    calc
      b' • (s.v - (c' / b') • (Gk + q • (s.z - xStar)) - xStar)
          = b' • ((s.v - xStar) - (c' / b') • (Gk + q • (s.z - xStar))) := by
            congr 1; abel
      _ = b' • (s.v - xStar) - (b' * (c' / b')) • (Gk + q • (s.z - xStar)) := by
            rw [smul_sub, smul_smul]
      _ = b' • (s.v - xStar) - c' • (Gk + q • (Xk + a • (s.v - xStar))) := by
            rw [hbc, hz_eq]
      _ = -(q * c') • Xk + (b' - q * c' * a) • (s.v - xStar) - c' • Gk := by module
      _ = -(q * c') • Xk + (d' * b) • (s.v - xStar) - c' • Gk := by rw [hdb]
      _ = -(q * c') • Xk + d' • Yk - c' • Gk := by
            simp only [Yk, itemwfScaledY, s, b, r, mul_smul]

/-- **Lemma 6.3 (`L:itemw-decrease`)**, equality part (Eq. (6.6)):
`V_k - V_{k+1} = (1 - a_k) Δ(x_{k-1}, x_k) + (a_k - a_{k+1}) Δ(x_*, x_k)` for `1 ≤ k < N`. -/
lemma itemwfPotential_sub_succ
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N)
    {w : WeightVector} {η : ℝ}
    (hord : IsOrderedRadius N (μ / L) (inducedRadius (μ / L) w η))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinimizer f xStar)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    itemwfPotential N L μ w η f x₀ xStar k - itemwfPotential N L μ w η f x₀ xStar (k + 1) =
      (1 - seqA N (μ / L) (inducedRadius (μ / L) w η) k) *
        interpSlack μ L f (itemwfQueryPt N L (μ / L) w η f x₀ (k - 1))
          (itemwfQueryPt N L (μ / L) w η f x₀ k)
      + (seqA N (μ / L) (inducedRadius (μ / L) w η) k -
          seqA N (μ / L) (inducedRadius (μ / L) w η) (k + 1)) *
        interpSlack μ L f xStar (itemwfQueryPt N L (μ / L) w η f x₀ k) := by
  set q := μ / L
  set r := inducedRadius q w η
  set a := seqA N q r k
  set a' := seqA N q r (k + 1)
  set c' := seqC N q r (k + 1)
  set d' := seqD N q r (k + 1)
  set xPrev := itemwfQueryPt N L q w η f x₀ (k - 1)
  set xk := itemwfQueryPt N L q w η f x₀ k
  set Gk := (xk - gradStep L f xk) - q • (xk - xStar)
  set Xk := itemwfScaledX N L q w η f x₀ xStar k
  set Yk := itemwfScaledY N L q w η f x₀ xStar k
  set X' := itemwfScaledX N L q w η f x₀ xStar (k + 1)
  set Y' := itemwfScaledY N L q w η f x₀ xStar (k + 1)
  have hq0 : 0 ≤ q := div_nonneg hμ0 hL.le
  have hq1 : q < 1 := (div_lt_one hL).mpr hμL
  have hqBar_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hLne : L ≠ 0 := hL.ne'
  have hLG : L • Gk = ∇ f xk - μ • (xk - xStar) := by
    simp only [Gk, gradStep]
    have h1 : xk - (xk - L⁻¹ • ∇ f xk) = L⁻¹ • ∇ f xk := by abel
    rw [h1, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hLne, one_smul]
    have hLq : L * q = μ := mul_div_cancel₀ μ hLne
    rw [hLq]
  -- Step 1: Interpolation part via Lemma 6.2 at `(x_{k-1}, x_k)` and `(x_k, x_k)`.
  have hXk_eq : Xk = (1 - a) • (gradStep L f xPrev - xStar) := by
    have hk_eq : k - 1 + 1 = k := by omega
    have h := itemwfScaledX_succ N L q w η f x₀ xStar (k - 1)
    simpa only [hk_eq, Xk, a, xPrev, r] using h
  have hX'_eq : X' = (1 - a') • (gradStep L f xk - xStar) :=
    itemwfScaledX_succ N L q w η f x₀ xStar k
  have hinner_k : (L / (1 - q)) * inner ℝ Xk Gk =
      (1 - a) * (interpSlack μ L f xPrev xStar - interpSlack μ L f xPrev xk
        + interpSlack μ L f xStar xk) := by
    have h3 := interpSlack_three_point hL hμL hf hxStar xPrev xk
    rw [← hLG, real_inner_smul_right] at h3
    rw [hXk_eq, real_inner_smul_left, ← h3]
    dsimp only [q]
    ring
  have hinner_k' : (L / (1 - q)) * inner ℝ X' Gk =
      (1 - a') * (interpSlack μ L f xk xStar + interpSlack μ L f xStar xk) := by
    have h3 := interpSlack_three_point hL hμL hf hxStar xk xk
    rw [interpSlack_self, sub_zero, ← hLG, real_inner_smul_right] at h3
    rw [hX'_eq, real_inner_smul_left, ← h3]
    dsimp only [q]
    ring
  -- Step 2: Quadratic part via Cayley rearrangement with `τ = c_{k+1} / (1 + d_{k+1})`.
  obtain ⟨hX_step, hY_step⟩ := itemwfScaled_step_eq hL hμ0 hμL hk1 hkN hord f x₀ xStar
  change X' = d' • Xk + c' • Yk - (1 - a') • Gk at hX_step
  change Y' = -(q * c') • Xk + d' • Yk - c' • Gk at hY_step
  set τ := c' / (1 + d')
  have hd'_pos : 0 < 1 + d' := by linarith [hord.seqD_pos hq0 hq1 (by omega) hkN]
  have hd'_ne : 1 + d' ≠ 0 := hd'_pos.ne'
  have hc'_ne : c' ≠ 0 := (hord.seqC_pos hq0 hq1 (by omega) hkN).ne'
  have hτ_eq : τ = (1 - a') / c' := hord.seqC_div_one_add_seqD hq0 hq1 (by omega) hkN
  have hτ_mul_1d : τ * (1 + d') = c' := div_mul_cancel₀ c' hd'_ne
  have hτ_mul_c : τ * c' = 1 - a' := by rw [hτ_eq]; exact div_mul_cancel₀ (1 - a') hc'_ne
  have hτ_mul_qc : τ * (q * c') = 1 - d' := by
    have hiso : d' ^ 2 + q * c' ^ 2 = 1 := hord.seqD_sq_add_mul_seqC_sq (by omega) hkN
    dsimp only [τ]
    field_simp
    nlinarith
  have h2qa : 2 - q * (1 - a') = 1 + d' := by
    simp only [d', seqD, a']
    ring
  have hX_diff : X' - Xk = τ • (Y' + Yk) := by
    rw [hX_step, hY_step]
    have h1 : τ • (-(q * c') • Xk + d' • Yk - c' • Gk + Yk) =
        -(τ * (q * c')) • Xk + (τ * (1 + d')) • Yk - (τ * c') • Gk := by module
    rw [h1, hτ_mul_qc, hτ_mul_1d, hτ_mul_c]
    module
  have hY_diff : Y' - Yk = -τ • (q • (X' + Xk) + (2 : ℝ) • Gk) := by
    rw [hX_step, hY_step]
    have h1 : -τ • (q • (d' • Xk + c' • Yk - (1 - a') • Gk + Xk) + (2 : ℝ) • Gk) =
        -(q * (τ * (1 + d'))) • Xk - (τ * (q * c')) • Yk - (τ * (2 - q * (1 - a'))) • Gk := by
      module
    rw [h1, h2qa, hτ_mul_1d, hτ_mul_qc]
    module
  have hquad :
      q * ‖Xk‖ ^ 2 + ‖Yk‖ ^ 2 - (q * ‖X'‖ ^ 2 + ‖Y'‖ ^ 2) = 2 * inner ℝ (X' - Xk) Gk := by
    have hnormX : ‖Xk‖ ^ 2 - ‖X'‖ ^ 2 = -inner ℝ (X' + Xk) (X' - Xk) := by
      rw [inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm Xk X']
      ring
    have hnormY : ‖Yk‖ ^ 2 - ‖Y'‖ ^ 2 = -inner ℝ (Y' + Yk) (Y' - Yk) := by
      rw [inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm Yk Y']
      ring
    calc
      q * ‖Xk‖ ^ 2 + ‖Yk‖ ^ 2 - (q * ‖X'‖ ^ 2 + ‖Y'‖ ^ 2)
          = q * (‖Xk‖ ^ 2 - ‖X'‖ ^ 2) + (‖Yk‖ ^ 2 - ‖Y'‖ ^ 2) := by ring
      _ = -q * inner ℝ (X' + Xk) (X' - Xk) - inner ℝ (Y' + Yk) (Y' - Yk) := by
            rw [hnormX, hnormY]; ring
      _ = -q * inner ℝ (X' + Xk) (τ • (Y' + Yk))
            - inner ℝ (Y' + Yk) (-τ • (q • (X' + Xk) + (2 : ℝ) • Gk)) := by
            rw [hX_diff, hY_diff]
      _ = 2 * (τ * inner ℝ (Y' + Yk) Gk) := by
            rw [real_inner_smul_right, real_inner_smul_right, inner_add_right (Y' + Yk),
              real_inner_smul_right, real_inner_smul_right, real_inner_comm (Y' + Yk) (X' + Xk)]
            ring
      _ = 2 * inner ℝ (X' - Xk) Gk := by
            rw [hX_diff, real_inner_smul_left]
  -- Step 3: Combine the interpolation and quadratic identities.
  have hpot_k : itemwfPotential N L μ w η f x₀ xStar k =
      (1 - a) * interpSlack μ L f xPrev xStar
        + (L / (2 * (1 - q))) * (q * ‖Xk‖ ^ 2 + ‖Yk‖ ^ 2) := rfl
  have hpot_k' : itemwfPotential N L μ w η f x₀ xStar (k + 1) =
      (1 - a') * interpSlack μ L f xk xStar
        + (L / (2 * (1 - q))) * (q * ‖X'‖ ^ 2 + ‖Y'‖ ^ 2) := by
    simp only [itemwfPotential, Nat.add_sub_cancel, q, r, a', xk, X', Y']
  rw [hpot_k, hpot_k']
  have hquad_scaled :
      (L / (2 * (1 - q))) * (q * ‖Xk‖ ^ 2 + ‖Yk‖ ^ 2)
        - (L / (2 * (1 - q))) * (q * ‖X'‖ ^ 2 + ‖Y'‖ ^ 2) =
      (L / (1 - q)) * inner ℝ X' Gk - (L / (1 - q)) * inner ℝ Xk Gk := by
    have hmul : (L / (2 * (1 - q))) * (q * ‖Xk‖ ^ 2 + ‖Yk‖ ^ 2 - (q * ‖X'‖ ^ 2 + ‖Y'‖ ^ 2)) =
        (L / (2 * (1 - q))) * (2 * inner ℝ (X' - Xk) Gk) := by rw [hquad]
    rw [inner_sub_left] at hmul
    field_simp at hmul ⊢
    linarith
  linarith

/-- **Lemma 6.3 (`L:itemw-decrease`)**, monotonicity consequence:
`V_{k+1} ≤ V_k` for every `1 ≤ k < N`. -/
lemma itemwfPotential_succ_le
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N)
    {w : WeightVector} {η : ℝ}
    (hord : IsOrderedRadius N (μ / L) (inducedRadius (μ / L) w η))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinimizer f xStar)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    itemwfPotential N L μ w η f x₀ xStar (k + 1) ≤
      itemwfPotential N L μ w η f x₀ xStar k := by
  have hsub := itemwfPotential_sub_succ hL hμ0 hμL hk1 hkN hord hf hxStar x₀
  have h1a : 0 ≤ 1 - seqA N (μ / L) (inducedRadius (μ / L) w η) k :=
    sub_nonneg.mpr (hord.seqA_lt_one hk1 hkN.le).le
  have hda : 0 ≤ seqA N (μ / L) (inducedRadius (μ / L) w η) k -
      seqA N (μ / L) (inducedRadius (μ / L) w η) (k + 1) :=
    sub_nonneg.mpr (hord.seqA_strictAnti_step hk1 hkN).le
  have hΔ1 : 0 ≤ interpSlack μ L f (itemwfQueryPt N L (μ / L) w η f x₀ (k - 1))
      (itemwfQueryPt N L (μ / L) w η f x₀ k) := interpSlack_nonneg hL hμL hf _ _
  have hΔ2 : 0 ≤ interpSlack μ L f xStar (itemwfQueryPt N L (μ / L) w η f x₀ k) :=
    interpSlack_nonneg hL hμL hf _ _
  have hnonneg : 0 ≤
      (1 - seqA N (μ / L) (inducedRadius (μ / L) w η) k) *
        interpSlack μ L f (itemwfQueryPt N L (μ / L) w η f x₀ (k - 1))
          (itemwfQueryPt N L (μ / L) w η f x₀ k)
      + (seqA N (μ / L) (inducedRadius (μ / L) w η) k -
          seqA N (μ / L) (inducedRadius (μ / L) w η) (k + 1)) *
        interpSlack μ L f xStar (itemwfQueryPt N L (μ / L) w η f x₀ k) :=
    add_nonneg (mul_nonneg h1a hΔ1) (mul_nonneg hda hΔ2)
  linarith

end PotentialDecrease

/-! ### Lemma 6.4 (`L:itemw-boundaries`): Initial and terminal endpoint comparisons -/

section EndpointBoundaries

variable {d : ℕ}

/-- **Lemma 6.4(i) (`L:itemw-boundaries`)**, Eq. (6.7):
exact initial-boundary identity comparing `η * ℰ_0` with `V_1`. -/
lemma itemwf_initial_boundary_eq
    {L μ : ℝ} (hL : 0 < L) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex)
    {η : ℝ} (hη : 0 < η)
    (hord : IsOrderedRadius N (μ / L) (inducedRadius (μ / L) w η))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinimizer f xStar)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let q := μ / L
    let r := inducedRadius q w η
    let H := matchingResidual N q w η
    η * weightedInitialEnergy L w f x₀ xStar - itemwfPotential N L μ w η f x₀ xStar 1 =
      (η * w.x + Real.sqrt (η / (1 - q)) * seqB N q r 1) * interpSlack μ L f xStar x₀
        - H * interpSlack μ L f x₀ xStar
        - (q * L * H / (1 - q)) * ‖gradStep L f x₀ - xStar‖ ^ 2 := by
  intro q r H
  set a₁ := seqA N q r 1
  set b₁ := seqB N q r 1
  set s := Real.sqrt ((1 - q) * η)
  set p₀ := gradStep L f x₀ - xStar
  set h₀ := L⁻¹ • ∇ f x₀
  have hq1 : q < 1 := (div_lt_one hL).mpr hμL
  have hqBar : 0 < 1 - q := sub_pos.mpr hq1
  have hqBar_ne : 1 - q ≠ 0 := hqBar.ne'
  have hLne : L ≠ 0 := hL.ne'
  have hb₁_ne : b₁ ≠ 0 := hord.seqB_one_pos.ne'
  -- Express `x₀ - x_*`, `∇ f(x₀)`, `X_1`, and `Y_1` in terms of `p₀` and `h₀`.
  have hx₀_eq : x₀ - xStar = p₀ + h₀ := by
    simp only [p₀, h₀, gradStep]
    abel
  have hgrad_eq : ∇ f x₀ = L • h₀ := by
    simp only [h₀, smul_smul, mul_inv_cancel₀ hLne, one_smul]
  have hX₁ : itemwfScaledX N L q w η f x₀ xStar 1 = (1 - a₁) • p₀ := by
    simpa only [itemwfQueryPt_zero, a₁, p₀, r] using itemwfScaledX_succ N L q w η f x₀ xStar 0
  have hY₁ : itemwfScaledY N L q w η f x₀ xStar 1 = b₁ • p₀ - s • h₀ := by
    have hv₀ : (itemwfState N L q w η f x₀ 1).v =
        x₀ - ((b₁ + s) / b₁) • h₀ := by
      simp only [itemwfState, itemwfStep, itemwfQuery_zero, itemwfC, ↓reduceIte, boundaryC,
        sub_self, smul_zero, sub_zero, b₁, s, r, h₀]
      have h1 : x₀ - (x₀ - L⁻¹ • ∇ f x₀) = L⁻¹ • ∇ f x₀ := by abel
      rw [h1]
    have hbc : b₁ * ((b₁ + s) / b₁) = b₁ + s := mul_div_cancel₀ (b₁ + s) hb₁_ne
    change b₁ • ((itemwfState N L q w η f x₀ 1).v - xStar) = _
    rw [hv₀]
    calc
      b₁ • (x₀ - ((b₁ + s) / b₁) • h₀ - xStar)
          = b₁ • ((x₀ - xStar) - ((b₁ + s) / b₁) • h₀) := by congr 1; abel
      _ = b₁ • (p₀ + h₀) - (b₁ * ((b₁ + s) / b₁)) • h₀ := by
            rw [hx₀_eq, smul_sub, smul_smul]
      _ = b₁ • p₀ - s • h₀ := by rw [hbc]; module
  -- Norm expansions in `p₀` and `h₀`.
  have hnorm_x₀ : ‖x₀ - xStar‖ ^ 2 = ‖p₀‖ ^ 2 + 2 * inner ℝ p₀ h₀ + ‖h₀‖ ^ 2 := by
    rw [hx₀_eq, norm_add_sq_real]
  have hnorm_g : ‖∇ f x₀‖ ^ 2 = L ^ 2 * ‖h₀‖ ^ 2 := by
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg hL.le, mul_pow]
  have hnorm_X₁ : ‖itemwfScaledX N L q w η f x₀ xStar 1‖ ^ 2 = (1 - a₁) ^ 2 * ‖p₀‖ ^ 2 := by
    rw [hX₁, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_Y₁ : ‖itemwfScaledY N L q w η f x₀ xStar 1‖ ^ 2 =
      b₁ ^ 2 * ‖p₀‖ ^ 2 - 2 * b₁ * s * inner ℝ p₀ h₀ + s ^ 2 * ‖h₀‖ ^ 2 := by
    rw [hY₁, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  -- Scalar recurrence, simplex, and interpolation-slack identities.
  have hs_sq : s ^ 2 = (1 - q) * η := Real.sq_sqrt (mul_nonneg hqBar.le hη.le)
  have hsqrt_rel : (1 - q) * Real.sqrt (η / (1 - q)) = s := mul_sqrt_div_eq_sqrt_mul hq1 hη.le
  have hb₁_sq : b₁ ^ 2 = q * (1 - a₁ ^ 2) + η * ((1 - q) * w.x - q * w.f) :=
    seqB_one_sq_eq hN hq1.le hord
  have hH_def : H = 1 - a₁ - η * (w.x + w.f) - Real.sqrt (η / (1 - q)) * b₁ := rfl
  have hwg : w.g = 1 - w.x - w.f := by linarith [hw.2.2.2]
  have hΔ_star : interpSlack μ L f xStar x₀ =
      -(f x₀ - f xStar) + L * inner ℝ p₀ h₀ + (L / 2) * ‖h₀‖ ^ 2
        - (q * L / (2 * (1 - q))) * ‖p₀‖ ^ 2 := by
    have h := interpSlack_xStar_left hL hμL hf hxStar x₀
    rw [h, hnorm_x₀]
    dsimp only [p₀, q]
    field_simp
    ring
  have hinner_eq : L * inner ℝ p₀ h₀ =
      interpSlack μ L f x₀ xStar + interpSlack μ L f xStar x₀
        + (q * L / (1 - q)) * ‖p₀‖ ^ 2 :=
    inner_gradStep_inv_grad_eq hL hμL hf hxStar x₀
  -- Substitute everything into `η * E₀ - V₁` and verify the polynomial identity.
  have hpot₁ : itemwfPotential N L μ w η f x₀ xStar 1 =
      (1 - a₁) * interpSlack μ L f x₀ xStar
        + (L / (2 * (1 - q))) *
            (q * ‖itemwfScaledX N L q w η f x₀ xStar 1‖ ^ 2
              + ‖itemwfScaledY N L q w η f x₀ xStar 1‖ ^ 2) := by
    simp only [itemwfPotential, Nat.sub_self, itemwfQueryPt_zero, q, r, a₁]
  rw [weightedInitialEnergy, hpot₁, hnorm_x₀, hnorm_g, hnorm_X₁, hnorm_Y₁]
  have hf_sub : f x₀ - f xStar =
      -interpSlack μ L f xStar x₀ + L * inner ℝ p₀ h₀ + (L / 2) * ‖h₀‖ ^ 2
        - (q * L / (2 * (1 - q))) * ‖p₀‖ ^ 2 := by linarith
  have hinner_p : inner ℝ p₀ h₀ =
      (interpSlack μ L f x₀ xStar + interpSlack μ L f xStar x₀
        + (q * L / (1 - q)) * ‖p₀‖ ^ 2) / L := by
    rw [eq_div_iff hLne]
    linarith
  set t := Real.sqrt (η / (1 - q))
  have hLM_ne : L - μ ≠ 0 := (sub_pos.mpr hμL).ne'
  rw [hf_sub, hinner_eq, hinner_p, hs_sq, hb₁_sq, ← hsqrt_rel, hwg, hH_def]
  dsimp only [q]
  field_simp
  ring

/-- **Lemma 6.4(i) (`L:itemw-boundaries`)**, inequality consequence when `H_w(η) ≤ 0`:
`V_1 ≤ η * ℰ_0`. -/
lemma itemwf_initial_boundary
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex)
    {η : ℝ} (hη : 0 < η)
    (hord : IsOrderedRadius N (μ / L) (inducedRadius (μ / L) w η))
    (hH : matchingResidual N (μ / L) w η ≤ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinimizer f xStar)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    itemwfPotential N L μ w η f x₀ xStar 1 ≤
      η * weightedInitialEnergy L w f x₀ xStar := by
  have heq := itemwf_initial_boundary_eq hL hμL hN hw hη hord hf hxStar x₀
  dsimp only at heq
  set q := μ / L
  have hq0 : 0 ≤ q := div_nonneg hμ0 hL.le
  have hqBar : 0 < 1 - q := sub_pos.mpr ((div_lt_one hL).mpr hμL)
  have hΔ_star : 0 ≤ interpSlack μ L f xStar x₀ := interpSlack_nonneg hL hμL hf xStar x₀
  have hΔ_zero : 0 ≤ interpSlack μ L f x₀ xStar := interpSlack_nonneg hL hμL hf x₀ xStar
  have hb₁ : 0 < seqB N q (inducedRadius q w η) 1 := hord.seqB_one_pos
  have hcoeff1 : 0 ≤ η * w.x + Real.sqrt (η / (1 - q)) * seqB N q (inducedRadius q w η) 1 := by
    have h1 : 0 ≤ η * w.x := mul_nonneg hη.le hw.1
    have h2 : 0 ≤ Real.sqrt (η / (1 - q)) * seqB N q (inducedRadius q w η) 1 :=
      mul_nonneg (Real.sqrt_nonneg _) hb₁.le
    linarith
  have hterm1 : 0 ≤ (η * w.x + Real.sqrt (η / (1 - q)) * seqB N q (inducedRadius q w η) 1) *
      interpSlack μ L f xStar x₀ := mul_nonneg hcoeff1 hΔ_star
  have hterm2 : 0 ≤ -matchingResidual N q w η * interpSlack μ L f x₀ xStar :=
    mul_nonneg (neg_nonneg.mpr hH) hΔ_zero
  have hterm3 : 0 ≤ -(q * L * matchingResidual N q w η / (1 - q)) *
      ‖gradStep L f x₀ - xStar‖ ^ 2 := by
    have hc : 0 ≤ -(q * L * matchingResidual N q w η / (1 - q)) := by
      have : -(q * L * matchingResidual N q w η / (1 - q)) =
          q * L * (-matchingResidual N q w η) / (1 - q) := by ring
      rw [this]
      exact div_nonneg (mul_nonneg (mul_nonneg hq0 hL.le) (neg_nonneg.mpr hH)) hqBar.le
    exact mul_nonneg hc (sq_nonneg _)
  linarith

/-- **Lemma 6.4(ii) (`L:itemw-boundaries`)**, Eq. (6.8):
exact terminal-boundary identity comparing `V_N` with `f(z_N) - f(x_*)`. -/
lemma itemwf_terminal_boundary_eq
    {L μ : ℝ} (hL : 0 < L) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} {η : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinimizer f xStar)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let q := μ / L
    let r := inducedRadius q w η
    let zN := itemwfOutput N L q w η f x₀
    let xPrev := itemwfQueryPt N L q w η f x₀ (N - 1)
    let XN := itemwfScaledX N L q w η f x₀ xStar N
    itemwfPotential N L μ w η f x₀ xStar N - (f zN - f xStar) =
      (1 - seqA N q r N) * interpSlack μ L f xPrev zN
        + seqA N q r N * interpSlack μ L f xStar zN
        + (L / (2 * (1 - q))) * ‖(gradStep L f zN - xStar) - XN‖ ^ 2 := by
  intro q r zN xPrev XN
  set aN := seqA N q r N
  set YN := itemwfScaledY N L q w η f x₀ xStar N
  set G := (zN - gradStep L f zN) - q • (zN - xStar)
  have hq1 : q < 1 := (div_lt_one hL).mpr hμL
  have hqBar : 0 < 1 - q := sub_pos.mpr hq1
  have hqBar_ne : 1 - q ≠ 0 := hqBar.ne'
  have hLne : L ≠ 0 := hL.ne'
  -- Eq. (6.9): `Y_N = √(1 - q) ((z_N - x_*) - X_N)`.
  have hYN : YN = Real.sqrt (1 - q) • ((zN - xStar) - XN) := by
    have hzX : (zN - xStar) - XN = aN • ((itemwfState N L q w η f x₀ N).v - xStar) := by
      simp only [XN, itemwfScaledX, zN, itemwfOutput, aN, r]
      abel
    rw [hzX, smul_smul]
    simp only [YN, itemwfScaledY, aN, seqA_terminal, seqB_terminal, r]
  have hnorm_YN : ‖YN‖ ^ 2 = (1 - q) * ‖(zN - xStar) - XN‖ ^ 2 := by
    rw [hYN, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hqBar.le]
  -- Terminal slack `Δ(x_*, z_N)`.
  have hΔ_term := interpSlack_xStar_left hL hμL hf hxStar zN
  -- Relate `q̄ (z_N - x_*) = (z_N^+ - x_*) + G`.
  have hqBar_z : (1 - q) • (zN - xStar) = (gradStep L f zN - xStar) + G := by
    simp only [G]
    module
  have hinner_z : (1 - q) * inner ℝ XN (zN - xStar) =
      inner ℝ XN (gradStep L f zN - xStar) + inner ℝ XN G := by
    rw [← real_inner_smul_right, hqBar_z, inner_add_right]
  -- Expand the squared norms.
  have hnorm_zX : ‖(zN - xStar) - XN‖ ^ 2 =
      ‖zN - xStar‖ ^ 2 - 2 * inner ℝ XN (zN - xStar) + ‖XN‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm (zN - xStar) XN]
  have hnorm_diff : ‖(gradStep L f zN - xStar) - XN‖ ^ 2 =
      ‖gradStep L f zN - xStar‖ ^ 2 - 2 * inner ℝ XN (gradStep L f zN - xStar) + ‖XN‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm (gradStep L f zN - xStar) XN]
  -- Three-point identity at `(x_{N-1}, z_N)`.
  have hLG : L • G = ∇ f zN - μ • (zN - xStar) := by
    simp only [G, gradStep]
    have h1 : zN - (zN - L⁻¹ • ∇ f zN) = L⁻¹ • ∇ f zN := by abel
    rw [h1, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hLne, one_smul,
      show L * q = μ from mul_div_cancel₀ μ hLne]
  have hXN_eq : XN = (1 - aN) • (gradStep L f xPrev - xStar) := by
    have hN_eq : N - 1 + 1 = N := by omega
    have h := itemwfScaledX_succ N L q w η f x₀ xStar (N - 1)
    simpa only [hN_eq, XN, aN, xPrev, r] using h
  have hinner_G : (L / (1 - q)) * inner ℝ XN G =
      (1 - aN) * (interpSlack μ L f xPrev xStar - interpSlack μ L f xPrev zN
        + interpSlack μ L f xStar zN) := by
    have h3 := interpSlack_three_point hL hμL hf hxStar xPrev zN
    rw [← hLG, real_inner_smul_right] at h3
    rw [hXN_eq, real_inner_smul_left, ← h3]
    dsimp only [q]
    ring
  -- Assemble all pieces.
  have hpotN : itemwfPotential N L μ w η f x₀ xStar N =
      (1 - aN) * interpSlack μ L f xPrev xStar
        + (L / (2 * (1 - q))) * (q * ‖XN‖ ^ 2 + ‖YN‖ ^ 2) := rfl
  rw [hpotN, hnorm_YN, hnorm_zX, hnorm_diff]
  have hf_sub : -(f zN - f xStar) =
      interpSlack μ L f xStar zN
        - (L / (2 * (1 - q))) * ((1 - q) * ‖zN - xStar‖ ^ 2 - ‖gradStep L f zN - xStar‖ ^ 2) := by
    dsimp only [q]
    linarith
  have hcomb :
      q * ‖XN‖ ^ 2 + (1 - q) * (‖zN - xStar‖ ^ 2 - 2 * inner ℝ XN (zN - xStar) + ‖XN‖ ^ 2)
        - ((1 - q) * ‖zN - xStar‖ ^ 2 - ‖gradStep L f zN - xStar‖ ^ 2) =
      (‖gradStep L f zN - xStar‖ ^ 2 - 2 * inner ℝ XN (gradStep L f zN - xStar) + ‖XN‖ ^ 2)
        - 2 * inner ℝ XN G := by
    linarith
  have hscaled :
      (L / (2 * (1 - q))) *
          (q * ‖XN‖ ^ 2 + (1 - q) * (‖zN - xStar‖ ^ 2 - 2 * inner ℝ XN (zN - xStar) + ‖XN‖ ^ 2))
        - (L / (2 * (1 - q))) * ((1 - q) * ‖zN - xStar‖ ^ 2 - ‖gradStep L f zN - xStar‖ ^ 2) =
      (L / (2 * (1 - q))) *
          (‖gradStep L f zN - xStar‖ ^ 2 - 2 * inner ℝ XN (gradStep L f zN - xStar) + ‖XN‖ ^ 2)
        - (L / (1 - q)) * inner ℝ XN G := by
    have hmul := congrArg (fun t ↦ (L / (2 * (1 - q))) * t) hcomb
    field_simp at hmul ⊢
    linarith
  linarith

/-- **Lemma 6.4(ii) (`L:itemw-boundaries`)**, inequality consequence:
`f(z_N) - f(x_*) ≤ V_N`. -/
lemma itemwf_terminal_boundary
    {L μ : ℝ} (hL : 0 < L) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} {η : ℝ}
    (hord : IsOrderedRadius N (μ / L) (inducedRadius (μ / L) w η))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinimizer f xStar)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    f (itemwfOutput N L (μ / L) w η f x₀) - f xStar ≤
      itemwfPotential N L μ w η f x₀ xStar N := by
  have heq := itemwf_terminal_boundary_eq (N := N) (w := w) (η := η) hL hμL hN hf hxStar x₀
  dsimp only at heq
  set q := μ / L
  set r := inducedRadius q w η
  have hqBar : 0 < 1 - q := sub_pos.mpr ((div_lt_one hL).mpr hμL)
  have haN_pos : 0 ≤ seqA N q r N := hord.seqA_terminal_pos.le
  have h1aN : 0 ≤ 1 - seqA N q r N := sub_nonneg.mpr (hord.seqA_lt_one hN le_rfl).le
  have hΔ1 : 0 ≤ interpSlack μ L f (itemwfQueryPt N L q w η f x₀ (N - 1))
      (itemwfOutput N L q w η f x₀) := interpSlack_nonneg hL hμL hf _ _
  have hΔ2 : 0 ≤ interpSlack μ L f xStar (itemwfOutput N L q w η f x₀) :=
    interpSlack_nonneg hL hμL hf _ _
  have hterm1 : 0 ≤ (1 - seqA N q r N) *
      interpSlack μ L f (itemwfQueryPt N L q w η f x₀ (N - 1))
        (itemwfOutput N L q w η f x₀) := mul_nonneg h1aN hΔ1
  have hterm2 : 0 ≤ seqA N q r N * interpSlack μ L f xStar (itemwfOutput N L q w η f x₀) :=
    mul_nonneg haN_pos hΔ2
  have hterm3 : 0 ≤ (L / (2 * (1 - q))) *
      ‖(gradStep L f (itemwfOutput N L q w η f x₀) - xStar) -
        itemwfScaledX N L q w η f x₀ xStar N‖ ^ 2 :=
    mul_nonneg (div_nonneg hL.le (by linarith)) (sq_nonneg _)
  linarith

end EndpointBoundaries

/-! ### Theorem 6.5 (`T:itemw-performance`): ITEM-wf upper bound -/

/-- Telescoping of Lemma 6.3: `V_k ≤ V_1` for all `1 ≤ k ≤ N`. -/
lemma itemwfPotential_le_one
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    {N : ℕ} {w : WeightVector} {η : ℝ}
    (hord : IsOrderedRadius N (μ / L) (inducedRadius (μ / L) w η))
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinimizer f xStar)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ k, 1 ≤ k → k ≤ N →
      itemwfPotential N L μ w η f x₀ xStar k ≤ itemwfPotential N L μ w η f x₀ xStar 1
  | 0, hk1, _ => by omega
  | 1, _, _ => le_rfl
  | k + 2, _, hkN =>
    (itemwfPotential_succ_le hL hμ0 hμL (k := k + 1) (by omega) hkN hord hf hxStar x₀).trans
      (itemwfPotential_le_one hL hμ0 hμL hord hf hxStar x₀ (k + 1) (by omega) (by omega))

/-- Proof of Theorem 6.5 (`T:itemw-performance`). -/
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
        + w.g / (2 * L) * ‖∇ f x₀‖ ^ 2) := by
  have _ := hd
  exact (itemwf_terminal_boundary hL hμL hN hord hf hxStar x₀).trans <|
    (itemwfPotential_le_one hL hμ0 hμL hord hf hxStar x₀ N hN le_rfl).trans
      (itemwf_initial_boundary hL hμ0 hμL hN hw hη hord hH hf hxStar x₀)

/-- Consequence of Theorem 6.5 for the weighted problem class `𝒫^{μ,L}_{w,R}(ℝ^d)`:
whenever `r_{η,w} ∈ 𝒪_N(q)` and `H_w(η) ≤ 0`, the worst-case risk of ITEM-wf is at most
`(L / 2) η R^2` in every dimension `d ≥ 1`. -/
lemma itemwf_worstCaseRisk_le
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    {w : WeightVector} (hw : w.IsSimplex)
    {η : ℝ} (hη : 0 < η)
    (hord : IsOrderedRadius N (μ / L) (inducedRadius (μ / L) w η))
    (hH : matchingResidual N (μ / L) w η ≤ 0)
    {R : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    worstCaseRisk (itemwfMethod N L (μ / L) w η d) (weightedClass μ L w R d) ≤
      ((L / 2 * η * R ^ 2 : ℝ) : EReal) := by
  rw [worstCaseRisk_le_iff]
  rintro p ⟨hf, xStar, hxStar, hbudget⟩
  rw [ProblemInstance.suboptimality, itemwfMethod_run_eq_itemwfOutput,
    minValue_eq_of_isMinimizer hxStar]
  have hbound := itemwf_upper_bound hL hμ0 hμL hN hw hη hord hH hd hf hxStar p.x₀
  have hscaled :
      L * w.x / 2 * ‖p.x₀ - xStar‖ ^ 2
        + w.f * (p.f p.x₀ - p.f xStar)
        + w.g / (2 * L) * ‖∇ p.f p.x₀‖ ^ 2 ≤ L / 2 * R ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hbudget (show (0 : ℝ) ≤ L / 2 by positivity)
    have hL_ne : L ≠ 0 := hL.ne'
    have heq :
        L / 2 * (w.x * ‖p.x₀ - xStar‖ ^ 2
          + (2 * w.f / L) * (p.f p.x₀ - p.f xStar)
          + (w.g / L ^ 2) * ‖∇ p.f p.x₀‖ ^ 2) =
        L * w.x / 2 * ‖p.x₀ - xStar‖ ^ 2
          + w.f * (p.f p.x₀ - p.f xStar)
          + w.g / (2 * L) * ‖∇ p.f p.x₀‖ ^ 2 := by
      field_simp
    linarith
  have hmulη :
      η * (L * w.x / 2 * ‖p.x₀ - xStar‖ ^ 2
        + w.f * (p.f p.x₀ - p.f xStar)
        + w.g / (2 * L) * ‖∇ p.f p.x₀‖ ^ 2) ≤ L / 2 * η * R ^ 2 := by
    calc
      η * (L * w.x / 2 * ‖p.x₀ - xStar‖ ^ 2
          + w.f * (p.f p.x₀ - p.f xStar)
          + w.g / (2 * L) * ‖∇ p.f p.x₀‖ ^ 2)
          ≤ η * (L / 2 * R ^ 2) := mul_le_mul_of_nonneg_left hscaled hη.le
      _ = L / 2 * η * R ^ 2 := by ring
  exact hbound.trans hmulη

end WeightedOracleComplexity.Proofs
