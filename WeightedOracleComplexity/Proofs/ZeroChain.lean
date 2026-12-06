module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import WeightedOracleComplexity.Proofs.ConvexAnalysis

/-!
# Zero-Chain Reduction and Admissible Chain Hard-Function Family (Section 3 & Appendices A.1–A.2)

This file formalizes Section 3 and Appendices A.1–A.2 of
[arXiv:2609.33360](https://arxiv.org/abs/2609.33360):

* **Section 3.1**:
  - Definition 3.1 (`D:zero-chain`): `revealedSubspace` (`S_{k-1}`) and `IsFirstOrderZeroChain`.
  - Lemma 3.2 (`L:zero-chain-reduction`): `zero_chain_reduction`, using the orthogonal direct-sum
    embedding `embedFunc` and a step-by-step resisting oracle constructing an orthonormal family
    of `m` directions in `ℝ^d` for `d ≥ m + N`.
* **Section 3.3 & Appendices A.1–A.2**:
  - Definition 3.5 (`D:chain-function`): `ChainTuple`, `chainMinimizer`, `chainPoint`,
    `chainOffset`, `chainSite`, `chainPolytope`, `chainFunc`.
  - Definition 3.6 (`D:admissible-chain`): `chainPi` and `IsAdmissibleChain`.
  - Definition 3.8 (`D:chain-certificate-data`): `chainPhi`, `chainBx`, `chainBf`, `chainBg`.
  - Lemma A.1 (`L:generic-elimination`): `chain_adjacent_transfer`, `chain_minimizer_replacement`.
  - Proposition 3.7 (`P:revealed-face`): `chainFunc_proj_revealed`,
    `chainFunc_isFirstOrderZeroChain`.
  - Lemma 3.9 (`L:certificate-data`): `chainFunc_lower_on_terminal`, `chainFunc_initial_Bx`,
    `chainFunc_initial_Bf`, `chainFunc_initial_Bg`, and positivity `chainBx_pos`, `chainBf_pos`,
    `chainBg_pos`.
  - Proposition 3.10 (`P:generic-hard-function`): `generic_hard_function_lower_bound`.
-/

@[expose] public section

open scoped Gradient

namespace WeightedOracleComplexity.Proofs

private lemma euclideanSpace_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    (∑ i ∈ s, f i) l = ∑ i ∈ s, f i l := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-! ### Definition 3.1 (`D:zero-chain`): Revealed subspaces and first-order zero-chains -/

section ZeroChainDef

/-- The revealed coordinate subspace `S_{k-1} ⊆ ℝ^m` spanned by the first `k` canonical basis
vectors (Eq. (3.1)):
* `k = 0` gives `S_{-1} = {0}`,
* `k = j + 1` gives `S_j = span{e_0, ..., e_j}`,
* `k = N` gives the terminal revealed subspace `S_{N-1}`. -/
def revealedSubspace (m k : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  { x | ∀ i : Fin m, k ≤ i.val → x i = 0 }

lemma zero_mem_revealedSubspace (m k : ℕ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ revealedSubspace m k :=
  fun _ _ ↦ rfl

lemma mem_revealedSubspace_zero_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ revealedSubspace m 0 ↔ x = 0 := by
  constructor
  · intro hx
    ext i
    exact hx i (Nat.zero_le _)
  · rintro rfl
    exact zero_mem_revealedSubspace m 0

/-- Definition 3.1 (`D:zero-chain`): `f : ℝ^m → ℝ` is a first-order zero-chain of length `N` if
for every `0 ≤ j < N`, `x ∈ S_{j-1}` implies `∇ f(x) ∈ S_j`. -/
def IsFirstOrderZeroChain {m : ℕ} (N : ℕ) (f : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∀ j < N, ∀ x ∈ revealedSubspace m j, ∇ f x ∈ revealedSubspace m (j + 1)

end ZeroChainDef

/-! ### Lemma 3.2 (`L:zero-chain-reduction`): Orthogonal embedding and resisting oracle -/

section ZeroChainReduction

/-- Isometric embedding `U y = ∑ j, y_j u_j` associated with a family `u : Fin m → ℝ^d`. -/
def embedMap {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin m, y j • u j

/-- Adjoint coordinate map `(Uᵀ x)_j = ⟪u_j, x⟫` associated with a family `u : Fin m → ℝ^d`. -/
noncomputable def projMap {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ inner ℝ (u j) x

/-- Orthogonal complement component `(I - U Uᵀ) x = x - U (Uᵀ x)`. -/
noncomputable def orthComp {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - embedMap u (projMap u x)

/-- Continuous linear map version of `projMap u`. -/
noncomputable def projMapCLM {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := projMap u
      map_add' := fun x y ↦ by
        ext j
        simp [projMap, inner_add_right]
      map_smul' := fun c x ↦ by
        ext j
        simp [projMap, real_inner_smul_right] }

@[simp]
lemma projMapCLM_apply {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    projMapCLM u x = projMap u x := rfl

lemma embedMap_zero {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    embedMap u 0 = 0 := by
  simp [embedMap]

lemma embedMap_add {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (y z : EuclideanSpace ℝ (Fin m)) :
    embedMap u (y + z) = embedMap u y + embedMap u z := by
  simp only [embedMap, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

lemma embedMap_sub {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (y z : EuclideanSpace ℝ (Fin m)) :
    embedMap u (y - z) = embedMap u y - embedMap u z := by
  simp only [embedMap, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma projMap_zero {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    projMap u 0 = 0 := by
  ext j
  simp [projMap]

lemma projMap_add {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    projMap u (x + y) = projMap u x + projMap u y :=
  (projMapCLM u).map_add x y

lemma projMap_sub {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    projMap u (x - y) = projMap u x - projMap u y :=
  (projMapCLM u).map_sub x y

lemma projMap_smul {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    projMap u (c • x) = c • projMap u x :=
  (projMapCLM u).map_smul c x

lemma orthComp_zero {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    orthComp u 0 = 0 := by
  simp [orthComp, projMap_zero, embedMap_zero]

lemma orthComp_sub {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    orthComp u (x - y) = orthComp u x - orthComp u y := by
  simp only [orthComp, projMap_sub, embedMap_sub]
  abel

/-- Adjoint relation `⟪U y, x⟫ = ⟪y, Uᵀ x⟫`. -/
lemma inner_embedMap_eq {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (embedMap u y) x = inner ℝ y (projMap u x) := by
  rw [embedMap, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, RCLike.inner_apply, conj_trivial]
  dsimp only [projMap]
  ring

/-- For an orthonormal family `u`, `Uᵀ (U y) = y`. -/
lemma projMap_embedMap {m d : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin d)}
    (hu : Orthonormal ℝ u) (y : EuclideanSpace ℝ (Fin m)) :
    projMap u (embedMap u y) = y := by
  ext j
  simp only [projMap, embedMap, inner_sum, real_inner_smul_right,
    orthonormal_iff_ite.mp hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- For an orthonormal family `u`, `U` is isometric: `‖U y‖ = ‖y‖`. -/
lemma norm_embedMap {m d : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin d)}
    (hu : Orthonormal ℝ u) (y : EuclideanSpace ℝ (Fin m)) :
    ‖embedMap u y‖ = ‖y‖ := by
  have hsq : ‖embedMap u y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_embedMap_eq, projMap_embedMap hu,
      real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (embedMap u y), norm_nonneg y]

/-- `U y` is orthogonal to `(I - U Uᵀ) x`. -/
lemma inner_embedMap_orthComp {m d : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin d)}
    (hu : Orthonormal ℝ u) (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (embedMap u y) (orthComp u x) = 0 := by
  simp only [orthComp, inner_sub_right, inner_embedMap_eq, projMap_embedMap hu, sub_self]

/-- Pythagorean decomposition `‖x‖^2 = ‖Uᵀ x‖^2 + ‖(I - U Uᵀ) x‖^2`. -/
lemma norm_sq_eq_projMap_add_orthComp {m d : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin d)}
    (hu : Orthonormal ℝ u) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ‖projMap u x‖ ^ 2 + ‖orthComp u x‖ ^ 2 := by
  have hsplit : x = embedMap u (projMap u x) + orthComp u x := by
    simp [orthComp]
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, inner_embedMap_orthComp hu, norm_embedMap hu]
  ring

/-- `‖(I - U Uᵀ) x‖ ≤ ‖x‖`. -/
lemma norm_orthComp_le {m d : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin d)}
    (hu : Orthonormal ℝ u) (x : EuclideanSpace ℝ (Fin d)) :
    ‖orthComp u x‖ ≤ ‖x‖ := by
  have hsq := norm_sq_eq_projMap_add_orthComp hu x
  nlinarith [sq_nonneg ‖projMap u x‖, norm_nonneg (orthComp u x), norm_nonneg x]

/-- Orthogonal direct-sum embedding `f_U(x) := f_z(Uᵀ x) + (μ / 2) ‖(I - U Uᵀ) x‖^2`
(Lemma 3.2). -/
noncomputable def embedFunc {m d : ℕ} (μ : ℝ)
    (fz : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fz (projMap u x) + (μ / 2) * ‖orthComp u x‖ ^ 2

/-- Gradient of `embedFunc μ fz u` for an orthonormal family `u`. -/
lemma hasGradientAt_embedFunc {m d : ℕ} {μ : ℝ}
    {fz : EuclideanSpace ℝ (Fin m) → ℝ} (hfz : Differentiable ℝ fz)
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (embedFunc μ fz u)
      (embedMap u (∇ fz (projMap u x)) + μ • orthComp u x) x := by
  have h1 : HasGradientAt (fun y ↦ fz (projMap u y))
      (embedMap u (∇ fz (projMap u x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcomp : HasFDerivAt (fun y ↦ fz (projMap u y))
        ((fderiv ℝ fz (projMap u x)).comp (projMapCLM u)) x :=
      (hfz (projMap u x)).hasFDerivAt.comp x (projMapCLM u).hasFDerivAt
    convert hcomp using 1
    ext v
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (embedMap u (∇ fz (projMap u x)))) v = fderiv ℝ fz (projMap u x) (projMapCLM u v)
    rw [InnerProductSpace.toDual_apply_apply, inner_embedMap_eq, projMapCLM_apply,
      ← toDual_gradient, InnerProductSpace.toDual_apply_apply]
  have h2_half : HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ‖orthComp u y‖ ^ 2) (orthComp u x) x := by
    rw [hasGradientAt_iff_isLittleO]
    have hident : ∀ y : EuclideanSpace ℝ (Fin d),
        (1 / 2 : ℝ) * ‖orthComp u y‖ ^ 2 - (1 / 2 : ℝ) * ‖orthComp u x‖ ^ 2 -
          inner ℝ (orthComp u x) (y - x) = (1 / 2 : ℝ) * ‖orthComp u (y - x)‖ ^ 2 := by
      intro y
      have hsplit : orthComp u y = orthComp u x + orthComp u (y - x) := by
        rw [orthComp_sub]
        abel
      have hinner : inner ℝ (orthComp u x) (y - x) =
          inner ℝ (orthComp u x) (orthComp u (y - x)) := by
        have hdecomp : y - x = embedMap u (projMap u (y - x)) + orthComp u (y - x) := by
          simp [orthComp]
        have hzero : inner ℝ (orthComp u x) (embedMap u (projMap u (y - x))) = 0 := by
          rw [real_inner_comm]
          exact inner_embedMap_orthComp hu _ _
        conv_lhs => rw [hdecomp]
        rw [inner_add_right, hzero, zero_add]
      rw [hsplit, norm_add_sq_real, hinner]
      ring
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [(Asymptotics.isLittleO_iff.mp (isLittleO_const_mul_norm_sub_sq (1 / 2) x)) hε]
      with y hy
    rw [hident y]
    have hle : (1 / 2 : ℝ) * ‖orthComp u (y - x)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
      have hn := norm_orthComp_le hu (y - x)
      have hsq : ‖orthComp u (y - x)‖ ^ 2 ≤ ‖y - x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      linarith
    rw [Real.norm_of_nonneg (by positivity)]
    rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 by positivity)] at hy
    exact hle.trans hy
  have h2 : HasGradientAt (fun y ↦ (μ / 2) * ‖orthComp u y‖ ^ 2) (μ • orthComp u x) x := by
    have hmul := hasGradientAt_const_mul h2_half μ
    convert hmul using 1
    funext y
    ring
  exact hasGradientAt_add h1 h2

lemma gradient_embedFunc {m d : ℕ} {μ : ℝ}
    {fz : EuclideanSpace ℝ (Fin m) → ℝ} (hfz : Differentiable ℝ fz)
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (embedFunc μ fz u) x = embedMap u (∇ fz (projMap u x)) + μ • orthComp u x :=
  (hasGradientAt_embedFunc hfz hu x).gradient

/-- The embedded function `f_U` belongs to `ℱ_{μ,L}(ℝ^d)`. -/
lemma embedFunc_isSmoothStronglyConvex {m d : ℕ} {μ L : ℝ}
    (hμ0 : 0 ≤ μ) (hμL : μ ≤ L)
    {fz : EuclideanSpace ℝ (Fin m) → ℝ} (hfz : IsSmoothStronglyConvex μ L fz)
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u) :
    IsSmoothStronglyConvex μ L (embedFunc μ fz u) where
  differentiable x := (hasGradientAt_embedFunc hfz.differentiable hu x).differentiableAt
  strongConvex := by
    rw [strongConvexOn_iff_convex]
    have hconv : ConvexOn ℝ Set.univ (fun y ↦ fz y - (μ / 2) * ‖y‖ ^ 2) :=
      strongConvexOn_iff_convex.mp hfz.strongConvex
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hcancel : ∀ z : EuclideanSpace ℝ (Fin d),
        embedFunc μ fz u z - (μ / 2) * ‖z‖ ^ 2 =
          fz (projMap u z) - (μ / 2) * ‖projMap u z‖ ^ 2 := by
      intro z
      simp only [embedFunc, norm_sq_eq_projMap_add_orthComp hu z]
      ring
    dsimp only
    rw [hcancel, hcancel, hcancel, projMap_add, projMap_smul, projMap_smul]
    exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  lipschitzGrad x y := by
    rw [gradient_embedFunc hfz.differentiable hu x, gradient_embedFunc hfz.differentiable hu y]
    have hdiff : (embedMap u (∇ fz (projMap u x)) + μ • orthComp u x) -
        (embedMap u (∇ fz (projMap u y)) + μ • orthComp u y) =
        embedMap u (∇ fz (projMap u x) - ∇ fz (projMap u y)) + μ • orthComp u (x - y) := by
      rw [embedMap_sub, orthComp_sub, smul_sub]
      abel
    rw [hdiff]
    have hsq : ‖embedMap u (∇ fz (projMap u x) - ∇ fz (projMap u y)) +
        μ • orthComp u (x - y)‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, inner_embedMap_orthComp hu,
        norm_embedMap hu, norm_smul, Real.norm_of_nonneg hμ0]
      have hlip := hfz.lipschitzGrad (projMap u x) (projMap u y)
      rw [← projMap_sub] at hlip
      have hlip_sq : ‖∇ fz (projMap u x) - ∇ fz (projMap u y)‖ ^ 2 ≤
          L ^ 2 * ‖projMap u (x - y)‖ ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        rwa [mul_pow] at h
      have hμ_sq : μ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hμ0 hμL 2
      have horth_sq : μ ^ 2 * ‖orthComp u (x - y)‖ ^ 2 ≤ L ^ 2 * ‖orthComp u (x - y)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hμ_sq (sq_nonneg _)
      have hpyth := norm_sq_eq_projMap_add_orthComp hu (x - y)
      rw [mul_pow μ, mul_pow L, hpyth]
      linarith
    have hL0 : 0 ≤ L := hμ0.trans hμL
    nlinarith [norm_nonneg (embedMap u (∇ fz (projMap u x) - ∇ fz (projMap u y)) +
      μ • orthComp u (x - y)), mul_nonneg hL0 (norm_nonneg (x - y))]

/-- `U x_*` is a global minimizer of `f_U` with value `f_z(x_*)`. -/
lemma embedFunc_isMinimizer {m d : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    {fz : EuclideanSpace ℝ (Fin m) → ℝ}
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : IsMinimizer fz xStar) :
    IsMinimizer (embedFunc μ fz u) (embedMap u xStar) := by
  intro x
  have hval : embedFunc μ fz u (embedMap u xStar) = fz xStar := by
    simp [embedFunc, orthComp, projMap_embedMap hu]
  rw [hval]
  simp only [embedFunc]
  have h1 := hxStar (projMap u x)
  have h2 : 0 ≤ (μ / 2) * ‖orthComp u x‖ ^ 2 := by positivity
  linarith

/-- Given `k` vectors in `ℝ^d` and `r` with `k + r ≤ d`, there exists an orthonormal family of `r`
vectors orthogonal to all `k` given vectors. -/
lemma exists_orthonormal_orthogonal_to {d k r : ℕ} (hkr : k + r ≤ d)
    (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    ∃ w : Fin r → EuclideanSpace ℝ (Fin d),
      Orthonormal ℝ w ∧ ∀ i : Fin r, ∀ j : Fin k, inner ℝ (w i) (v j) = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range v)
  have hS_le : Module.finrank ℝ S ≤ k := by
    classical
    calc Module.finrank ℝ S
        ≤ (Set.range v).toFinset.card := finrank_span_le_card (Set.range v)
      _ = (Finset.univ.image v).card := by simp [Set.toFinset_range]
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = k := Fintype.card_fin k
  have hsum : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = d := by
    rw [S.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
  have hr_le : r ≤ Module.finrank ℝ Sᗮ := by omega
  let b := stdOrthonormalBasis ℝ Sᗮ
  refine ⟨fun i ↦ (b ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩ : EuclideanSpace ℝ (Fin d)), ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    have h := (orthonormal_iff_ite.mp b.orthonormal)
      ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩ ⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩
    simpa [Submodule.coe_inner, Fin.ext_iff] using h
  · intro i j
    have hmem : v j ∈ S := Submodule.subset_span ⟨j, rfl⟩
    have horth : (b ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩ : EuclideanSpace ℝ (Fin d)) ∈ Sᗮ :=
      (b ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩).2
    rw [real_inner_comm]
    exact horth (v j) hmem

/-- Internal state of the resisting oracle after `t ≤ N` queries (Lemma 3.2). -/
private structure ResistingState (N d : ℕ) (t : ℕ) where
  u : Fin t → EuclideanSpace ℝ (Fin d)
  ξ : Fin t → EuclideanSpace ℝ (Fin d)
  ans : Fin t → OracleAnswer d
  hon : Orthonormal ℝ u
  horth : ∀ (i j : Fin t), j.val ≤ i.val → inner ℝ (u i) (ξ j) = 0
  hξ0 : ∀ (h : 0 < t), ξ ⟨0, h⟩ = 0

/-- Partial coordinate projection using only the first `k` orthonormal vectors `u`. -/
private noncomputable def partialProj {m d k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦
    if hj : j.val < k then inner ℝ (u ⟨j.val, hj⟩) x else 0

private lemma partialProj_mem_revealedSubspace {m d k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    partialProj (m := m) u x ∈ revealedSubspace m k := by
  intro i hi
  simp [partialProj, Nat.not_lt.mpr hi]

/-- Inductive construction of the resisting oracle's `t`-step transcript for `t ≤ N`. -/
private lemma exists_resistingState {m d N : ℕ} (hNm : N ≤ m) (hd : m + N ≤ d)
    (μ : ℝ) (fz : EuclideanSpace ℝ (Fin m) → ℝ)
    (M : FirstOrderMethod N d) :
    ∀ (t : ℕ) (ht : t ≤ N),
      ∃ s : ResistingState N d t,
        (∀ (k : ℕ) (hk : k < t),
          s.ξ ⟨k, hk⟩ =
            if h0 : k = 0 then 0
            else M.nextQuery k (Nat.pos_of_ne_zero h0) (lt_of_lt_of_le hk ht) 0
              (fun j : Fin k ↦ s.ans ⟨j.val, lt_trans j.isLt hk⟩)) ∧
        (∀ (k : ℕ) (hk : k < t),
          let uk : Fin k → EuclideanSpace ℝ (Fin d) :=
            fun j ↦ s.u ⟨j.val, lt_trans j.isLt hk⟩
          let uk1 : Fin (k + 1) → EuclideanSpace ℝ (Fin d) :=
            fun j ↦ s.u ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
          let yk := partialProj (m := m) uk (s.ξ ⟨k, hk⟩)
          let rk := s.ξ ⟨k, hk⟩ - ∑ j : Fin k, inner ℝ (uk j) (s.ξ ⟨k, hk⟩) • uk j
          s.ans ⟨k, hk⟩ =
            (fz yk + (μ / 2) * ‖rk‖ ^ 2,
              (∑ j : Fin (k + 1),
                (∇ fz yk) ⟨j.val, lt_of_lt_of_le j.isLt (le_trans (lt_of_lt_of_le hk ht) hNm)⟩ •
                  uk1 j) + μ • rk))
  | 0, _ => by
      refine ⟨⟨Fin.elim0, Fin.elim0, Fin.elim0, ?_, fun i ↦ i.elim0, fun h ↦ absurd h (by omega)⟩,
        fun _ hk ↦ absurd hk (by omega), fun _ hk ↦ absurd hk (by omega)⟩
      rw [orthonormal_iff_ite]
      intro i
      exact i.elim0
  | k + 1, hk1 => by
      have hkN : k < N := hk1
      obtain ⟨prev, hprevξ, hprevAns⟩ :=
        exists_resistingState hNm hd μ fz M k (Nat.le_of_succ_le hk1)
      let ξk : EuclideanSpace ℝ (Fin d) :=
        if h0 : k = 0 then 0 else M.nextQuery k (Nat.pos_of_ne_zero h0) hkN 0 prev.ans
      let avoid : Fin (k + k) → EuclideanSpace ℝ (Fin d) := fun i ↦
        if hi : i.val < k then prev.u ⟨i.val, hi⟩
        else
          let idx := i.val - k + 1
          if hlt : idx < k then prev.ξ ⟨idx, hlt⟩ else ξk
      have hdim : (k + k) + 1 ≤ d := by omega
      obtain ⟨w, hwon, hworth⟩ := exists_orthonormal_orthogonal_to hdim avoid
      let uk_vec : EuclideanSpace ℝ (Fin d) := w 0
      have huk_norm : ‖uk_vec‖ = 1 := hwon.1 0
      have huk_u : ∀ j : Fin k, inner ℝ uk_vec (prev.u j) = 0 := by
        intro j
        have h := hworth 0 ⟨j.val, by omega⟩
        have havoid : avoid ⟨j.val, by omega⟩ = prev.u j := by
          dsimp only [avoid]
          simp only [j.isLt, ↓reduceDIte]
        rwa [havoid] at h
      have huk_ξprev : ∀ j : Fin k, inner ℝ uk_vec (prev.ξ j) = 0 := by
        intro j
        by_cases hj0 : j.val = 0
        · have hjpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) j.isLt
          have hjeq : j = ⟨0, hjpos⟩ := Fin.ext hj0
          rw [hjeq, prev.hξ0 hjpos, inner_zero_right]
        · have h := hworth 0 ⟨k + (j.val - 1), by omega⟩
          have havoid : avoid ⟨k + (j.val - 1), by omega⟩ = prev.ξ j := by
            dsimp only [avoid]
            split_ifs with h1 h2
            · omega
            · congr 1; exact Fin.ext (by dsimp only; omega)
            · omega
          rwa [havoid] at h
      have huk_ξk : inner ℝ uk_vec ξk = 0 := by
        by_cases hk0 : k = 0
        · simp [ξk, hk0]
        · have h := hworth 0 ⟨k + (k - 1), by omega⟩
          have havoid : avoid ⟨k + (k - 1), by omega⟩ = ξk := by
            dsimp only [avoid]
            split_ifs with h1 h2
            · omega
            · omega
            · rfl
          rwa [havoid] at h
      let u' : Fin (k + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc prev.u uk_vec
      let ξ' : Fin (k + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc prev.ξ ξk
      let yk := partialProj (m := m) prev.u ξk
      let rk := ξk - ∑ j : Fin k, inner ℝ (prev.u j) ξk • prev.u j
      let ansk : OracleAnswer d :=
        (fz yk + (μ / 2) * ‖rk‖ ^ 2,
          (∑ j : Fin (k + 1),
            (∇ fz yk) ⟨j.val, lt_of_lt_of_le j.isLt (le_trans hkN hNm)⟩ • u' j) + μ • rk)
      let ans' : Fin (k + 1) → OracleAnswer d := Fin.snoc prev.ans ansk
      have hon' : Orthonormal ℝ u' := by
        rw [orthonormal_iff_ite]
        intro i j
        refine Fin.lastCases ?_ (fun i0 ↦ ?_) i
        · refine Fin.lastCases ?_ (fun j0 ↦ ?_) j
          · simp [u', huk_norm]
          · simp [u', huk_u j0, (Fin.castSucc_lt_last j0).ne']
        · refine Fin.lastCases ?_ (fun j0 ↦ ?_) j
          · rw [real_inner_comm]
            simp [u', huk_u i0, (Fin.castSucc_lt_last i0).ne]
          · have h := (orthonormal_iff_ite.mp prev.hon) i0 j0
            simpa [u', Fin.castSucc_inj] using h
      have horth' : ∀ (i j : Fin (k + 1)), j.val ≤ i.val → inner ℝ (u' i) (ξ' j) = 0 := by
        intro i j
        refine Fin.lastCases ?_ (fun i0 ↦ ?_) i
        · refine Fin.lastCases ?_ (fun j0 ↦ ?_) j
          · intro _; simp [u', ξ', huk_ξk]
          · intro _; simp [u', ξ', huk_ξprev j0]
        · refine Fin.lastCases ?_ (fun j0 ↦ ?_) j
          · intro hji
            simp only [Fin.val_last, Fin.val_castSucc] at hji
            omega
          · intro hji
            simp only [Fin.val_castSucc] at hji
            simpa [u', ξ'] using prev.horth i0 j0 hji
      have hξ0' : ∀ (h : 0 < k + 1), ξ' ⟨0, h⟩ = 0 := by
        intro h
        by_cases hk0 : k = 0
        · subst hk0
          change ξ' (Fin.last 0) = 0
          rw [show ξ' (Fin.last 0) = ξk from Fin.snoc_last _ _]
          simp [ξk]
        · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
          change ξ' (⟨0, hkpos⟩ : Fin k).castSucc = 0
          rw [show ξ' (⟨0, hkpos⟩ : Fin k).castSucc = prev.ξ ⟨0, hkpos⟩ from
            Fin.snoc_castSucc _ _ _]
          exact prev.hξ0 hkpos
      have hu_lt : ∀ (r : ℕ) (hr : r ≤ k),
          (fun j : Fin r ↦ u' ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_succ_of_le hr)⟩) =
            (fun j : Fin r ↦ prev.u ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) := by
        intro r hr
        funext j
        change u' (⟨j.val, lt_of_lt_of_le j.isLt hr⟩ : Fin k).castSucc = _
        exact Fin.snoc_castSucc _ _ _
      have hans_lt : ∀ (r : ℕ) (hr : r ≤ k),
          (fun j : Fin r ↦ ans' ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_succ_of_le hr)⟩) =
            (fun j : Fin r ↦ prev.ans ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) := by
        intro r hr
        funext j
        change ans' (⟨j.val, lt_of_lt_of_le j.isLt hr⟩ : Fin k).castSucc = _
        exact Fin.snoc_castSucc _ _ _
      refine ⟨⟨u', ξ', ans', hon', horth', hξ0'⟩, ?_, ?_⟩
      · intro r hr
        by_cases hrk : r < k
        · change ξ' (⟨r, hrk⟩ : Fin k).castSucc = _
          simp only [ξ', Fin.snoc_castSucc, hprevξ r hrk]
          split_ifs with h0
          · rfl
          · congr 1
            exact (hans_lt r (le_of_lt hrk)).symm
        · have hreq : r = k := by omega
          subst hreq
          change ξ' (Fin.last r) = _
          simp only [ξ', Fin.snoc_last]
          dsimp only [ξk]
          split_ifs with h0
          · rfl
          · congr 1
            exact (hans_lt r le_rfl).symm
      · intro r hr
        by_cases hrk : r < k
        · change ans' (⟨r, hrk⟩ : Fin k).castSucc = _
          simp only [ans', Fin.snoc_castSucc, hprevAns r hrk]
          have hξ_eq : ξ' ⟨r, hr⟩ = prev.ξ ⟨r, hrk⟩ := by
            change ξ' (⟨r, hrk⟩ : Fin k).castSucc = _
            exact Fin.snoc_castSucc _ _ _
          have hu1 := hu_lt r (le_of_lt hrk)
          have hu2 := hu_lt (r + 1) hrk
          have hu1_pt : ∀ j : Fin r,
              u' ⟨j.val, lt_trans j.isLt hr⟩ = prev.u ⟨j.val, lt_trans j.isLt hrk⟩ :=
            fun j ↦ congrFun hu1 j
          have hu2_pt : ∀ j : Fin (r + 1),
              u' ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ = prev.u ⟨j.val, lt_of_lt_of_le j.isLt hrk⟩ :=
            fun j ↦ congrFun hu2 j
          rw [hξ_eq]
          simp only [hu1_pt, hu2_pt]
        · have hreq : r = k := by omega
          subst hreq
          change ans' (Fin.last r) = _
          simp only [ans', Fin.snoc_last]
          have hξ_eq : ξ' ⟨r, hr⟩ = ξk := by
            change ξ' (Fin.last r) = _
            exact Fin.snoc_last _ _
          have hu1 : (fun j : Fin r ↦ u' ⟨j.val, lt_trans j.isLt hr⟩) = prev.u := by
            simpa using hu_lt r le_rfl
          have hu1_pt : ∀ j : Fin r, u' ⟨j.val, lt_trans j.isLt hr⟩ = prev.u j :=
            fun j ↦ congrFun hu1 j
          dsimp only [ansk, yk, rk]
          rw [hξ_eq, hu1]
          simp only [hu1_pt]

/-- Lemma 3.2 (`L:zero-chain-reduction`): Weighted zero-chain reduction.

If `1 ≤ N ≤ m`, `d ≥ m + N`, `f_z ∈ ℱ_{μ,L}(ℝ^m)` is a first-order zero-chain of length `N`
attaining its minimum at `x_*` and satisfying the weighted initial budget at `0`, then any lower
bound `c ≤ f_z(x) - f_z(x_*)` over `x ∈ S_{N-1}` is a lower bound on the `N`-query deterministic
minimax risk over `𝒫^{μ,L}_{w,R}(ℝ^d)`. -/
theorem zero_chain_reduction
    {m d N : ℕ} (hN : 1 ≤ N) (hNm : N ≤ m) (hd : m + N ≤ d)
    {μ L : ℝ} (hμ0 : 0 ≤ μ) (hμL : μ ≤ L)
    {w : WeightVector} {R : ℝ}
    {fz : EuclideanSpace ℝ (Fin m) → ℝ}
    (hfz : IsSmoothStronglyConvex μ L fz)
    (hzc : IsFirstOrderZeroChain N fz)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : IsMinimizer fz xStar)
    (hbudget : w.x * ‖xStar‖ ^ 2
      + (2 * w.f / L) * (fz 0 - fz xStar)
      + (w.g / L ^ 2) * ‖∇ fz 0‖ ^ 2 ≤ R ^ 2)
    {c : ℝ} (hc : ∀ x ∈ revealedSubspace m N, c ≤ fz x - fz xStar) :
    (c : EReal) ≤ minimaxRisk N (weightedClass μ L w R d) := by
  refine le_iInf fun M ↦ ?_
  -- Step 1: Run the resisting oracle for `N` steps.
  obtain ⟨st, hstξ, hstAns⟩ := exists_resistingState hNm hd μ fz M N le_rfl
  let ξout : EuclideanSpace ℝ (Fin d) := M.output 0 st.ans
  -- Step 2: Complete `st.u` with `m - N` orthonormal vectors orthogonal to
  -- `{u_0, ..., u_{N-1}} ∪ {ξ_1, ..., ξ_{N-1}, ξout}` (`2 * N` vectors).
  let avoid : Fin (N + N) → EuclideanSpace ℝ (Fin d) := fun i ↦
    if hi : i.val < N then st.u ⟨i.val, hi⟩
    else
      let idx := i.val - N + 1
      if hlt : idx < N then st.ξ ⟨idx, hlt⟩ else ξout
  have hdim : (N + N) + (m - N) ≤ d := by omega
  obtain ⟨w_rem, hw_on, hw_orth⟩ := exists_orthonormal_orthogonal_to hdim avoid
  let U : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦
    if hj : j.val < N then st.u ⟨j.val, hj⟩ else w_rem ⟨j.val - N, by omega⟩
  have hU_on : Orthonormal ℝ U := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [U]
    by_cases hi : i.val < N <;> by_cases hj : j.val < N
    · simp only [hi, hj, ↓reduceDIte]
      have h := (orthonormal_iff_ite.mp st.hon) ⟨i.val, hi⟩ ⟨j.val, hj⟩
      simpa [Fin.ext_iff] using h
    · simp only [hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun heq ↦ hj (heq ▸ hi)
      simp only [hne, ↓reduceIte]
      rw [real_inner_comm]
      have h := hw_orth ⟨j.val - N, by omega⟩ ⟨i.val, by omega⟩
      have havoid : avoid ⟨i.val, by omega⟩ = st.u ⟨i.val, hi⟩ := by
        dsimp only [avoid]
        simp only [hi, ↓reduceDIte]
      rwa [havoid] at h
    · simp only [hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun heq ↦ hi (heq ▸ hj)
      simp only [hne, ↓reduceIte]
      have h := hw_orth ⟨i.val - N, by omega⟩ ⟨j.val, by omega⟩
      have havoid : avoid ⟨j.val, by omega⟩ = st.u ⟨j.val, hj⟩ := by
        dsimp only [avoid]
        simp only [hj, ↓reduceDIte]
      rwa [havoid] at h
    · simp only [hi, hj, ↓reduceDIte]
      have h := (orthonormal_iff_ite.mp hw_on) ⟨i.val - N, by omega⟩ ⟨j.val - N, by omega⟩
      have hiff : (⟨i.val - N, by omega⟩ : Fin (m - N)) = ⟨j.val - N, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]
        omega
      simpa [hiff] using h
  have hU_orth_ξ : ∀ (j : Fin m) (k : Fin N), k.val ≤ j.val → inner ℝ (U j) (st.ξ k) = 0 := by
    intro j k hkj
    dsimp only [U]
    split_ifs with hj
    · exact st.horth ⟨j.val, hj⟩ k hkj
    · by_cases hk0 : k.val = 0
      · have hkeq : k = ⟨0, hN⟩ := Fin.ext hk0
        rw [hkeq, st.hξ0 hN, inner_zero_right]
      · have h := hw_orth ⟨j.val - N, by omega⟩ ⟨N + (k.val - 1), by omega⟩
        have havoid : avoid ⟨N + (k.val - 1), by omega⟩ = st.ξ k := by
          dsimp only [avoid]
          split_ifs with h1 h2
          · omega
          · congr 1; exact Fin.ext (by dsimp only; omega)
          · omega
        rwa [havoid] at h
  have hU_orth_out : ∀ j : Fin m, N ≤ j.val → inner ℝ (U j) ξout = 0 := by
    intro j hj
    dsimp only [U]
    have hnot : ¬(j.val < N) := Nat.not_lt.mpr hj
    simp only [hnot, ↓reduceDIte]
    have h := hw_orth ⟨j.val - N, by omega⟩ ⟨N + (N - 1), by omega⟩
    have havoid : avoid ⟨N + (N - 1), by omega⟩ = ξout := by
      dsimp only [avoid]
      split_ifs with h1 h2
      · omega
      · omega
      · rfl
    rwa [havoid] at h
  -- Step 3: Verify `⟨f_U, 0⟩ ∈ weightedClass μ L w R d`.
  let fU := embedFunc μ fz U
  have hfU_ssc : IsSmoothStronglyConvex μ L fU :=
    embedFunc_isSmoothStronglyConvex hμ0 hμL hfz hU_on
  have hfU_min : IsMinimizer fU (embedMap U xStar) :=
    embedFunc_isMinimizer hμ0 hU_on hxStar
  have hp_mem : ProblemInstance.mk fU 0 ∈ weightedClass μ L w R d := by
    refine ⟨hfU_ssc, embedMap U xStar, hfU_min, ?_⟩
    dsimp only
    have hdist : ‖(0 : EuclideanSpace ℝ (Fin d)) - embedMap U xStar‖ = ‖xStar‖ := by
      rw [zero_sub, norm_neg, norm_embedMap hU_on]
    have hf0_0 : fU 0 = fz 0 := by
      simp [fU, embedFunc, projMap_zero, orthComp_zero]
    have hf0_min : fU (embedMap U xStar) = fz xStar := by
      simp [fU, embedFunc, orthComp, projMap_embedMap hU_on]
    have hgrad0 : ‖∇ fU 0‖ = ‖∇ fz 0‖ := by
      rw [gradient_embedFunc hfz.differentiable hU_on 0, projMap_zero, orthComp_zero, smul_zero,
        add_zero, norm_embedMap hU_on]
    rw [hdist, hf0_0, hf0_min, hgrad0]
    exact hbudget
  -- Step 4: Show the resisting oracle answers coincide with `firstOrderOracle fU` at every `ξ_k`.
  have horacle_eq : ∀ (k : ℕ) (hk : k < N),
      firstOrderOracle fU (st.ξ ⟨k, hk⟩) = st.ans ⟨k, hk⟩ := by
    intro k hk
    rw [hstAns k hk]
    set uk : Fin k → EuclideanSpace ℝ (Fin d) := fun j ↦ st.u ⟨j.val, lt_trans j.isLt hk⟩
    set yk := partialProj (m := m) uk (st.ξ ⟨k, hk⟩)
    set rk := st.ξ ⟨k, hk⟩ - ∑ j : Fin k, inner ℝ (uk j) (st.ξ ⟨k, hk⟩) • uk j
    have hproj : projMap U (st.ξ ⟨k, hk⟩) = yk := by
      ext j
      simp only [projMap, yk, partialProj]
      split_ifs with hj
      · simp [U, uk, lt_trans hj hk]
      · exact hU_orth_ξ j ⟨k, hk⟩ (Nat.le_of_not_lt hj)
    have horth : orthComp U (st.ξ ⟨k, hk⟩) = rk := by
      simp only [orthComp, rk]
      congr 1
      simp only [embedMap, projMap]
      have hsum_eq :
          (∑ j : Fin m, inner ℝ (U j) (st.ξ ⟨k, hk⟩) • U j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k),
            inner ℝ (U j) (st.ξ ⟨k, hk⟩) • U j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hU_orth_ξ j ⟨k, hk⟩ (Nat.le_of_not_lt hj), zero_smul]
      rw [hsum_eq]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le (lt_trans j.isLt hk) hNm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
        (fun j hj ↦ ?_)
      have hlt : j.val < k := (Finset.mem_filter.mp hj).2
      simp [U, uk, lt_trans hlt hk]
    have hgrad_sum :
        embedMap U (∇ fz yk) =
          ∑ j : Fin (k + 1),
            (∇ fz yk) ⟨j.val, lt_of_lt_of_le j.isLt (le_trans hk hNm)⟩ •
              st.u ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
      have hgrad_sub : ∇ fz yk ∈ revealedSubspace m (k + 1) :=
        hzc k hk yk (partialProj_mem_revealedSubspace _ _)
      simp only [embedMap]
      have hsum_eq :
          (∑ j : Fin m, (∇ fz yk) j • U j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k + 1), (∇ fz yk) j • U j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hgrad_sub j (Nat.le_of_not_lt hj), zero_smul]
      rw [hsum_eq]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt (le_trans hk hNm)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
        (fun j hj ↦ ?_)
      have hlt : j.val < k + 1 := (Finset.mem_filter.mp hj).2
      simp [U, lt_of_lt_of_le hlt hk]
    simp only [firstOrderOracle, fU, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · simp only [embedFunc, hproj, horth]
    · rw [gradient_embedFunc hfz.differentiable hU_on, hproj, horth, hgrad_sum]
  -- Step 5: Consistency induction showing `M.answers` matches `st.ans`.
  have hanswers_eq : ∀ (t : ℕ) (ht : t ≤ N),
      M.answers (firstOrderOracle fU) 0 t ht =
        fun i : Fin t ↦ st.ans ⟨i.val, lt_of_lt_of_le i.isLt ht⟩ := by
    intro t ht
    induction t with
    | zero =>
      funext i
      exact i.elim0
    | succ k ih =>
      have hkN : k < N := ht
      have hih := ih (Nat.le_of_succ_le ht)
      funext i
      refine Fin.lastCases ?_ (fun i0 ↦ ?_) i
      · simp only [FirstOrderMethod.answers, Fin.snoc_last, hih]
        have hqeq : (if h0 : k = 0 then (0 : EuclideanSpace ℝ (Fin d))
            else M.nextQuery k (Nat.pos_of_ne_zero h0) hkN 0
              (fun j : Fin k ↦ st.ans ⟨j.val, lt_trans j.isLt hkN⟩)) = st.ξ ⟨k, hkN⟩ :=
          (hstξ k hkN).symm
        rw [hqeq, horacle_eq k hkN]
        rfl
      · simp only [FirstOrderMethod.answers, Fin.snoc_castSucc, hih]
        rfl
  have hrun_eq : M.run (firstOrderOracle fU) 0 = ξout := by
    simp only [FirstOrderMethod.run, hanswers_eq N le_rfl, ξout]
  -- Step 6: Evaluate suboptimality at `ξout` and conclude.
  have hproj_out : projMap U ξout ∈ revealedSubspace m N := fun j hj ↦ hU_orth_out j hj
  have hsubopt : c ≤ (ProblemInstance.mk fU 0).suboptimality (M.run (firstOrderOracle fU) 0) := by
    rw [ProblemInstance.suboptimality, hrun_eq, minValue_eq_of_isMinimizer hfU_min]
    have hmin_val : fU (embedMap U xStar) = fz xStar := by
      simp [fU, embedFunc, orthComp, projMap_embedMap hU_on]
    rw [hmin_val]
    have h1 := hc (projMap U ξout) hproj_out
    have h2 : 0 ≤ (μ / 2) * ‖orthComp U ξout‖ ^ 2 := by positivity
    simp only [fU, embedFunc]
    linarith
  have hle : ((c : ℝ) : EReal) ≤
      (((ProblemInstance.mk fU 0).suboptimality
        (M.run (firstOrderOracle fU) 0) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr hsubopt
  exact hle.trans (le_biSup (fun p : ProblemInstance d ↦
    ((p.suboptimality (M.run (firstOrderOracle p.f) p.x₀) : ℝ) : EReal)) hp_mem)

end ZeroChainReduction

/-! ### Definitions 3.5, 3.6, 3.8: Admissible chain family and certificate data -/

section ChainFamily

/-- A scalar tuple `𝒞 = ((D_k)_{k=0}^N, (γ_k)_{k=0}^N, (δ_k)_{k=0}^{N-1})` parametrizing a
candidate hard function on `ℝ^{N+1}` (Definition 3.5). -/
structure ChainTuple (N : ℕ) where
  D : Fin (N + 1) → ℝ
  γ : Fin (N + 1) → ℝ
  δ : Fin N → ℝ

/-- Target minimizer `x̃_* := -∑_{ℓ=0}^N D_ℓ e_ℓ ∈ ℝ^{N+1}` (Definition 3.5, Eq. (3.7)). -/
def chainMinimizer {N : ℕ} (C : ChainTuple N) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun l : Fin (N + 1) ↦ -C.D l

/-- Chain point `x̃_i := -∑_{ℓ=0}^{i-1} δ_ℓ e_ℓ ∈ ℝ^{N+1}` (Definition 3.5, Eq. (3.7)). -/
def chainPoint {N : ℕ} (C : ChainTuple N) (i : Fin (N + 1)) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun l : Fin (N + 1) ↦
    if h : l.val < i.val then -C.δ ⟨l.val, lt_of_lt_of_le h (Nat.lt_succ_iff.mp i.isLt)⟩ else 0

/-- Site offset `t_i` for `i ∈ {0, ..., N, *}` represented via `Option (Fin (N + 1))`
(Definition 3.5, Eq. (3.8)):
* `some i` gives `t_i = q ∑_{ℓ=0}^{i-1} δ_ℓ e_ℓ + γ_i e_i`,
* `none` gives `t_* = q ∑_{ℓ=0}^N D_ℓ e_ℓ`. -/
def chainOffset {N : ℕ} (q : ℝ) (C : ChainTuple N) :
    Option (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1))
  | some i =>
      WithLp.toLp 2 fun l : Fin (N + 1) ↦
        if h : l.val < i.val then
          q * C.δ ⟨l.val, lt_of_lt_of_le h (Nat.lt_succ_iff.mp i.isLt)⟩
        else if l = i then C.γ i else 0
  | none =>
      WithLp.toLp 2 fun l : Fin (N + 1) ↦ q * C.D l

/-- Polytope site `s_i := (x̃_* + t_i) / (1 - q)` (Definition 3.5, Eq. (3.9)). -/
noncomputable def chainSite {N : ℕ} (q : ℝ) (C : ChainTuple N)
    (i : Option (Fin (N + 1))) : EuclideanSpace ℝ (Fin (N + 1)) :=
  (1 - q)⁻¹ • (chainMinimizer C + chainOffset q C i)

/-- Site polytope `K_𝒞 := conv{s_i : i ∈ {0, ..., N, *}}` (Definition 3.5, Eq. (3.9)). -/
noncomputable def chainPolytope {N : ℕ} (q : ℝ) (C : ChainTuple N) :
    Set (EuclideanSpace ℝ (Fin (N + 1))) :=
  convexHull ℝ (Set.range (chainSite q C))

lemma chainPolytope_nonempty {N : ℕ} (q : ℝ) (C : ChainTuple N) :
    (chainPolytope q C).Nonempty :=
  convexHull_range_nonempty (chainSite q C)

lemma chainPolytope_isComplete {N : ℕ} (q : ℝ) (C : ChainTuple N) :
    IsComplete (chainPolytope q C) :=
  convexHull_range_isComplete (chainSite q C)

lemma chainPolytope_convex {N : ℕ} (q : ℝ) (C : ChainTuple N) :
    Convex ℝ (chainPolytope q C) :=
  convex_convexHull ℝ _

lemma chainSite_mem_chainPolytope {N : ℕ} (q : ℝ) (C : ChainTuple N)
    (i : Option (Fin (N + 1))) :
    chainSite q C i ∈ chainPolytope q C :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

/-- The chain-parametrized candidate function `F_𝒞 : ℝ^{N+1} → ℝ` (Definition 3.5). -/
noncomputable def chainFunc {N : ℕ} (μ L : ℝ) (C : ChainTuple N) :
    EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
  smoothedInterpolant μ L (chainMinimizer C) (chainPolytope (μ / L) C)
    (chainPolytope_nonempty (μ / L) C)
    (chainPolytope_isComplete (μ / L) C)
    (chainPolytope_convex (μ / L) C)

/-- Recursive coefficients `π_k` (`0 ≤ k < N`) used in Definition 3.6 (Eq. (3.13)):
`π_0 = 1`, `π_{k+1} = (π_k γ_k - q D_k) / (γ_k - q δ_k)`. -/
noncomputable def chainPi {N : ℕ} (q : ℝ) (C : ChainTuple N) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      if hk : k < N then
        (chainPi q C k * C.γ ⟨k, Nat.lt_succ_of_lt hk⟩ - q * C.D ⟨k, Nat.lt_succ_of_lt hk⟩) /
          (C.γ ⟨k, Nat.lt_succ_of_lt hk⟩ - q * C.δ ⟨k, hk⟩)
      else 0

/-- Definition 3.6 (`D:admissible-chain`): admissibility conditions on a `ChainTuple N` for
`N ≥ 1` and condition ratio `q ∈ [0, 1)`. -/
structure IsAdmissibleChain {N : ℕ} (hN : 1 ≤ N) (q : ℝ) (C : ChainTuple N) : Prop where
  /-- `D_k > 0` for `0 ≤ k ≤ N` (Eq. (3.11)). -/
  D_pos : ∀ k : Fin (N + 1), 0 < C.D k
  /-- `γ_k > q δ_k` for `0 ≤ k < N` (Eq. (3.11)). -/
  γ_gt_qδ : ∀ k : Fin N, q * C.δ k < C.γ k.castSucc
  /-- `δ_k ≥ 0` for `0 ≤ k < N` (Eq. (3.11)). -/
  δ_nonneg : ∀ k : Fin N, 0 ≤ C.δ k
  /-- `γ_N > 0` (Eq. (3.11)). -/
  γ_last_pos : 0 < C.γ (Fin.last N)
  /-- `γ_N < D_N` (Eq. (3.11)). -/
  γ_last_lt_D : C.γ (Fin.last N) < C.D (Fin.last N)
  /-- Balance condition `(γ_k - q δ_k)(D_k - γ_k) ≥ γ_{k+1} D_{k+1}` (Eq. (3.12)). -/
  balance : ∀ k : Fin N,
    C.γ k.succ * C.D k.succ ≤ (C.γ k.castSucc - q * C.δ k) * (C.D k.castSucc - C.γ k.castSucc)
  /-- Monotonicity `π_{k+1} ≤ π_k` for `0 ≤ k < N - 1` (Eq. (3.14)). -/
  pi_antitone : ∀ k : ℕ, k + 1 < N → chainPi q C (k + 1) ≤ chainPi q C k
  /-- Positivity `π_{N-1} > 0` (Eq. (3.14)). -/
  pi_last_pos : 0 < chainPi q C (N - 1)
  /-- Terminal admissibility `(π_{N-1} γ_{N-1} - q D_{N-1})(D_{N-1} - γ_{N-1}) ≥ q D_N^2`
  (Eq. (3.15)). -/
  terminal :
    q * C.D (Fin.last N) ^ 2 ≤
      (chainPi q C (N - 1) * C.γ ⟨N - 1, by omega⟩ - q * C.D ⟨N - 1, by omega⟩) *
        (C.D ⟨N - 1, by omega⟩ - C.γ ⟨N - 1, by omega⟩)

/-- Certificate value `Φ` (Definition 3.8, Eq. (3.17)). -/
noncomputable def chainPhi {N : ℕ} (q : ℝ) (C : ChainTuple N) : ℝ :=
  C.D (Fin.last N) ^ 2 -
    ((C.D (Fin.last N) - C.γ (Fin.last N)) ^ 2
      + q * ∑ l : Fin N, (C.D l.castSucc - C.δ l) ^ 2) / (1 - q)

/-- Initial squared-distance datum `B_x` (Definition 3.8, Eq. (3.18)). -/
def chainBx {N : ℕ} (C : ChainTuple N) : ℝ :=
  ∑ l : Fin (N + 1), C.D l ^ 2

/-- Initial scaled-suboptimality datum `B_f` (Definition 3.8, Eq. (3.18)). -/
noncomputable def chainBf {N : ℕ} (q : ℝ) (C : ChainTuple N) : ℝ :=
  C.D 0 ^ 2 -
    ((C.D 0 - C.γ 0) ^ 2 + q * ∑ l : Fin N, C.D l.succ ^ 2) / (1 - q)

/-- Initial scaled-gradient datum `B_g` (Definition 3.8, Eq. (3.18)). -/
def chainBg {N : ℕ} (C : ChainTuple N) : ℝ :=
  C.γ 0 ^ 2

/-! ### Elementary identities for `ChainTuple` and `IsAdmissibleChain` -/

lemma qbar_smul_chainSite {N : ℕ} {q : ℝ} (hq1 : q < 1) (C : ChainTuple N)
    (i : Option (Fin (N + 1))) :
    (1 - q) • chainSite q C i = chainMinimizer C + chainOffset q C i := by
  have hne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  simp [chainSite, smul_smul, mul_inv_cancel₀ hne]

lemma qbar_smul_chainSite_sub_minimizer {N : ℕ} {q : ℝ} (hq1 : q < 1) (C : ChainTuple N)
    (i : Option (Fin (N + 1))) :
    (1 - q) • chainSite q C i - chainMinimizer C = chainOffset q C i := by
  rw [qbar_smul_chainSite hq1]
  abel

lemma chainSite_none_eq_minimizer {N : ℕ} {q : ℝ} (hq1 : q < 1) (C : ChainTuple N) :
    chainSite q C none = chainMinimizer C := by
  have hne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  ext l
  simp only [chainSite, chainMinimizer, chainOffset, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul]
  field_simp
  ring

lemma chainMinimizer_mem_chainPolytope {N : ℕ} {q : ℝ} (hq1 : q < 1) (C : ChainTuple N) :
    chainMinimizer C ∈ chainPolytope q C := by
  rw [← chainSite_none_eq_minimizer hq1 C]
  exact chainSite_mem_chainPolytope q C none

/-- Canonical inclusion of `Fin (j.val + 1)` into `Fin (N + 1)` for `j : Fin N`. -/
def castRevealed {N : ℕ} (j : Fin N) (r : Fin (j.val + 1)) : Fin (N + 1) :=
  ⟨r.val, lt_trans r.isLt (Nat.add_lt_add_right j.isLt 1)⟩

@[simp]
lemma castRevealed_val {N : ℕ} (j : Fin N) (r : Fin (j.val + 1)) :
    (castRevealed j r).val = r.val := rfl

namespace IsAdmissibleChain

variable {N : ℕ} {hN : 1 ≤ N} {q : ℝ} {C : ChainTuple N}

lemma γ_pos (hadm : IsAdmissibleChain hN q C) (hq0 : 0 ≤ q) (k : Fin (N + 1)) :
    0 < C.γ k := by
  refine Fin.lastCases hadm.γ_last_pos (fun j ↦ ?_) k
  have h1 : 0 ≤ q * C.δ j := mul_nonneg hq0 (hadm.δ_nonneg j)
  linarith [hadm.γ_gt_qδ j]

lemma γ_lt_D (hadm : IsAdmissibleChain hN q C) (hq0 : 0 ≤ q) (k : Fin (N + 1)) :
    C.γ k < C.D k := by
  refine Fin.lastCases hadm.γ_last_lt_D (fun j ↦ ?_) k
  have hpos_lhs : 0 < C.γ j.succ * C.D j.succ :=
    mul_pos (hadm.γ_pos hq0 j.succ) (hadm.D_pos j.succ)
  have hpos_fac : 0 < C.γ j.castSucc - q * C.δ j := sub_pos.mpr (hadm.γ_gt_qδ j)
  have hbal := hadm.balance j
  nlinarith

lemma pi_le_of_le (hadm : IsAdmissibleChain hN q C) {j k : ℕ} (hjk : j ≤ k) (hk : k < N) :
    chainPi q C k ≤ chainPi q C j := by
  induction k with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    exact le_rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact (hadm.pi_antitone m hk).trans (ih (by omega) (by omega))

lemma pi_pos (hadm : IsAdmissibleChain hN q C) {k : ℕ} (hk : k < N) :
    0 < chainPi q C k :=
  lt_of_lt_of_le hadm.pi_last_pos (hadm.pi_le_of_le (by omega) (by omega))

lemma pi_le_one (hadm : IsAdmissibleChain hN q C) {k : ℕ} (hk : k < N) :
    chainPi q C k ≤ 1 := by
  have h := hadm.pi_le_of_le (Nat.zero_le k) hk
  simpa [chainPi] using h

lemma pi_recurrence_mul (hadm : IsAdmissibleChain hN q C) {k : ℕ} (hk : k < N) :
    chainPi q C k * C.γ ⟨k, Nat.lt_succ_of_lt hk⟩ - q * C.D ⟨k, Nat.lt_succ_of_lt hk⟩ =
      (C.γ ⟨k, Nat.lt_succ_of_lt hk⟩ - q * C.δ ⟨k, hk⟩) * chainPi q C (k + 1) := by
  have hden : C.γ ⟨k, Nat.lt_succ_of_lt hk⟩ - q * C.δ ⟨k, hk⟩ ≠ 0 :=
    (sub_pos.mpr (hadm.γ_gt_qδ ⟨k, hk⟩)).ne'
  simp only [chainPi, hk, ↓reduceDIte]
  field_simp

lemma pi_mul_γ_sub_qD_pos (hadm : IsAdmissibleChain hN q C) (hq0 : 0 ≤ q) (k : Fin N) :
    0 < chainPi q C k.val * C.γ k.castSucc - q * C.D k.castSucc := by
  by_cases hlt : k.val + 1 < N
  · have hrec := hadm.pi_recurrence_mul k.isLt
    change 0 < chainPi q C k.val * C.γ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ -
      q * C.D ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    rw [hrec]
    exact mul_pos (sub_pos.mpr (hadm.γ_gt_qδ k)) (hadm.pi_pos hlt)
  · have hkeq : k.val = N - 1 := by omega
    have hkc : k.castSucc = ⟨N - 1, by omega⟩ := Fin.ext hkeq
    rw [hkeq, hkc]
    rcases hq0.eq_or_lt with rfl | hqpos
    · simp only [zero_mul, sub_zero]
      exact mul_pos hadm.pi_last_pos (hadm.γ_pos le_rfl _)
    · have hterm := hadm.terminal
      have hlhs : 0 < q * C.D (Fin.last N) ^ 2 :=
        mul_pos hqpos (sq_pos_of_pos (hadm.D_pos (Fin.last N)))
      have hfac : 0 < C.D ⟨N - 1, by omega⟩ - C.γ ⟨N - 1, by omega⟩ :=
        sub_pos.mpr (hadm.γ_lt_D hq0 _)
      nlinarith

lemma qD_lt_γ (hadm : IsAdmissibleChain hN q C) (hq0 : 0 ≤ q) (k : Fin N) :
    q * C.D k.castSucc < C.γ k.castSucc := by
  have h1 := hadm.pi_mul_γ_sub_qD_pos hq0 k
  have h2 : chainPi q C k.val * C.γ k.castSucc ≤ C.γ k.castSucc := by
    have hle := hadm.pi_le_one k.isLt
    have hγ := (hadm.γ_pos hq0 k.castSucc).le
    nlinarith
  linarith

end IsAdmissibleChain

end ChainFamily

/-! ### Lemma A.1 (`L:generic-elimination`) and Proposition 3.7 (`P:revealed-face`) -/

section RevealedFace

variable {N : ℕ} {hN : 1 ≤ N} {q : ℝ} {C : ChainTuple N}

/-- Coordinate bounds (Eq. (A.2)) on rescaled sites `q̄ s_i = x̃_* + t_i`:
every coordinate satisfies `(q̄ s_i)_ℓ ≥ -D_ℓ`, and for `k < N`, `(q̄ s_i)_k ≤ -D_k + γ_k`. -/
lemma rescaled_site_coord_bounds (hadm : IsAdmissibleChain hN q C)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (i : Option (Fin (N + 1))) :
    (∀ l : Fin (N + 1), -C.D l ≤ ((1 - q) • chainSite q C i) l) ∧
    (∀ k : Fin N, ((1 - q) • chainSite q C i) k.castSucc ≤ -C.D k.castSucc + C.γ k.castSucc) := by
  rw [qbar_smul_chainSite hq1]
  constructor
  · intro l
    cases i with
    | none =>
      simp only [chainMinimizer, chainOffset, PiLp.add_apply]
      have h : 0 ≤ q * C.D l := mul_nonneg hq0 (hadm.D_pos l).le
      linarith
    | some m =>
      simp only [chainMinimizer, chainOffset, PiLp.add_apply]
      split_ifs with h1 h2
      · have h : 0 ≤ q * C.δ ⟨l.val, lt_of_lt_of_le h1 (Nat.lt_succ_iff.mp m.isLt)⟩ :=
          mul_nonneg hq0 (hadm.δ_nonneg _)
        linarith
      · linarith [(hadm.γ_pos hq0 m).le]
      · linarith
  · intro k
    cases i with
    | none =>
      simp only [chainMinimizer, chainOffset, PiLp.add_apply]
      linarith [hadm.qD_lt_γ hq0 k]
    | some m =>
      simp only [chainMinimizer, chainOffset, PiLp.add_apply]
      split_ifs with h1 h2
      · have hlt := hadm.γ_gt_qδ k
        have hkeq : (⟨k.castSucc.val, lt_of_lt_of_le h1 (Nat.lt_succ_iff.mp m.isLt)⟩ : Fin N) = k :=
          Fin.ext rfl
        rw [hkeq]
        linarith
      · rw [h2]
      · linarith [(hadm.γ_pos hq0 k.castSucc).le]

/-- Adjacent site difference `q̄ (s_{k+1} - s_k) = -(γ_k - q δ_k) e_k + γ_{k+1} e_{k+1}`. -/
lemma qbar_smul_site_step {q : ℝ} (hq1 : q < 1) (C : ChainTuple N) (k : Fin N) (l : Fin (N + 1)) :
    ((1 - q) • (chainSite q C (some k.succ) - chainSite q C (some k.castSucc))) l =
      if l = k.castSucc then -(C.γ k.castSucc - q * C.δ k)
      else if l = k.succ then C.γ k.succ else 0 := by
  rw [smul_sub, qbar_smul_chainSite hq1, qbar_smul_chainSite hq1]
  have hcancel : (chainMinimizer C + chainOffset q C (some k.succ)) -
      (chainMinimizer C + chainOffset q C (some k.castSucc)) =
      chainOffset q C (some k.succ) - chainOffset q C (some k.castSucc) := by abel
  rw [hcancel]
  simp only [chainOffset, PiLp.sub_apply, Fin.val_succ, Fin.val_castSucc]
  by_cases h1 : l.val < k.val
  · have hne1 : l ≠ k.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hne2 : l ≠ k.succ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hlt1 : l.val < k.val + 1 := by omega
    simp only [hne1, hne2, hlt1, h1, ↓reduceDIte, ↓reduceIte]
    have heq : (⟨l.val, lt_of_lt_of_le hlt1 (Nat.lt_succ_iff.mp k.succ.isLt)⟩ : Fin N) =
        ⟨l.val, lt_of_lt_of_le h1 (Nat.lt_succ_iff.mp k.castSucc.isLt)⟩ := Fin.ext rfl
    rw [heq, sub_self]
  · by_cases h2 : l.val = k.val
    · have heq1 : l = k.castSucc := Fin.ext h2
      have hlt1 : l.val < k.val + 1 := by omega
      simp only [hlt1, h1, ↓reduceDIte]
      simp only [heq1, ↓reduceIte]
      have hkeq : (⟨k.castSucc.val, lt_of_lt_of_le (show k.castSucc.val < k.succ.val by simp)
          (Nat.lt_succ_iff.mp k.succ.isLt)⟩ : Fin N) = k := Fin.ext rfl
      rw [hkeq]
      ring
    · by_cases h3 : l.val = k.val + 1
      · have hne1 : l ≠ k.castSucc := fun h ↦ h2 (by simpa using congrArg Fin.val h)
        have heq2 : l = k.succ := Fin.ext h3
        have hlt1 : ¬(l.val < k.val + 1) := by omega
        simp only [hlt1, h1, ↓reduceDIte, hne1, ↓reduceIte]
        simp only [heq2, ↓reduceIte, sub_zero]
      · have hne1 : l ≠ k.castSucc := fun h ↦ h2 (by simpa using congrArg Fin.val h)
        have hne2 : l ≠ k.succ := fun h ↦ h3 (by simpa using congrArg Fin.val h)
        have hlt1 : ¬(l.val < k.val + 1) := by omega
        simp only [hlt1, h1, ↓reduceDIte, hne1, hne2, ↓reduceIte, sub_self]

/-- Lemma A.1(i) (`L:generic-elimination`): `⟪s_{k+1} - s_k, s_i⟫ ≥ 0` for all `k < N` and all
sites `i`. -/
lemma chain_adjacent_transfer (hadm : IsAdmissibleChain hN q C)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (k : Fin N) (i : Option (Fin (N + 1))) :
    0 ≤ inner ℝ (chainSite q C (some k.succ) - chainSite q C (some k.castSucc))
      (chainSite q C i) := by
  have hqbar : 0 < 1 - q := sub_pos.mpr hq1
  suffices h : 0 ≤ inner ℝ ((1 - q) • (chainSite q C (some k.succ) -
      chainSite q C (some k.castSucc))) ((1 - q) • chainSite q C i) by
    rw [real_inner_smul_left, real_inner_smul_right] at h
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hqbar) hqbar
  rw [PiLp.inner_apply]
  have hterm : ∀ l : Fin (N + 1),
      inner ℝ (((1 - q) • (chainSite q C (some k.succ) - chainSite q C (some k.castSucc))) l)
        (((1 - q) • chainSite q C i) l) =
      if l = k.castSucc then
        -(C.γ k.castSucc - q * C.δ k) * ((1 - q) • chainSite q C i) k.castSucc
      else if l = k.succ then
        C.γ k.succ * ((1 - q) • chainSite q C i) k.succ
      else 0 := by
    intro l
    rw [qbar_smul_site_step hq1 C k l, RCLike.inner_apply, conj_trivial]
    split_ifs with h1 h2
    · subst h1; ring
    · subst h2; ring
    · ring
  simp_rw [hterm]
  have hne : k.succ ≠ k.castSucc := by
    intro h
    have := congrArg Fin.val h
    simp [Fin.val_succ, Fin.val_castSucc] at this
  have hsum :
      (∑ l : Fin (N + 1),
        if l = k.castSucc then
          -(C.γ k.castSucc - q * C.δ k) * ((1 - q) • chainSite q C i) k.castSucc
        else if l = k.succ then
          C.γ k.succ * ((1 - q) • chainSite q C i) k.succ
        else 0) =
      -(C.γ k.castSucc - q * C.δ k) * ((1 - q) • chainSite q C i) k.castSucc +
        C.γ k.succ * ((1 - q) • chainSite q C i) k.succ := by
    rw [Finset.sum_ite, Finset.sum_ite]
    simp [Finset.filter_eq', Finset.mem_univ, hne]
  rw [hsum]
  obtain ⟨hlo, hhi⟩ := rescaled_site_coord_bounds hadm hq0 hq1 i
  have h1 := hhi k
  have h2 := hlo k.succ
  have hpos1 : 0 ≤ C.γ k.castSucc - q * C.δ k := (sub_pos.mpr (hadm.γ_gt_qδ k)).le
  have hpos2 : 0 ≤ C.γ k.succ := (hadm.γ_pos hq0 k.succ).le
  have hbal := hadm.balance k
  nlinarith

/-- Convex weights defining the minimizer replacement point `ŝ_j ∈ conv{s_0, ..., s_j}`
(Appendix A.1). -/
noncomputable def replacementWeight (q : ℝ) (C : ChainTuple N) (j : Fin N)
    (r : Fin (j.val + 1)) : ℝ :=
  if r.val < j.val then chainPi q C r.val - chainPi q C (r.val + 1) else chainPi q C j.val

/-- Minimizer replacement point `ŝ_j := ∑_{ℓ=0}^{j-1} (π_ℓ - π_{ℓ+1}) s_ℓ + π_j s_j`
(Appendix A.1). -/
noncomputable def replacementPoint (q : ℝ) (C : ChainTuple N) (j : Fin N) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  ∑ r : Fin (j.val + 1), replacementWeight q C j r • chainSite q C (some (castRevealed j r))

lemma replacementWeight_nonneg (hadm : IsAdmissibleChain hN q C) (j : Fin N)
    (r : Fin (j.val + 1)) :
    0 ≤ replacementWeight q C j r := by
  dsimp only [replacementWeight]
  split_ifs with h
  · exact sub_nonneg.mpr (hadm.pi_antitone r.val (by omega))
  · exact (hadm.pi_pos j.isLt).le

/-- Partial tail sum of `replacementWeight` telescopes: for `a ≤ j`,
`∑ r with a ≤ r ≤ j, w_j(r) = π_a`. -/
lemma sum_replacementWeight_tail (q : ℝ) (C : ChainTuple N) :
    ∀ (m : ℕ) (hm : m < N) (a : ℕ), a ≤ m →
      (∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ a ≤ r.val),
        replacementWeight q C ⟨m, hm⟩ r) = chainPi q C a
  | 0, hm, a, ha => by
    have ha0 : a = 0 := by omega
    subst ha0
    simp [replacementWeight]
  | m + 1, hm, a, ha => by
    have hsplit := Fin.sum_univ_castSucc
      (f := fun r : Fin (m + 2) ↦
        if a ≤ r.val then replacementWeight q C ⟨m + 1, hm⟩ r else 0)
    rw [← Finset.sum_filter] at hsplit
    rw [hsplit]
    simp only [replacementWeight, Fin.val_last, lt_self_iff_false, ↓reduceIte, ha]
    by_cases ham : a ≤ m
    · have ih := sum_replacementWeight_tail q C m (Nat.lt_of_succ_lt hm) a ham
      have hcast :
          (∑ r : Fin (m + 1),
            if a ≤ r.castSucc.val then
              if r.castSucc.val < m + 1 then
                chainPi q C r.castSucc.val - chainPi q C (r.castSucc.val + 1)
              else chainPi q C (m + 1)
            else 0) =
          (∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ a ≤ r.val),
            replacementWeight q C ⟨m, Nat.lt_of_succ_lt hm⟩ r) - chainPi q C (m + 1) := by
        rw [Finset.sum_filter]
        have hstep :
            (∑ r : Fin (m + 1),
              if a ≤ r.val then
                chainPi q C r.val - chainPi q C (r.val + 1)
              else 0) -
            (∑ r : Fin (m + 1),
              if a ≤ r.val then replacementWeight q C ⟨m, Nat.lt_of_succ_lt hm⟩ r else 0) =
            -chainPi q C (m + 1) := by
          rw [← Finset.sum_sub_distrib]
          have hpt : ∀ r : Fin (m + 1),
              (if a ≤ r.val then chainPi q C r.val - chainPi q C (r.val + 1) else 0) -
                (if a ≤ r.val then replacementWeight q C ⟨m, Nat.lt_of_succ_lt hm⟩ r else 0) =
              if r = Fin.last m then -chainPi q C (m + 1) else 0 := by
            intro r
            by_cases hrl : r = Fin.last m
            · subst hrl
              simp [replacementWeight, ham]
            · have hrlt : r.val < m := by
                have hne : r.val ≠ m := fun h ↦ hrl (Fin.ext h)
                omega
              simp [replacementWeight, hrl, hrlt]
          rw [Finset.sum_congr rfl fun r _ ↦ hpt r]
          simp
        have hlhs :
            (∑ r : Fin (m + 1),
              if a ≤ r.castSucc.val then
                if r.castSucc.val < m + 1 then
                  chainPi q C r.castSucc.val - chainPi q C (r.castSucc.val + 1)
                else chainPi q C (m + 1)
              else 0) =
            ∑ r : Fin (m + 1),
              if a ≤ r.val then chainPi q C r.val - chainPi q C (r.val + 1) else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [Fin.val_castSucc, r.isLt]
        rw [hlhs]
        linarith
      rw [hcast, ih]
      ring
    · have haeq : a = m + 1 := by omega
      subst haeq
      have hzero :
          (∑ r : Fin (m + 1),
            if m + 1 ≤ r.castSucc.val then
              if r.castSucc.val < m + 1 then
                chainPi q C r.castSucc.val - chainPi q C (r.castSucc.val + 1)
              else chainPi q C (m + 1)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hnot : ¬(m + 1 ≤ r.val) := by omega
        simp [Fin.val_castSucc, hnot]
      rw [hzero, zero_add]

lemma sum_replacementWeight (q : ℝ) (C : ChainTuple N) (j : Fin N) :
    ∑ r : Fin (j.val + 1), replacementWeight q C j r = 1 := by
  have h := sum_replacementWeight_tail q C j.val j.isLt 0 (Nat.zero_le _)
  simpa [chainPi] using h

lemma replacementPoint_mem_revealed_hull (hadm : IsAdmissibleChain hN q C) (j : Fin N) :
    replacementPoint q C j ∈ convexHull ℝ (Set.range (fun r : Fin (j.val + 1) ↦
      chainSite q C (some (castRevealed j r)))) :=
  mem_convexHull_of_exists_fintype (replacementWeight q C j) _
    (replacementWeight_nonneg hadm j) (sum_replacementWeight q C j)
    (fun r ↦ ⟨r, rfl⟩) rfl

lemma replacementPoint_mem_polytope (hadm : IsAdmissibleChain hN q C) (j : Fin N) :
    replacementPoint q C j ∈ chainPolytope q C :=
  mem_convexHull_of_exists_fintype (replacementWeight q C j) _
    (replacementWeight_nonneg hadm j) (sum_replacementWeight q C j)
    (fun r ↦ ⟨some (castRevealed j r), rfl⟩) rfl

/-- Coordinate expansion of `q̄ (s_* - ŝ_j)`:
* `0` for `ℓ < j`,
* `-(π_j γ_j - q D_j)` for `ℓ = j`,
* `q D_ℓ` for `ℓ > j`. -/
lemma qbar_smul_minimizer_sub_replacement (hadm : IsAdmissibleChain hN q C)
    (hq1 : q < 1) (j : Fin N) (l : Fin (N + 1)) :
    ((1 - q) • (chainSite q C none - replacementPoint q C j)) l =
      if l.val < j.val then 0
      else if l.val = j.val then -(chainPi q C j.val * C.γ j.castSucc - q * C.D j.castSucc)
      else q * C.D l := by
  have hdiff : (1 - q) • (chainSite q C none - replacementPoint q C j) =
      chainOffset q C none -
        ∑ r : Fin (j.val + 1),
          replacementWeight q C j r • chainOffset q C (some (castRevealed j r)) := by
    rw [smul_sub, qbar_smul_chainSite hq1]
    simp only [replacementPoint, Finset.smul_sum]
    have hrewrite :
        (∑ r : Fin (j.val + 1), (1 - q) • (replacementWeight q C j r •
          chainSite q C (some (castRevealed j r)))) =
        chainMinimizer C +
          ∑ r : Fin (j.val + 1),
            replacementWeight q C j r • chainOffset q C (some (castRevealed j r)) := by
      have hterm : ∀ r : Fin (j.val + 1),
          (1 - q) • (replacementWeight q C j r • chainSite q C (some (castRevealed j r))) =
          replacementWeight q C j r • chainMinimizer C +
            replacementWeight q C j r • chainOffset q C (some (castRevealed j r)) := by
        intro r
        rw [smul_comm, qbar_smul_chainSite hq1, smul_add]
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib, ← Finset.sum_smul,
        sum_replacementWeight, one_smul]
    rw [hrewrite]
    abel
  rw [hdiff, PiLp.sub_apply, euclideanSpace_sum_apply]
  have hl_none : (chainOffset q C none) l = q * C.D l := rfl
  rw [hl_none]
  have hl_term : ∀ r : Fin (j.val + 1),
      (replacementWeight q C j r • chainOffset q C (some (castRevealed j r))) l =
      replacementWeight q C j r * (chainOffset q C (some (castRevealed j r))) l := fun _ ↦ rfl
  simp_rw [hl_term]
  by_cases hlt : l.val < j.val
  · simp only [hlt, ↓reduceIte]
    have hsum_val :
        (∑ r : Fin (j.val + 1),
          replacementWeight q C j r * (chainOffset q C (some (castRevealed j r))) l) =
        (chainPi q C l.val - chainPi q C (l.val + 1)) * C.γ l +
          (∑ r ∈ Finset.univ.filter (fun r : Fin (j.val + 1) ↦ l.val + 1 ≤ r.val),
            replacementWeight q C j r) * (q * C.δ ⟨l.val, lt_trans hlt j.isLt⟩) := by
      let r0 : Fin (j.val + 1) := ⟨l.val, lt_trans hlt (Nat.lt_succ_self _)⟩
      have hterm : ∀ r : Fin (j.val + 1),
          replacementWeight q C j r * (chainOffset q C (some (castRevealed j r))) l =
          (if r = r0 then (chainPi q C l.val - chainPi q C (l.val + 1)) * C.γ l else 0) +
          (if l.val + 1 ≤ r.val then
            replacementWeight q C j r * (q * C.δ ⟨l.val, lt_trans hlt j.isLt⟩) else 0) := by
        intro r
        dsimp only [chainOffset]
        by_cases h1 : l.val < r.val
        · have hne : r ≠ r0 := fun h ↦ by have := congrArg Fin.val h; dsimp [r0] at this; omega
          have hge : l.val + 1 ≤ r.val := h1
          have h1' : l.val < (castRevealed j r).val := h1
          simp only [h1', ↓reduceDIte, hne, ↓reduceIte, hge, zero_add]
        · by_cases h2 : r.val = l.val
          · have hreq : r = r0 := Fin.ext h2
            subst hreq
            have hleq : castRevealed j r0 = l := Fin.ext rfl
            have hnge : ¬(l.val + 1 ≤ r0.val) := by dsimp [r0]; omega
            simp only [hleq, lt_irrefl, ↓reduceDIte, ↓reduceIte, hnge, add_zero,
              replacementWeight, r0, hlt]
          · have hne : r ≠ r0 := fun h ↦ h2 (by simpa [r0] using congrArg Fin.val h)
            have hne' : l ≠ castRevealed j r := fun h ↦ h2 (congrArg Fin.val h).symm
            have hnge : ¬(l.val + 1 ≤ r.val) := by omega
            simp [h1, hne, hne', hnge]
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [← Finset.sum_filter, ← Finset.sum_mul]
    rw [hsum_val, sum_replacementWeight_tail q C j.val j.isLt (l.val + 1) hlt]
    have hrec := hadm.pi_recurrence_mul (lt_trans hlt j.isLt)
    have hleq : (⟨l.val, Nat.lt_succ_of_lt (lt_trans hlt j.isLt)⟩ : Fin (N + 1)) = l := Fin.ext rfl
    rw [hleq] at hrec
    linarith
  · simp only [hlt, ↓reduceIte]
    by_cases heq : l.val = j.val
    · simp only [heq, ↓reduceIte]
      have hterm : ∀ r : Fin (j.val + 1),
          replacementWeight q C j r * (chainOffset q C (some (castRevealed j r))) l =
          if r = Fin.last j.val then chainPi q C j.val * C.γ j.castSucc else 0 := by
        intro r
        dsimp only [chainOffset]
        have hnotlt : ¬(l.val < r.val) := by omega
        by_cases hrl : r = Fin.last j.val
        · subst hrl
          have hleq : l = castRevealed j (Fin.last j.val) := Fin.ext heq
          have hnotlt' : ¬(l.val < (castRevealed j (Fin.last j.val)).val) := hnotlt
          simp only [hnotlt', ↓reduceDIte]
          simp only [hleq, ↓reduceIte, replacementWeight, Fin.val_last, lt_self_iff_false]
          rfl
        · have hne : l ≠ castRevealed j r := by
            intro h
            apply hrl
            exact Fin.ext (by have := congrArg Fin.val h; simp [Fin.val_last] at this ⊢; omega)
          simp [hnotlt, hrl, hne]
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hleq : l = j.castSucc := Fin.ext heq
      rw [hleq]
      ring
    · simp only [heq, ↓reduceIte]
      have hzero :
          (∑ r : Fin (j.val + 1),
            replacementWeight q C j r * (chainOffset q C (some (castRevealed j r))) l) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        dsimp only [chainOffset]
        have hnotlt : ¬(l.val < r.val) := by omega
        have hne : l ≠ castRevealed j r := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        simp [hnotlt, hne]
      rw [hzero, sub_zero]

/-- Step relation `ŝ_{k+1} - ŝ_k = π_{k+1} • (s_{k+1} - s_k)` (Appendix A.1). -/
lemma replacementPoint_step (q : ℝ) (C : ChainTuple N) {k : ℕ} (hk : k + 1 < N) :
    replacementPoint q C ⟨k + 1, hk⟩ - replacementPoint q C ⟨k, Nat.lt_of_succ_lt hk⟩ =
      chainPi q C (k + 1) •
        (chainSite q C (some ⟨k + 1, Nat.lt_succ_of_lt hk⟩) -
          chainSite q C (some ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩)) := by
  have hs1 : replacementPoint q C ⟨k + 1, hk⟩ =
      (∑ r : Fin (k + 1),
        replacementWeight q C ⟨k + 1, hk⟩ r.castSucc •
          chainSite q C (some (castRevealed ⟨k + 1, hk⟩ r.castSucc))) +
        replacementWeight q C ⟨k + 1, hk⟩ (Fin.last (k + 1)) •
          chainSite q C (some (castRevealed ⟨k + 1, hk⟩ (Fin.last (k + 1)))) :=
    Fin.sum_univ_castSucc _
  have hs2 : replacementPoint q C ⟨k, Nat.lt_of_succ_lt hk⟩ =
      (∑ r : Fin k,
        replacementWeight q C ⟨k, Nat.lt_of_succ_lt hk⟩ r.castSucc •
          chainSite q C (some (castRevealed ⟨k, Nat.lt_of_succ_lt hk⟩ r.castSucc))) +
        replacementWeight q C ⟨k, Nat.lt_of_succ_lt hk⟩ (Fin.last k) •
          chainSite q C (some (castRevealed ⟨k, Nat.lt_of_succ_lt hk⟩ (Fin.last k))) :=
    Fin.sum_univ_castSucc _
  rw [hs1, hs2]
  have hcast :
      (∑ r : Fin (k + 1),
        replacementWeight q C ⟨k + 1, hk⟩ r.castSucc •
          chainSite q C (some (castRevealed ⟨k + 1, hk⟩ r.castSucc))) =
      (∑ r : Fin k,
        replacementWeight q C ⟨k, Nat.lt_of_succ_lt hk⟩ r.castSucc •
          chainSite q C (some (castRevealed ⟨k, Nat.lt_of_succ_lt hk⟩ r.castSucc))) +
        (chainPi q C k - chainPi q C (k + 1)) •
          chainSite q C (some ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsite : castRevealed ⟨k + 1, hk⟩ r.castSucc.castSucc =
          castRevealed ⟨k, Nat.lt_of_succ_lt hk⟩ r.castSucc := Fin.ext rfl
      rw [hsite]
      simp [replacementWeight, r.isLt, Nat.lt_succ_of_lt r.isLt]
    · have hsite : castRevealed ⟨k + 1, hk⟩ (Fin.last k).castSucc =
          ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩ := Fin.ext rfl
      rw [hsite]
      simp [replacementWeight]
  rw [hcast]
  have hlast1 : castRevealed ⟨k + 1, hk⟩ (Fin.last (k + 1)) = ⟨k + 1, Nat.lt_succ_of_lt hk⟩ :=
    Fin.ext rfl
  have hlast2 : castRevealed ⟨k, Nat.lt_of_succ_lt hk⟩ (Fin.last k) =
      ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩ := Fin.ext rfl
  rw [hlast1, hlast2]
  simp only [replacementWeight, Fin.val_last, lt_self_iff_false, ↓reduceIte]
  rw [sub_smul, smul_sub]
  abel

/-- Lemma A.1(ii) (`L:generic-elimination`): the replacement point `ŝ_j` lies in
`conv{s_0, ..., s_j}`, satisfies `ŝ_j ≠ s_*`, `s_* - ŝ_j ⊥ S_{j-1}`, and
`⟪s_* - ŝ_j, s_i⟫ ≥ 0` for every site `i`. -/
lemma chain_minimizer_replacement (hadm : IsAdmissibleChain hN q C)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (j : Fin N) :
    replacementPoint q C j ∈ convexHull ℝ (Set.range (fun r : Fin (j.val + 1) ↦
      chainSite q C (some (castRevealed j r)))) ∧
    replacementPoint q C j ≠ chainSite q C none ∧
    (∀ x ∈ revealedSubspace (N + 1) j.val,
      inner ℝ (chainSite q C none - replacementPoint q C j) x = 0) ∧
    (∀ i : Option (Fin (N + 1)),
      0 ≤ inner ℝ (chainSite q C none - replacementPoint q C j) (chainSite q C i)) := by
  have hqbar : 0 < 1 - q := sub_pos.mpr hq1
  refine ⟨replacementPoint_mem_revealed_hull hadm j, ?_, ?_, ?_⟩
  · intro heq
    have hcoord := qbar_smul_minimizer_sub_replacement hadm hq1 j j.castSucc
    rw [heq, sub_self, smul_zero] at hcoord
    simp only [PiLp.zero_apply, Fin.val_castSucc, lt_self_iff_false, ↓reduceIte] at hcoord
    have hpos := hadm.pi_mul_γ_sub_qD_pos hq0 j
    linarith
  · intro x hx
    suffices h : inner ℝ ((1 - q) • (chainSite q C none - replacementPoint q C j)) x = 0 by
      rw [real_inner_smul_left] at h
      exact (mul_eq_zero.mp h).resolve_left hqbar.ne'
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]
    by_cases hlt : l.val < j.val
    · rw [qbar_smul_minimizer_sub_replacement hadm hq1 j l]
      simp [hlt]
    · rw [hx l (Nat.le_of_not_lt hlt), zero_mul]
  · intro i
    let idxN : Fin N := ⟨N - 1, by omega⟩
    have hterm_inner :
        0 ≤ inner ℝ (chainSite q C none - replacementPoint q C idxN) (chainSite q C i) := by
      suffices h : 0 ≤ inner ℝ ((1 - q) • (chainSite q C none -
          replacementPoint q C idxN)) ((1 - q) • chainSite q C i) by
        rw [real_inner_smul_left, real_inner_smul_right] at h
        exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hqbar) hqbar
      rw [PiLp.inner_apply]
      have hcoord_sum :
          (∑ l : Fin (N + 1),
            inner ℝ (((1 - q) • (chainSite q C none - replacementPoint q C idxN)) l)
              (((1 - q) • chainSite q C i) l)) =
          -(chainPi q C idxN.val * C.γ idxN.castSucc - q * C.D idxN.castSucc) *
              ((1 - q) • chainSite q C i) idxN.castSucc +
            q * C.D (Fin.last N) * ((1 - q) • chainSite q C i) (Fin.last N) := by
        have hpt : ∀ l : Fin (N + 1),
            inner ℝ (((1 - q) • (chainSite q C none - replacementPoint q C idxN)) l)
              (((1 - q) • chainSite q C i) l) =
            if l = idxN.castSucc then
              -(chainPi q C idxN.val * C.γ idxN.castSucc - q * C.D idxN.castSucc) *
                ((1 - q) • chainSite q C i) idxN.castSucc
            else if l = Fin.last N then
              q * C.D (Fin.last N) * ((1 - q) • chainSite q C i) (Fin.last N)
            else 0 := by
          intro l
          rw [RCLike.inner_apply, conj_trivial,
            qbar_smul_minimizer_sub_replacement hadm hq1 idxN l]
          by_cases h1 : l = idxN.castSucc
          · subst h1
            simp only [Fin.val_castSucc, lt_self_iff_false, ↓reduceIte]
            ring
          · by_cases h2 : l = Fin.last N
            · subst h2
              have hlt : ¬((Fin.last N).val < idxN.val) := by simp [idxN]
              have hne : (Fin.last N).val ≠ idxN.val := by simp [idxN]; omega
              simp only [h1, hlt, hne, ↓reduceIte]
              ring
            · have hlt : l.val < idxN.val := by
                have hne1 : l.val ≠ N - 1 := fun h ↦ h1 (Fin.ext (by simp [idxN]; omega))
                have hne2 : l.val ≠ N := fun h ↦ h2 (Fin.ext (by simp; omega))
                dsimp [idxN]
                omega
              simp [h1, h2, hlt]
        rw [Finset.sum_congr rfl fun l _ ↦ hpt l, Finset.sum_ite, Finset.sum_ite]
        have hne : (Fin.last N : Fin (N + 1)) ≠ idxN.castSucc := by
          intro h
          have := congrArg Fin.val h
          simp [idxN] at this
          omega
        simp [Finset.filter_eq', Finset.mem_univ, hne]
      rw [hcoord_sum]
      obtain ⟨hlo, hhi⟩ := rescaled_site_coord_bounds hadm hq0 hq1 i
      have h1 := hhi idxN
      have h2 := hlo (Fin.last N)
      have hpos1 : 0 ≤ chainPi q C idxN.val * C.γ idxN.castSucc - q * C.D idxN.castSucc :=
        (hadm.pi_mul_γ_sub_qD_pos hq0 idxN).le
      have hpos2 : 0 ≤ q * C.D (Fin.last N) := mul_nonneg hq0 (hadm.D_pos (Fin.last N)).le
      have hterm : q * C.D (Fin.last N) ^ 2 ≤
          (chainPi q C idxN.val * C.γ idxN.castSucc - q * C.D idxN.castSucc) *
            (C.D idxN.castSucc - C.γ idxN.castSucc) := hadm.terminal
      nlinarith
    have hdown : ∀ (d : ℕ) (k : Fin N), k.val + d = N - 1 →
        0 ≤ inner ℝ (chainSite q C none - replacementPoint q C k) (chainSite q C i) := by
      intro d
      induction d with
      | zero =>
        intro k hk
        have hkeq : k = idxN := Fin.ext (by dsimp [idxN]; omega)
        rw [hkeq]
        exact hterm_inner
      | succ m ih =>
        intro k hk
        have hk1 : k.val + 1 < N := by omega
        have hnext := ih ⟨k.val + 1, hk1⟩ (by dsimp only; omega)
        have hstep := replacementPoint_step q C hk1
        have hsplit : chainSite q C none - replacementPoint q C k =
            (chainSite q C none - replacementPoint q C ⟨k.val + 1, hk1⟩) +
              chainPi q C (k.val + 1) •
                (chainSite q C (some k.succ) - chainSite q C (some k.castSucc)) := by
          have hk_eq : (⟨k.val, Nat.lt_of_succ_lt hk1⟩ : Fin N) = k := Fin.ext rfl
          rw [hk_eq] at hstep
          have hs1 : (⟨k.val + 1, Nat.lt_succ_of_lt hk1⟩ : Fin (N + 1)) = k.succ := Fin.ext rfl
          have hs2 : (⟨k.val, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk1)⟩ : Fin (N + 1)) =
              k.castSucc := Fin.ext rfl
          rw [hs1, hs2] at hstep
          have hadd : replacementPoint q C ⟨k.val + 1, hk1⟩ =
              replacementPoint q C k + chainPi q C (k.val + 1) •
                (chainSite q C (some k.succ) - chainSite q C (some k.castSucc)) := by
            rw [← hstep]
            abel
          rw [hadd]
          abel
        rw [hsplit, inner_add_left, real_inner_smul_left]
        have hadj := chain_adjacent_transfer hadm hq0 hq1 k i
        have hpi := (hadm.pi_pos hk1).le
        nlinarith
    exact hdown (N - 1 - j.val) j (by omega)

/-- Proposition 3.7 (`P:revealed-face`), part 1: for `j < N` and `x ∈ S_{j-1}`,
`projK K_𝒞 x ∈ conv{s_0, ..., s_j}`. -/
theorem chainFunc_proj_revealed (hadm : IsAdmissibleChain hN q C)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (j : Fin N) {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hx : x ∈ revealedSubspace (N + 1) j.val) :
    ∃ α : Fin (j.val + 1) → ℝ,
      (∀ r, 0 ≤ α r) ∧
      (∑ r, α r = 1) ∧
      (∑ r : Fin (j.val + 1), α r • chainSite q C (some (castRevealed j r))) =
        projK (chainPolytope q C) (chainPolytope_nonempty q C)
          (chainPolytope_isComplete q C) (chainPolytope_convex q C) x := by
  set K := chainPolytope q C
  set p := projK K (chainPolytope_nonempty q C)
    (chainPolytope_isComplete q C) (chainPolytope_convex q C) x
  obtain ⟨β, hβ0, hβ1, hβrep⟩ :=
    exists_convex_rep_of_mem_convexHull_range (chainSite q C) (projK_mem x)
  have hqbar : 0 < 1 - q := sub_pos.mpr hq1
  have hβ_future : ∀ m : Fin (N + 1), j.val < m.val → β (some m) = 0 := by
    intro m hm
    have htele : ∀ (t : ℕ) (ht : j.val + t ≤ N),
        (∀ l : Fin (N + 1), l.val < j.val →
          ((1 - q) • (chainSite q C (some ⟨j.val + t, by omega⟩) -
            chainSite q C (some j.castSucc))) l = 0) ∧
        (∀ i : Option (Fin (N + 1)),
          0 ≤ inner ℝ (chainSite q C (some ⟨j.val + t, by omega⟩) -
            chainSite q C (some j.castSucc)) (chainSite q C i)) := by
      intro t
      induction t with
      | zero =>
        intro _
        have heq : (⟨j.val + 0, by omega⟩ : Fin (N + 1)) = j.castSucc := Fin.ext rfl
        rw [heq, sub_self, smul_zero]
        exact ⟨fun _ _ ↦ rfl, fun _ ↦ by simp⟩
      | succ r ih =>
        intro hr
        obtain ⟨ih_coord, ih_inner⟩ := ih (by omega)
        let k : Fin N := ⟨j.val + r, by omega⟩
        have hsplit : chainSite q C (some ⟨j.val + (r + 1), by omega⟩) -
            chainSite q C (some j.castSucc) =
            (chainSite q C (some k.succ) - chainSite q C (some k.castSucc)) +
              (chainSite q C (some ⟨j.val + r, by omega⟩) - chainSite q C (some j.castSucc)) := by
          have hs1 : (⟨j.val + (r + 1), by omega⟩ : Fin (N + 1)) = k.succ := Fin.ext rfl
          have hs2 : (⟨j.val + r, by omega⟩ : Fin (N + 1)) = k.castSucc := Fin.ext rfl
          rw [hs1, hs2]
          abel
        constructor
        · intro l hl
          rw [hsplit, smul_add, PiLp.add_apply, ih_coord l hl, add_zero,
            qbar_smul_site_step hq1 C k l]
          have hne1 : l ≠ k.castSucc := fun h ↦ by
            have := congrArg Fin.val h; simp [k] at this; omega
          have hne2 : l ≠ k.succ := fun h ↦ by
            have := congrArg Fin.val h; simp [k] at this; omega
          simp [hne1, hne2]
        · intro i
          rw [hsplit, inner_add_left]
          exact add_nonneg (chain_adjacent_transfer hadm hq0 hq1 k i) (ih_inner i)
    obtain ⟨hm_coord, hm_inner⟩ := htele (m.val - j.val) (by omega)
    have hmeq : (⟨j.val + (m.val - j.val), by omega⟩ : Fin (N + 1)) = m :=
      Fin.ext (by dsimp only; omega)
    rw [hmeq] at hm_coord hm_inner
    have horth_x : inner ℝ (chainSite q C (some m) - chainSite q C (some j.castSucc)) x = 0 := by
      suffices h : inner ℝ ((1 - q) • (chainSite q C (some m) -
          chainSite q C (some j.castSucc))) x = 0 by
        rw [real_inner_smul_left] at h
        exact (mul_eq_zero.mp h).resolve_left hqbar.ne'
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial]
      by_cases hl : l.val < j.val
      · rw [hm_coord l hl, mul_zero]
      · rw [hx l (Nat.le_of_not_lt hl), zero_mul]
    have hne_mj : chainSite q C (some j.castSucc) ≠ chainSite q C (some m) := by
      intro heq
      have h1 := congrArg (fun v ↦ ((1 - q) • v - chainMinimizer C) m) heq
      rw [qbar_smul_chainSite_sub_minimizer hq1, qbar_smul_chainSite_sub_minimizer hq1] at h1
      dsimp only [chainOffset] at h1
      have hlt1 : ¬(m.val < j.castSucc.val) := by simp; omega
      have hne1 : m ≠ j.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      have hlt2 : ¬(m.val < m.val) := lt_irrefl _
      simp only [hlt1, ↓reduceDIte, hne1, ↓reduceIte, hlt2] at h1
      linarith [hadm.γ_pos hq0 m]
    exact face_exchange (chainSite q C)
      (subset_convexHull ℝ _ ⟨some j.castSucc, rfl⟩)
      hne_mj
      (fun i ↦ by rw [inner_sub_right, horth_x, sub_zero]; exact hm_inner i)
      hβ0 hβ1 hβrep
  have hβ_none : β none = 0 := by
    obtain ⟨_, hne, horth_x, hinner⟩ := chain_minimizer_replacement hadm hq0 hq1 j
    exact face_exchange (chainSite q C)
      (replacementPoint_mem_polytope hadm j)
      hne
      (fun i ↦ by rw [inner_sub_right, horth_x x hx, sub_zero]; exact hinner i)
      hβ0 hβ1 hβrep
  refine ⟨fun r ↦ β (some (castRevealed j r)), fun r ↦ hβ0 _, ?_, ?_⟩
  · have hsum_opt : (∑ i : Option (Fin (N + 1)), β i) = β none + ∑ m : Fin (N + 1), β (some m) :=
      Fintype.sum_option β
    rw [hβ_none, zero_add] at hsum_opt
    have hfilt : (∑ m : Fin (N + 1), β (some m)) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (N + 1) ↦ m.val < j.val + 1), β (some m) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hβ_future m (by omega)
    rw [← hβ1, hsum_opt, hfilt]
    symm
    refine Finset.sum_bij (fun m hm ↦ ⟨m.val, (Finset.mem_filter.mp hm).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun m₁ _ m₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun r _ ↦ ⟨castRevealed j r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩)
      (fun m _ ↦ rfl)
  · have hβrep' : ∑ i : Option (Fin (N + 1)), β i • chainSite q C i = p := hβrep
    rw [← hβrep']
    have hsum_opt : (∑ i : Option (Fin (N + 1)), β i • chainSite q C i) =
        β none • chainSite q C none +
          ∑ m : Fin (N + 1), β (some m) • chainSite q C (some m) :=
      Fintype.sum_option _
    rw [hβ_none, zero_smul, zero_add] at hsum_opt
    rw [hsum_opt]
    have hfilt : (∑ m : Fin (N + 1), β (some m) • chainSite q C (some m)) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (N + 1) ↦ m.val < j.val + 1),
          β (some m) • chainSite q C (some m) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rw [hβ_future m (by omega), zero_smul]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun m hm ↦ ⟨m.val, (Finset.mem_filter.mp hm).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun m₁ _ m₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun r _ ↦ ⟨castRevealed j r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩)
      (fun m _ ↦ rfl)

/-- Specialization of Proposition 3.7 at `j = 0`, `x = 0`: `projK K_𝒞 0 = s_0`. -/
lemma chainFunc_proj_zero (hadm : IsAdmissibleChain hN q C) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    projK (chainPolytope q C) (chainPolytope_nonempty q C)
      (chainPolytope_isComplete q C) (chainPolytope_convex q C) 0 =
      chainSite q C (some 0) := by
  obtain ⟨α, _, hα1, hαrep⟩ :=
    chainFunc_proj_revealed hadm hq0 hq1 ⟨0, hN⟩ (zero_mem_revealedSubspace (N + 1) 0)
  rw [← hαrep]
  have h1 : α 0 = 1 := by
    have := hα1
    change ∑ r : Fin 1, α r = 1 at this
    simpa [Fin.sum_univ_one] using this
  change ∑ r : Fin 1, α r • chainSite q C (some (castRevealed ⟨0, hN⟩ r)) = _
  rw [Fin.sum_univ_one, h1, one_smul]
  rfl

/-- Proposition 3.7 (`P:revealed-face`), part 2: `F_𝒞` is a first-order zero-chain of length `N`. -/
theorem chainFunc_isFirstOrderZeroChain {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    (hadm : IsAdmissibleChain hN (μ / L) C) :
    IsFirstOrderZeroChain N (chainFunc μ L C) := by
  have hq0 : 0 ≤ μ / L := div_nonneg hμ0 hL.le
  have hq1 : μ / L < 1 := (div_lt_one hL).mpr hμL
  intro j hj x hx
  obtain ⟨α, _, hα1, hαrep⟩ := chainFunc_proj_revealed hadm hq0 hq1 ⟨j, hj⟩ hx
  rw [chainFunc, gradient_smoothedInterpolant]
  set p := projK (chainPolytope (μ / L) C) (chainPolytope_nonempty (μ / L) C)
    (chainPolytope_isComplete (μ / L) C) (chainPolytope_convex (μ / L) C) x
  have hgrad_rewrite :
      μ • (x - chainMinimizer C) + (L - μ) • (p - chainMinimizer C) =
        μ • x + L • ((1 - μ / L) • p - chainMinimizer C) := by
    have hLM : L - μ = L * (1 - μ / L) := by
      have hLne : L ≠ 0 := hL.ne'
      field_simp
    rw [smul_sub, smul_sub, smul_sub, ← mul_smul, ← hLM]
    module
  rw [hgrad_rewrite]
  have hoffset : (1 - μ / L) • p - chainMinimizer C =
      ∑ r : Fin (j + 1), α r • chainOffset (μ / L) C (some (castRevealed ⟨j, hj⟩ r)) := by
    rw [← hαrep, Finset.smul_sum]
    have hterm : ∀ r : Fin (j + 1),
        (1 - μ / L) • (α r • chainSite (μ / L) C (some (castRevealed ⟨j, hj⟩ r))) =
        α r • chainMinimizer C + α r • chainOffset (μ / L) C (some (castRevealed ⟨j, hj⟩ r)) := by
      intro r
      rw [smul_comm, qbar_smul_chainSite hq1, smul_add]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib, ← Finset.sum_smul,
      hα1, one_smul]
    abel
  rw [hoffset]
  intro l hl
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, euclideanSpace_sum_apply]
  simp only [smul_eq_mul]
  have hxl : x l = 0 := hx l (by omega)
  have hsum0 :
      (∑ r : Fin (j + 1),
        (α r • chainOffset (μ / L) C (some (castRevealed ⟨j, hj⟩ r))) l) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul]
    have hnotlt : ¬(l.val < r.val) := by omega
    have hne : l ≠ castRevealed ⟨j, hj⟩ r := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    simp [chainOffset, hnotlt, hne]
  rw [hxl, hsum0, mul_zero, mul_zero, add_zero]

end RevealedFace

/-! ### Lemma 3.9 (`L:certificate-data`) & Proposition 3.10 (`P:generic-hard-function`) -/

section CertificateData

variable {N : ℕ} {hN : 1 ≤ N} {L μ : ℝ} {C : ChainTuple N}

/-- Lemma 3.9(i) (`L:certificate-data`): for every `x ∈ S_{N-1}`,
`F_𝒞(x) ≥ Q_N(x̃_N) = (L / 2) Φ`. -/
theorem chainFunc_lower_on_terminal (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    {x : EuclideanSpace ℝ (Fin (N + 1))} (hx : x ∈ revealedSubspace (N + 1) N) :
    (L / 2) * chainPhi (μ / L) C ≤ chainFunc μ L C x := by
  set q := μ / L
  have hq1 : q < 1 := (div_lt_one hL).mpr hμL
  have hqbar : 0 < 1 - q := sub_pos.mpr hq1
  have hLne : L ≠ 0 := hL.ne'
  have hqbar_ne : 1 - q ≠ 0 := hqbar.ne'
  have hsupp : supportQuadratic μ L (chainMinimizer C) (chainSite q C (some (Fin.last N))) x ≤
      chainFunc μ L C x :=
    supportQuadratic_le_smoothedInterpolant hμL.le (chainMinimizer C)
      (chainSite_mem_chainPolytope q C (some (Fin.last N))) x
  set xN := chainPoint C (Fin.last N)
  have hQN_le : supportQuadratic μ L (chainMinimizer C) (chainSite q C (some (Fin.last N))) xN ≤
      supportQuadratic μ L (chainMinimizer C) (chainSite q C (some (Fin.last N))) x := by
    have hlow := supportQuadratic_first_order_lower μ L (chainMinimizer C)
      (chainSite q C (some (Fin.last N))) xN x
    have hgrad_orth :
        inner ℝ (μ • (xN - chainMinimizer C) +
          (L - μ) • (chainSite q C (some (Fin.last N)) - chainMinimizer C)) (x - xN) = 0 := by
      have hgrad_eq :
          μ • (xN - chainMinimizer C) +
            (L - μ) • (chainSite q C (some (Fin.last N)) - chainMinimizer C) =
            μ • xN + L • chainOffset q C (some (Fin.last N)) := by
        have hLM : L - μ = L * (1 - q) := by
          dsimp only [q]; field_simp
        rw [← qbar_smul_chainSite_sub_minimizer hq1 C (some (Fin.last N))]
        rw [smul_sub, smul_sub, smul_sub, ← mul_smul, ← hLM]
        module
      rw [hgrad_eq, PiLp.inner_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial]
      by_cases hl : l.val < N
      · have hzero : (μ • xN + L • chainOffset q C (some (Fin.last N))) l = 0 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xN, chainPoint, chainOffset,
            Fin.val_last, hl, ↓reduceDIte]
          dsimp only [q]
          field_simp
          ring
        rw [hzero, mul_zero]
      · have hleq : l = Fin.last N := Fin.ext (by simp [Fin.val_last]; omega)
        subst hleq
        have hxN_last : xN (Fin.last N) = 0 := by
          simp [xN, chainPoint]
        have hx_last : x (Fin.last N) = 0 := hx (Fin.last N) le_rfl
        simp [PiLp.sub_apply, hxN_last, hx_last]
    have hquad : 0 ≤ (μ / 2) * ‖x - xN‖ ^ 2 := by positivity
    linarith
  have hQN_val :
      supportQuadratic μ L (chainMinimizer C) (chainSite q C (some (Fin.last N))) xN =
        (L / 2) * chainPhi q C := by
    have hnorm1 : ‖xN - chainMinimizer C‖ ^ 2 =
        (∑ l : Fin N, (C.D l.castSucc - C.δ l) ^ 2) + C.D (Fin.last N) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [PiLp.sub_apply, xN, chainPoint, chainMinimizer, Fin.val_castSucc, Fin.val_last,
          l.isLt, ↓reduceDIte]
        have hleq : (⟨l.val, lt_of_lt_of_le l.isLt (Nat.lt_succ_iff.mp (Fin.last N).isLt)⟩ :
            Fin N) = l := Fin.ext rfl
        rw [hleq]
        ring
      · simp [xN, chainPoint, chainMinimizer]
    have hnorm2 : (1 - q) ^ 2 * ‖xN - chainSite q C (some (Fin.last N))‖ ^ 2 =
        (∑ l : Fin N, (C.D l.castSucc - C.δ l) ^ 2) +
          (C.D (Fin.last N) - C.γ (Fin.last N)) ^ 2 := by
      have hscale : (1 - q) ^ 2 * ‖xN - chainSite q C (some (Fin.last N))‖ ^ 2 =
          ‖(1 - q) • (xN - chainSite q C (some (Fin.last N)))‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hqbar.le, mul_pow]
      rw [hscale, smul_sub, qbar_smul_chainSite hq1, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, xN, chainPoint,
          chainMinimizer, chainOffset, Fin.val_castSucc, Fin.val_last, l.isLt, ↓reduceDIte]
        have hleq : (⟨l.val, lt_of_lt_of_le l.isLt (Nat.lt_succ_iff.mp (Fin.last N).isLt)⟩ :
            Fin N) = l := Fin.ext rfl
        rw [hleq]
        ring
      · simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, xN, chainPoint,
          chainMinimizer, chainOffset, Fin.val_last, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
        ring
    have hnorm2' : ‖xN - chainSite q C (some (Fin.last N))‖ ^ 2 =
        ((∑ l : Fin N, (C.D l.castSucc - C.δ l) ^ 2) +
          (C.D (Fin.last N) - C.γ (Fin.last N)) ^ 2) / (1 - q) ^ 2 := by
      rw [← hnorm2]
      field_simp
    simp only [supportQuadratic, chainPhi, hnorm1, hnorm2']
    have hLM : L - μ = L * (1 - q) := by
      dsimp only [q]; field_simp
    rw [hLM]
    field_simp
    ring
  linarith

/-- Lemma 3.9(ii) (`L:certificate-data`): `‖x̃_*‖^2 = B_x`. -/
lemma chainFunc_initial_Bx (C : ChainTuple N) :
    ‖chainMinimizer C‖ ^ 2 = chainBx C := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [chainMinimizer, chainBx]

/-- Lemma 3.9(ii) (`L:certificate-data`): `(2 / L) F_𝒞(0) = B_f`. -/
lemma chainFunc_initial_Bf (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    (hadm : IsAdmissibleChain hN (μ / L) C) :
    (2 / L) * chainFunc μ L C 0 = chainBf (μ / L) C := by
  set q := μ / L
  have hq0 : 0 ≤ q := div_nonneg hμ0 hL.le
  have hq1 : q < 1 := (div_lt_one hL).mpr hμL
  have hqbar : 0 < 1 - q := sub_pos.mpr hq1
  have hLne : L ≠ 0 := hL.ne'
  have hqbar_ne : 1 - q ≠ 0 := hqbar.ne'
  have hproj0 := chainFunc_proj_zero hadm hq0 hq1
  simp only [chainFunc, smoothedInterpolant, zero_sub, norm_neg]
  rw [hproj0]
  have hnorm_x : ‖chainMinimizer C‖ ^ 2 = C.D 0 ^ 2 + ∑ l : Fin N, C.D l.succ ^ 2 := by
    rw [chainFunc_initial_Bx, chainBx, Fin.sum_univ_succ]
  have hnorm_s0 : (1 - q) ^ 2 * ‖chainSite q C (some 0)‖ ^ 2 =
      (C.D 0 - C.γ 0) ^ 2 + ∑ l : Fin N, C.D l.succ ^ 2 := by
    have hscale : (1 - q) ^ 2 * ‖chainSite q C (some 0)‖ ^ 2 =
        ‖(1 - q) • chainSite q C (some 0)‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hqbar.le, mul_pow]
    rw [hscale, qbar_smul_chainSite hq1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    congr 1
    · simp only [PiLp.add_apply, chainMinimizer, chainOffset, Fin.val_zero, lt_self_iff_false,
        ↓reduceDIte, ↓reduceIte]
      ring
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hne : l.succ ≠ 0 := Fin.succ_ne_zero l
      simp [chainMinimizer, chainOffset, hne]
  have hnorm_s0' : ‖chainSite q C (some 0)‖ ^ 2 =
      ((C.D 0 - C.γ 0) ^ 2 + ∑ l : Fin N, C.D l.succ ^ 2) / (1 - q) ^ 2 := by
    rw [← hnorm_s0]
    field_simp
  rw [hnorm_x, hnorm_s0']
  have hLM : L - μ = L * (1 - q) := by
    dsimp only [q]; field_simp
  rw [hLM]
  simp only [chainBf]
  field_simp
  ring

/-- Lemma 3.9(ii) (`L:certificate-data`): `∇ F_𝒞(0) = L γ_0 e_0`, hence
`‖∇ F_𝒞(0)‖^2 / L^2 = B_g`. -/
lemma chainFunc_initial_Bg (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    (hadm : IsAdmissibleChain hN (μ / L) C) :
    (1 / L ^ 2) * ‖∇ (chainFunc μ L C) 0‖ ^ 2 = chainBg C := by
  set q := μ / L
  have hq0 : 0 ≤ q := div_nonneg hμ0 hL.le
  have hq1 : q < 1 := (div_lt_one hL).mpr hμL
  have hLne : L ≠ 0 := hL.ne'
  have hproj0 := chainFunc_proj_zero hadm hq0 hq1
  rw [chainFunc, gradient_smoothedInterpolant, hproj0]
  have hgrad_eq :
      μ • ((0 : EuclideanSpace ℝ (Fin (N + 1))) - chainMinimizer C) +
        (L - μ) • (chainSite q C (some 0) - chainMinimizer C) =
        L • chainOffset q C (some 0) := by
    have hLM : L - μ = L * (1 - q) := by
      dsimp only [q]; field_simp
    rw [← qbar_smul_chainSite_sub_minimizer hq1 C (some 0)]
    rw [zero_sub, smul_neg, smul_sub, smul_sub, ← mul_smul, ← hLM]
    module
  rw [hgrad_eq, norm_smul, Real.norm_of_nonneg hL.le, mul_pow]
  have hnorm_t0 : ‖chainOffset q C (some 0)‖ ^ 2 = C.γ 0 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    have htail : (∑ l : Fin N, ((chainOffset q C (some 0)) l.succ) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : l.succ ≠ 0 := Fin.succ_ne_zero l
      simp [chainOffset, hne]
    rw [htail, add_zero]
    simp [chainOffset]
  rw [hnorm_t0, chainBg]
  field_simp

/-- Positivity of `B_x` for any admissible chain (Lemma 3.9(ii)). -/
lemma chainBx_pos (hadm : IsAdmissibleChain hN q C) : 0 < chainBx C := by
  rw [chainBx, Fin.sum_univ_succ]
  have h0 : 0 < C.D 0 ^ 2 := sq_pos_of_pos (hadm.D_pos 0)
  have htail : 0 ≤ ∑ l : Fin N, C.D l.succ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Positivity of `B_g` for any admissible chain (Lemma 3.9(ii)). -/
lemma chainBg_pos (hadm : IsAdmissibleChain hN q C) (hq0 : 0 ≤ q) : 0 < chainBg C :=
  sq_pos_of_pos (hadm.γ_pos hq0 0)

/-- Positivity of `B_f` for any admissible chain (Lemma 3.9(ii)). -/
lemma chainBf_pos (hadm : IsAdmissibleChain hN q C) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < chainBf q C := by
  have hqdiv : q / 1 = q := div_one q
  have hadm1 : IsAdmissibleChain hN (q / 1) C := by rwa [hqdiv]
  have hBf := chainFunc_initial_Bf (hL := zero_lt_one) (hμ0 := hq0) (hμL := hq1) hadm1
  have hBg := chainFunc_initial_Bg (hL := zero_lt_one) (hμ0 := hq0) (hμL := hq1) hadm1
  rw [hqdiv] at hBf
  have hssc : IsSmoothStronglyConvex q 1 (chainFunc q 1 C) :=
    smoothedInterpolant_isSmoothStronglyConvex hq0 hq1.le (chainMinimizer C)
  have hmin : IsMinimizer (chainFunc q 1 C) (chainMinimizer C) := by
    refine smoothedInterpolant_isMinimizer hq0 hq1.le ?_
    rw [hqdiv]
    exact chainMinimizer_mem_chainPolytope hq1 C
  have hval_min : chainFunc q 1 C (chainMinimizer C) = 0 := by
    refine smoothedInterpolant_apply_xStar q 1 ?_
    rw [hqdiv]
    exact chainMinimizer_mem_chainPolytope hq1 C
  have hge0 : 0 ≤ chainFunc q 1 C 0 := by
    have := hmin 0
    linarith
  have hne0 : chainFunc q 1 C 0 ≠ 0 := by
    intro h0
    have hmin0 : IsMinimizer (chainFunc q 1 C) 0 := by
      intro x
      rw [h0, ← hval_min]
      exact hmin x
    have hgrad0 : ∇ (chainFunc q 1 C) 0 = 0 := hssc.gradient_eq_zero_of_isMinimizer hmin0
    rw [hgrad0, norm_zero, zero_pow two_ne_zero, mul_zero] at hBg
    linarith [chainBg_pos hadm hq0]
  have hpos : 0 < chainFunc q 1 C 0 := lt_of_le_of_ne hge0 (Ne.symm hne0)
  rw [← hBf]
  linarith

/-- Proposition 3.10 (`P:generic-hard-function`): Lower bound from an admissible chain.

For any admissible chain `𝒞` at ratio `q = μ / L` satisfying
`w_x B_x + w_f B_f + w_g B_g ≤ R^2` and any dimension `d ≥ 2 N + 1`,
`mathscr{R}_N(𝒫^{μ,L}_{w,R}(ℝ^d)) ≥ (L / 2) Φ`. -/
theorem generic_hard_function_lower_bound
    {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    {N : ℕ} (hN : 1 ≤ N)
    {C : ChainTuple N} (hadm : IsAdmissibleChain hN (μ / L) C)
    {w : WeightVector} {R : ℝ}
    (hbudget : w.x * chainBx C + w.f * chainBf (μ / L) C + w.g * chainBg C ≤ R ^ 2)
    {d : ℕ} (hd : 2 * N + 1 ≤ d) :
    ((L / 2 * chainPhi (μ / L) C : ℝ) : EReal) ≤
      minimaxRisk N (weightedClass μ L w R d) := by
  have hq1 : μ / L < 1 := (div_lt_one hL).mpr hμL
  have hssc : IsSmoothStronglyConvex μ L (chainFunc μ L C) :=
    smoothedInterpolant_isSmoothStronglyConvex hμ0 hμL.le (chainMinimizer C)
  have hmin : IsMinimizer (chainFunc μ L C) (chainMinimizer C) :=
    smoothedInterpolant_isMinimizer hμ0 hμL.le (chainMinimizer_mem_chainPolytope hq1 C)
  have hval_min : chainFunc μ L C (chainMinimizer C) = 0 :=
    smoothedInterpolant_apply_xStar μ L (chainMinimizer_mem_chainPolytope hq1 C)
  have hzc : IsFirstOrderZeroChain N (chainFunc μ L C) :=
    chainFunc_isFirstOrderZeroChain hL hμ0 hμL hadm
  have hbud :
      w.x * ‖chainMinimizer C‖ ^ 2
        + (2 * w.f / L) * (chainFunc μ L C 0 - chainFunc μ L C (chainMinimizer C))
        + (w.g / L ^ 2) * ‖∇ (chainFunc μ L C) 0‖ ^ 2 ≤ R ^ 2 := by
    rw [chainFunc_initial_Bx, hval_min, sub_zero]
    have hBf := chainFunc_initial_Bf hL hμ0 hμL hadm
    have hBg := chainFunc_initial_Bg hL hμ0 hμL hadm
    have hf_term : (2 * w.f / L) * chainFunc μ L C 0 = w.f * chainBf (μ / L) C := by
      rw [← hBf]
      ring
    have hg_term : (w.g / L ^ 2) * ‖∇ (chainFunc μ L C) 0‖ ^ 2 = w.g * chainBg C := by
      rw [← hBg]
      ring
    linarith
  refine zero_chain_reduction (m := N + 1) hN (Nat.le_succ N) (by omega)
    hμ0 hμL.le hssc hzc hmin hbud ?_
  intro x hx
  rw [hval_min, sub_zero]
  exact chainFunc_lower_on_terminal hL hμ0 hμL hx

end CertificateData

end WeightedOracleComplexity.Proofs
