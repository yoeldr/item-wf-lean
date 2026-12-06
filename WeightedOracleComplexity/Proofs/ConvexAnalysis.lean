module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import WeightedOracleComplexity.Proofs.Basic

/-!
# Convex Analysis Toolkit, Projection Interpolant, and Weight Transfer

This file provides the shared convex analysis machinery used by both the ITEM-wf upper bound
(Section 6) and the zero-chain lower bound (Section 3):

* **Smooth strongly convex toolkit**:
  - First-order strong convexity inequality (`IsSmoothStronglyConvex.first_order_lower`),
  - Descent lemma (`IsSmoothStronglyConvex.descent_lemma`),
  - Gradient vanishing at minimizers (`IsSmoothStronglyConvex.gradient_eq_zero_of_isMinimizer`),
  - Interpolation slack `interpSlack` (`Δ(x, z)`, Definition 6.1, Eq. (6.1)) and its nonnegativity
    (`interpSlack_nonneg`, Eq. (6.2)).
* **Convex projection and Moreau envelope**:
  - Euclidean projection `projK` onto a nonempty complete convex set `K ⊆ ℝ^d`,
  - Variational inequality, uniqueness, firm nonexpansiveness, and nonexpansiveness,
  - Moreau-envelope gradient
    `HasGradientAt (fun x ↦ (1 / 2) * ‖x - projK ... x‖ ^ 2) (x - projK ... x) x`.
* **Projection-based interpolant and elimination**:
  - Lemma 3.3 (`L:smoothed-interpolant`): `smoothedInterpolant_isSmoothStronglyConvex`,
    `gradient_smoothedInterpolant`, `smoothedInterpolant_isMinimizer`,
  - Lemma 3.4 (`L:face-exchange`): `face_exchange` (elimination by weight transfer on a finite
    convex hull).
-/

@[expose] public section

open scoped Gradient Topology

namespace WeightedOracleComplexity

/-! ### First-order inequalities for smooth strongly convex functions -/

section SmoothStronglyConvex

variable {d : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- If `xStar` is a global minimizer of `f ∈ ℱ_{μ,L}(ℝ^d)`, then `∇ f(xStar) = 0`. -/
lemma IsSmoothStronglyConvex.gradient_eq_zero_of_isMinimizer
    (_hf : IsSmoothStronglyConvex μ L f) {xStar : EuclideanSpace ℝ (Fin d)}
    (hx : IsMinimizer f xStar) :
    ∇ f xStar = 0 := by
  have hmin : IsLocalMin f xStar := Filter.Eventually.of_forall hx
  have hfderiv : fderiv ℝ f xStar = 0 := hmin.fderiv_eq_zero
  rw [gradient, hfderiv, map_zero]

/-- Directional derivative along a ray `s ↦ x + s • v` in terms of the gradient. -/
lemma hasDerivAt_comp_add_smul {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hg : DifferentiableAt ℝ g (x + t • v)) :
    HasDerivAt (fun s : ℝ ↦ g (x + s • v)) (inner ℝ (∇ g (x + t • v)) v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt t hline
  have heval : fderiv ℝ g (x + t • v) v = inner ℝ (∇ g (x + t • v)) v := by
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
  rw [heval] at hcomp
  exact hcomp

/-- First-order strong convexity inequality from `StrongConvexOn` and differentiability at `x`. -/
lemma first_order_lower_of_strongConvexOn {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hdg : DifferentiableAt ℝ g x)
    (hconv : StrongConvexOn Set.univ μ g) :
    g x + inner ℝ (∇ g x) (y - x) + (μ / 2) * ‖y - x‖ ^ 2 ≤ g y := by
  have hderiv :
      HasDerivAt (fun s : ℝ ↦ g (x + s • (y - x))) (inner ℝ (∇ g x) (y - x)) 0 := by
    have h := hasDerivAt_comp_add_smul (g := g) (x := x) (v := y - x) (t := 0) (by simpa using hdg)
    simpa using h
  have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (g (x + t • (y - x)) - g x))
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (∇ g x) (y - x))) := by
    have h := hderiv.tendsto_slope_zero_right
    simpa [slope_def_field, smul_eq_mul, div_eq_inv_mul] using h
  have hrhs : Filter.Tendsto
      (fun t : ℝ ↦ g y - g x - (1 - t) * ((μ / 2) * ‖y - x‖ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (g y - g x - (μ / 2) * ‖y - x‖ ^ 2)) := by
    have hc : Continuous (fun t : ℝ ↦ g y - g x - (1 - t) * ((μ / 2) * ‖y - x‖ ^ 2)) := by
      fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ * (g (x + t • (y - x)) - g x) ≤
        g y - g x - (1 - t) * ((μ / 2) * ‖y - x‖ ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hineq := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le
      (by ring)
    rw [← hpt, smul_eq_mul, smul_eq_mul, norm_sub_rev] at hineq
    have hmul : g (x + t • (y - x)) - g x ≤
        t * (g y - g x - (1 - t) * ((μ / 2) * ‖y - x‖ ^ 2)) := by
      linarith
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ht.1.le)
    rwa [inv_mul_cancel_left₀ ht.1.ne'] at this
  have hle : inner ℝ (∇ g x) (y - x) ≤ g y - g x - (μ / 2) * ‖y - x‖ ^ 2 :=
    le_of_tendsto_of_tendsto hslope hrhs hev
  linarith

/-- First-order strong convexity for `f ∈ ℱ_{μ,L}(ℝ^d)`:
`f(x) + ⟪∇ f(x), y - x⟫ + (μ / 2) ‖y - x‖^2 ≤ f(y)`. -/
lemma IsSmoothStronglyConvex.first_order_lower (hf : IsSmoothStronglyConvex μ L f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f x + inner ℝ (∇ f x) (y - x) + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y :=
  first_order_lower_of_strongConvexOn (hf.differentiable x) hf.strongConvex

/-- For `μ ≥ 0`, any stationary point of `f ∈ ℱ_{μ,L}(ℝ^d)` is a global minimizer. -/
lemma IsSmoothStronglyConvex.isMinimizer_of_gradient_eq_zero
    (hf : IsSmoothStronglyConvex μ L f) (hμ : 0 ≤ μ)
    {xStar : EuclideanSpace ℝ (Fin d)} (hgrad : ∇ f xStar = 0) :
    IsMinimizer f xStar := by
  intro y
  have h := hf.first_order_lower xStar y
  rw [hgrad, inner_zero_left, add_zero] at h
  have hnonneg : 0 ≤ (μ / 2) * ‖y - xStar‖ ^ 2 := by positivity
  linarith

/-- Descent lemma for any differentiable function with `L`-Lipschitz gradient:
`f(y) ≤ f(x) + ⟪∇ f(x), y - x⟫ + (L / 2) ‖y - x‖^2`. -/
lemma descent_lemma_of_lipschitzGrad {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdg : Differentiable ℝ g)
    (hlip : ∀ u v, ‖∇ g u - ∇ g v‖ ≤ L * ‖u - v‖)
    (x y : EuclideanSpace ℝ (Fin d)) :
    g y ≤ g x + inner ℝ (∇ g x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  set v : EuclideanSpace ℝ (Fin d) := y - x
  let ψ : ℝ → ℝ := fun t ↦
    g (x + t • v) - g x - t * inner ℝ (∇ g x) v - (L / 2) * t ^ 2 * ‖v‖ ^ 2
  let ψ' : ℝ → ℝ := fun t ↦
    inner ℝ (∇ g (x + t • v) - ∇ g x) v - L * t * ‖v‖ ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ g (x + s • v)) (inner ℝ (∇ g (x + t • v)) v) t :=
      hasDerivAt_comp_add_smul (hdg (x + t • v))
    have h2 : HasDerivAt (fun s : ℝ ↦ g x) 0 t := hasDerivAt_const t (g x)
    have h3 : HasDerivAt (fun s : ℝ ↦ s * inner ℝ (∇ g x) v) (inner ℝ (∇ g x) v) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (∇ g x) v)
    have h4 :
        HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖v‖ ^ 2) (L * t * ‖v‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have hmul := (hsq.const_mul (L / 2)).mul_const (‖v‖ ^ 2)
      convert hmul using 1
      ring
    have hall := ((h1.sub h2).sub h3).sub h4
    convert hall using 1
    simp only [ψ', inner_sub_left]
    ring
  have hcont : ContinuousOn ψ (Set.Icc 0 1) :=
    fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope ψ ψ' (show (0 : ℝ) < 1 by norm_num) hcont (fun t _ ↦ hderiv t)
  have hψ'c : ψ' c ≤ 0 := by
    have hcs : inner ℝ (∇ g (x + c • v) - ∇ g x) v ≤
        ‖∇ g (x + c • v) - ∇ g x‖ * ‖v‖ :=
      real_inner_le_norm _ _
    have hlc : ‖∇ g (x + c • v) - ∇ g x‖ ≤ L * (c * ‖v‖) := by
      have h := hlip (x + c • v) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.1.le] at h
      exact h
    have hmul : ‖∇ g (x + c • v) - ∇ g x‖ * ‖v‖ ≤ L * c * ‖v‖ ^ 2 := by
      calc ‖∇ g (x + c • v) - ∇ g x‖ * ‖v‖
          ≤ (L * (c * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hlc (norm_nonneg v)
        _ = L * c * ‖v‖ ^ 2 := by ring
    dsimp only [ψ']
    linarith
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = g y - g x - inner ℝ (∇ g x) v - (L / 2) * ‖v‖ ^ 2 := by
    simp [ψ, v]
  rw [hψ1, hψ0, sub_zero, sub_zero, div_one] at hslope
  linarith

/-- Descent lemma for `f ∈ ℱ_{μ,L}(ℝ^d)`:
`f(y) ≤ f(x) + ⟪∇ f(x), y - x⟫ + (L / 2) ‖y - x‖^2`. -/
lemma IsSmoothStronglyConvex.descent_lemma (hf : IsSmoothStronglyConvex μ L f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ f x + inner ℝ (∇ f x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 :=
  descent_lemma_of_lipschitzGrad hf.differentiable hf.lipschitzGrad x y

end SmoothStronglyConvex

namespace Proofs

/-! ### Elementary gradient rules -/

section GradientHelpers

variable {d : ℕ}

/-- A quadratic error `c * ‖y - x‖^2` is `o(y - x)` as `y → x`. -/
lemma isLittleO_const_mul_norm_sub_sq (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (fun y ↦ c * ‖y - x‖ ^ 2) =o[𝓝 x] (fun y ↦ y - x) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    filter_upwards with y
    simp [mul_nonneg hε.le (norm_nonneg _)]
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    have hδ : 0 < ε / |c| := div_pos hε hcpos
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_norm, sq]
    calc |c| * (‖y - x‖ * ‖y - x‖)
        = (|c| * ‖y - x‖) * ‖y - x‖ := by ring
      _ ≤ (|c| * (ε / |c|)) * ‖y - x‖ := by
          gcongr
      _ = ε * ‖y - x‖ := by field_simp

/-- The gradient of `x ↦ (1 / 2) * ‖x - c‖^2` at `x` is `x - c`. -/
lemma hasGradientAt_half_norm_sub_sq (c x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) (x - c) x := by
  rw [hasGradientAt_iff_isLittleO]
  have heq : (fun y ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2 - (1 / 2 : ℝ) * ‖x - c‖ ^ 2 -
      inner ℝ (x - c) (y - x)) = (fun y ↦ (1 / 2 : ℝ) * ‖y - x‖ ^ 2) := by
    funext y
    have hsplit : y - c = (x - c) + (y - x) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  rw [heq]
  exact isLittleO_const_mul_norm_sub_sq (1 / 2) x

/-- The gradient of `x ↦ (1 / 2) * ‖x‖^2` at `x` is `x`. -/
lemma hasGradientAt_half_norm_sq (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
  simpa using hasGradientAt_half_norm_sub_sq (0 : EuclideanSpace ℝ (Fin d)) x

/-- Scalar multiplication rule for `HasGradientAt`. -/
lemma hasGradientAt_const_mul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {f' x : EuclideanSpace ℝ (Fin d)} (hf : HasGradientAt f f' x) (c : ℝ) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_isLittleO] at hf ⊢
  have h := hf.const_mul_left c
  convert h using 1
  funext y
  rw [real_inner_smul_left]
  ring

/-- Addition rule for `HasGradientAt`. -/
lemma hasGradientAt_add {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {f' g' x : EuclideanSpace ℝ (Fin d)}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_isLittleO] at hf hg ⊢
  have h := hf.add hg
  convert h using 1
  funext y
  rw [inner_add_left]
  ring

/-- Subtraction rule for `HasGradientAt`. -/
lemma hasGradientAt_sub {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {f' g' x : EuclideanSpace ℝ (Fin d)}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_isLittleO] at hf hg ⊢
  have h := hf.sub hg
  convert h using 1
  funext y
  rw [inner_sub_left]
  ring

/-- Gradient of the linear functional `y ↦ ⟪v, y⟫`. -/
lemma hasGradientAt_inner_const_left (v x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ inner ℝ v y) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).hasFDerivAt

end GradientHelpers

/-! ### Interpolation slack `Δ(x, z)` (Definition 6.1, Eqs. (6.1)–(6.2)) -/

section InterpolationSlack

variable {d : ℕ}

/-- The single gradient step `x^+ := x - L⁻¹ • ∇ f(x)` (Definition 6.1). -/
noncomputable def gradStep (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - L⁻¹ • ∇ f x

/-- At a minimizer `x_*` of `f ∈ ℱ_{μ,L}(ℝ^d)`, `x_*^+ = x_*`. -/
lemma gradStep_eq_self_of_isMinimizer {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex μ L f) {xStar : EuclideanSpace ℝ (Fin d)}
    (hx : IsMinimizer f xStar) :
    gradStep L f xStar = xStar := by
  simp [gradStep, hf.gradient_eq_zero_of_isMinimizer hx]

/-- The smooth strongly convex interpolation slack `Δ(x, z)` (Definition 6.1, Eq. (6.1)):
`Δ(x, z) := f(x) - f(z) - ⟪∇ f(z), x - z⟫ - (1 / (2 L)) ‖∇ f(x) - ∇ f(z)‖^2`
`           - (μ / (2 (1 - μ / L))) ‖x^+ - z^+‖^2`. -/
noncomputable def interpSlack (μ L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x - f z - inner ℝ (∇ f z) (x - z)
    - (1 / (2 * L)) * ‖∇ f x - ∇ f z‖ ^ 2
    - (μ / (2 * (1 - μ / L))) * ‖gradStep L f x - gradStep L f z‖ ^ 2

/-- Smooth strongly convex interpolation inequality `Δ(x, z) ≥ 0` (Eq. (6.2)).

Proof via the shifted convex function `h(y) = f(y) - (μ / 2) ‖y‖^2`, which satisfies the
`(L - μ)`-descent inequality directly from `f`'s descent lemma; minimizing
`y ↦ h(y) - ⟪∇ h(z), y⟫` along one `(L - μ)⁻¹`-gradient step from `x` yields cocoercivity of `h`,
which expands identically to `0 ≤ Δ(x, z)`. -/
theorem interpSlack_nonneg {μ L : ℝ} (hL : 0 < L) (hμL : μ < L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    (x z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ interpSlack μ L f x z := by
  set M : ℝ := L - μ
  have hM : 0 < M := sub_pos.mpr hμL
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f y - (μ / 2) * ‖y‖ ^ 2
  have hh_grad : ∀ y, HasGradientAt h (∇ f y - μ • y) y := by
    intro y
    have h1 := (hf.differentiable y).hasGradientAt
    have h2 := hasGradientAt_const_mul (hasGradientAt_half_norm_sq y) μ
    convert hasGradientAt_sub h1 h2 using 1
    funext w
    dsimp only [h]
    ring
  have hh_conv : ConvexOn ℝ Set.univ h := strongConvexOn_iff_convex.mp hf.strongConvex
  have hh_lower : ∀ u v, h u + inner ℝ (∇ f u - μ • u) (v - u) ≤ h v := by
    intro u v
    have hsc : StrongConvexOn Set.univ 0 h := strongConvexOn_zero.mpr hh_conv
    have hlow := first_order_lower_of_strongConvexOn (y := v) (hh_grad u).differentiableAt hsc
    rw [(hh_grad u).gradient] at hlow
    simpa using hlow
  have hh_descent : ∀ u v,
      h v ≤ h u + inner ℝ (∇ f u - μ • u) (v - u) + (M / 2) * ‖v - u‖ ^ 2 := by
    intro u v
    have hf_desc := hf.descent_lemma u v
    have hnorm : ‖v‖ ^ 2 - ‖u‖ ^ 2 - 2 * inner ℝ u (v - u) = ‖v - u‖ ^ 2 := by
      have hadd := norm_add_sq_real u (v - u)
      rw [show u + (v - u) = v by abel] at hadd
      linarith
    have hsub : h v - h u - inner ℝ (∇ f u - μ • u) (v - u) =
        f v - f u - inner ℝ (∇ f u) (v - u) - (μ / 2) * ‖v - u‖ ^ 2 := by
      simp only [h, inner_sub_left, real_inner_smul_left]
      rw [← hnorm]
      ring
    dsimp only [M]
    linarith
  -- Apply the one-step gradient descent bound to `g(y) = h(y) - ⟪∇ h(z), y⟫` at `u = x`.
  let g_grad_x : EuclideanSpace ℝ (Fin d) := (∇ f x - μ • x) - (∇ f z - μ • z)
  let v : EuclideanSpace ℝ (Fin d) := x - M⁻¹ • g_grad_x
  have hgv_ge :
      h z - inner ℝ (∇ f z - μ • z) z ≤ h v - inner ℝ (∇ f z - μ • z) v := by
    have h1 := hh_lower z v
    rw [inner_sub_right] at h1
    linarith
  have hgv_le : h v - inner ℝ (∇ f z - μ • z) v ≤
      h x - inner ℝ (∇ f z - μ • z) x - (1 / (2 * M)) * ‖g_grad_x‖ ^ 2 := by
    have h2 := hh_descent x v
    have hvx : v - x = -(M⁻¹ • g_grad_x) := by
      simp [v]
    have hinner_diff :
        inner ℝ (∇ f x - μ • x) (v - x) - inner ℝ (∇ f z - μ • z) (v - x) =
          -M⁻¹ * ‖g_grad_x‖ ^ 2 := by
      rw [← inner_sub_left, hvx, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    have hnorm_vx : (M / 2) * ‖v - x‖ ^ 2 = (1 / (2 * M)) * ‖g_grad_x‖ ^ 2 := by
      rw [hvx, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), mul_pow]
      have hMne : M ≠ 0 := hM.ne'
      field_simp
    have hlin : inner ℝ (∇ f z - μ • z) v - inner ℝ (∇ f z - μ • z) x =
        inner ℝ (∇ f z - μ • z) (v - x) :=
      (inner_sub_right (∇ f z - μ • z) v x).symm
    have hcombine : -M⁻¹ * ‖g_grad_x‖ ^ 2 + (1 / (2 * M)) * ‖g_grad_x‖ ^ 2 =
        -(1 / (2 * M)) * ‖g_grad_x‖ ^ 2 := by
      have hMne : M ≠ 0 := hM.ne'
      field_simp
      ring
    linarith
  have hcoco : 0 ≤ h x - h z - inner ℝ (∇ f z - μ • z) (x - z) -
      (1 / (2 * M)) * ‖g_grad_x‖ ^ 2 := by
    rw [inner_sub_right]
    linarith
  -- Show the cocoercivity expression equals `interpSlack μ L f x z` identically.
  suffices heq : interpSlack μ L f x z =
      h x - h z - inner ℝ (∇ f z - μ • z) (x - z) - (1 / (2 * M)) * ‖g_grad_x‖ ^ 2 by
    linarith
  set dx : EuclideanSpace ℝ (Fin d) := x - z
  set dg : EuclideanSpace ℝ (Fin d) := ∇ f x - ∇ f z
  have hgg : g_grad_x = dg - μ • dx := by
    simp only [g_grad_x, dg, dx, smul_sub]
    abel
  have hstep : gradStep L f x - gradStep L f z = dx - L⁻¹ • dg := by
    simp only [gradStep, dx, dg, smul_sub]
    abel
  have hnorm_h : h x - h z - inner ℝ (∇ f z - μ • z) dx =
      f x - f z - inner ℝ (∇ f z) dx - (μ / 2) * ‖dx‖ ^ 2 := by
    have hsq : ‖x‖ ^ 2 - ‖z‖ ^ 2 - 2 * inner ℝ z dx = ‖dx‖ ^ 2 := by
      have hadd := norm_add_sq_real z dx
      rw [show z + dx = x by simp [dx]] at hadd
      linarith
    simp only [h, inner_sub_left, real_inner_smul_left]
    rw [← hsq]
    ring
  have hnorm_gg : ‖g_grad_x‖ ^ 2 =
      ‖dg‖ ^ 2 - 2 * μ * inner ℝ dg dx + μ ^ 2 * ‖dx‖ ^ 2 := by
    rw [hgg, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hnorm_step : ‖gradStep L f x - gradStep L f z‖ ^ 2 =
      ‖dx‖ ^ 2 - 2 * L⁻¹ * inner ℝ dg dx + (L⁻¹) ^ 2 * ‖dg‖ ^ 2 := by
    rw [hstep, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp only [interpSlack]
  rw [hnorm_h, hnorm_gg, hnorm_step]
  have hLne : L ≠ 0 := hL.ne'
  have hMne : M ≠ 0 := hM.ne'
  have hqbar : 1 - μ / L = M / L := by
    dsimp only [M]
    field_simp
  rw [hqbar]
  dsimp only [M]
  have hLMne : L - μ ≠ 0 := hM.ne'
  field_simp
  ring

end InterpolationSlack

/-! ### Projection onto a nonempty complete convex set and Moreau envelope -/

section ConvexProjection

variable {d : ℕ}

/-- Euclidean projection onto a nonempty complete convex set `K ⊆ ℝ^d`. -/
noncomputable def projK (K : Set (EuclideanSpace ℝ (Fin d)))
    (hKne : K.Nonempty) (hKcomp : IsComplete K) (hKconv : Convex ℝ K)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hKne hKcomp hKconv x)

variable {K : Set (EuclideanSpace ℝ (Fin d))}
  {hKne : K.Nonempty} {hKcomp : IsComplete K} {hKconv : Convex ℝ K}

lemma projK_mem (x : EuclideanSpace ℝ (Fin d)) :
    projK K hKne hKcomp hKconv x ∈ K :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hKne hKcomp hKconv x)).1

lemma projK_norm_eq_iInf (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - projK K hKne hKcomp hKconv x‖ =
      ⨅ w : K, ‖x - (w : EuclideanSpace ℝ (Fin d))‖ :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hKne hKcomp hKconv x)).2

lemma projK_norm_le (x : EuclideanSpace ℝ (Fin d))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ K) :
    ‖x - projK K hKne hKcomp hKconv x‖ ≤ ‖x - w‖ := by
  rw [projK_norm_eq_iInf]
  have hbdd : BddBelow (Set.range fun y : K ↦ ‖x - (y : EuclideanSpace ℝ (Fin d))‖) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩
  exact ciInf_le hbdd ⟨w, hw⟩

lemma projK_norm_sq_le (x : EuclideanSpace ℝ (Fin d))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ K) :
    ‖x - projK K hKne hKcomp hKconv x‖ ^ 2 ≤ ‖x - w‖ ^ 2 := by
  have h := projK_norm_le (hKne := hKne) (hKcomp := hKcomp) (hKconv := hKconv) x hw
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Variational inequality characterizing `projK`:
`⟪x - projK x, w - projK x⟫ ≤ 0` for `w ∈ K`. -/
lemma projK_inner_le_zero (x : EuclideanSpace ℝ (Fin d))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ K) :
    inner ℝ (x - projK K hKne hKcomp hKconv x) (w - projK K hKne hKcomp hKconv x) ≤ 0 := by
  have hiff := norm_eq_iInf_iff_real_inner_le_zero hKconv (u := x)
    (projK_mem (hKne := hKne) (hKcomp := hKcomp) (hKconv := hKconv) x)
  exact (hiff.mp (projK_norm_eq_iInf x)) w hw

/-- Uniqueness of the projection from the variational inequality. -/
lemma projK_eq_of_inner_le_zero {x v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ K)
    (hvar : ∀ w ∈ K, inner ℝ (x - v) (w - v) ≤ 0) :
    projK K hKne hKcomp hKconv x = v := by
  set p := projK K hKne hKcomp hKconv x
  have h1 : inner ℝ (x - p) (v - p) ≤ 0 := projK_inner_le_zero x hv
  have h2 : inner ℝ (x - v) (p - v) ≤ 0 := hvar p (projK_mem x)
  have h2' : inner ℝ (v - x) (v - p) ≤ 0 := by
    have : inner ℝ (v - x) (v - p) = inner ℝ (x - v) (p - v) := by
      rw [← neg_sub x v, ← neg_sub p v, inner_neg_left, inner_neg_right, neg_neg]
    linarith
  have hsum : inner ℝ (v - p) (v - p) ≤ 0 := by
    calc inner ℝ (v - p) (v - p)
        = inner ℝ ((v - x) + (x - p)) (v - p) := by rw [show (v - x) + (x - p) = v - p by abel]
      _ = inner ℝ (v - x) (v - p) + inner ℝ (x - p) (v - p) := inner_add_left _ _ _
      _ ≤ 0 := by linarith
  rw [real_inner_self_eq_norm_sq] at hsum
  have hzero : ‖v - p‖ = 0 := by nlinarith [norm_nonneg (v - p)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- If `x ∈ K`, then `projK K x = x`. -/
lemma projK_eq_self {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) :
    projK K hKne hKcomp hKconv x = x :=
  projK_eq_of_inner_le_zero hx (fun _ _ ↦ by simp)

/-- Firm nonexpansiveness of `projK`: `‖p(x) - p(y)‖^2 ≤ ⟪x - y, p(x) - p(y)⟫`. -/
lemma projK_firmly_nonexpansive (x y : EuclideanSpace ℝ (Fin d)) :
    ‖projK K hKne hKcomp hKconv x - projK K hKne hKcomp hKconv y‖ ^ 2 ≤
      inner ℝ (x - y) (projK K hKne hKcomp hKconv x - projK K hKne hKcomp hKconv y) := by
  set px := projK K hKne hKcomp hKconv x
  set py := projK K hKne hKcomp hKconv y
  have h1 : inner ℝ (x - px) (py - px) ≤ 0 := projK_inner_le_zero x (projK_mem y)
  have h2 : inner ℝ (y - py) (px - py) ≤ 0 := projK_inner_le_zero y (projK_mem x)
  have h1' : inner ℝ (px - x) (px - py) ≤ 0 := by
    have : inner ℝ (px - x) (px - py) = inner ℝ (x - px) (py - px) := by
      rw [← neg_sub x px, ← neg_sub py px, inner_neg_left, inner_neg_right, neg_neg]
    linarith
  have hsum : inner ℝ ((px - py) - (x - y)) (px - py) ≤ 0 := by
    have : (px - py) - (x - y) = (px - x) + (y - py) := by abel
    rw [this, inner_add_left]
    linarith
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hsum
  linarith

/-- Nonexpansiveness of `projK`: `‖projK x - projK y‖ ≤ ‖x - y‖`. -/
lemma projK_nonexpansive (x y : EuclideanSpace ℝ (Fin d)) :
    ‖projK K hKne hKcomp hKconv x - projK K hKne hKcomp hKconv y‖ ≤ ‖x - y‖ := by
  set px := projK K hKne hKcomp hKconv x
  set py := projK K hKne hKcomp hKconv y
  by_cases h0 : ‖px - py‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖px - py‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hfirm := projK_firmly_nonexpansive (hKne := hKne) (hKcomp := hKcomp) (hKconv := hKconv) x y
    have hcs : inner ℝ (x - y) (px - py) ≤ ‖x - y‖ * ‖px - py‖ := real_inner_le_norm _ _
    have hsq : ‖px - py‖ * ‖px - py‖ ≤ ‖x - y‖ * ‖px - py‖ := by
      rw [← sq]
      exact hfirm.trans hcs
    exact le_of_mul_le_mul_right hsq hpos

/-- Moreau-envelope gradient identity:
`∇ (x ↦ (1 / 2) * ‖x - projK K x‖^2) x = x - projK K x`. -/
theorem hasGradientAt_moreau_dist_sq (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ‖y - projK K hKne hKcomp hKconv y‖ ^ 2)
      (x - projK K hKne hKcomp hKconv x) x := by
  set p := projK K hKne hKcomp hKconv
  rw [hasGradientAt_iff_isLittleO]
  have hbound : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖(1 / 2 : ℝ) * ‖y - p y‖ ^ 2 - (1 / 2 : ℝ) * ‖x - p x‖ ^ 2 -
        inner ℝ (x - p x) (y - x)‖ ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
    intro y
    have hupper : (1 / 2 : ℝ) * ‖y - p y‖ ^ 2 - (1 / 2 : ℝ) * ‖x - p x‖ ^ 2 -
        inner ℝ (x - p x) (y - x) ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
      have hpxK : p x ∈ K := projK_mem (hKne := hKne) (hKcomp := hKcomp) (hKconv := hKconv) x
      have hle := projK_norm_sq_le (hKne := hKne) (hKcomp := hKcomp) (hKconv := hKconv) y hpxK
      have hexp : ‖y - p x‖ ^ 2 =
          ‖x - p x‖ ^ 2 + 2 * inner ℝ (x - p x) (y - x) + ‖y - x‖ ^ 2 := by
        have hsplit : y - p x = (x - p x) + (y - x) := by abel
        rw [hsplit, norm_add_sq_real]
      linarith
    have hlower : 0 ≤ (1 / 2 : ℝ) * ‖y - p y‖ ^ 2 - (1 / 2 : ℝ) * ‖x - p x‖ ^ 2 -
        inner ℝ (x - p x) (y - x) := by
      have hpyK : p y ∈ K := projK_mem (hKne := hKne) (hKcomp := hKcomp) (hKconv := hKconv) y
      have hvar : inner ℝ (x - p x) (p y - p x) ≤ 0 := projK_inner_le_zero x hpyK
      have hsplit : y - p y = (x - p x) + ((y - x) - (p y - p x)) := by abel
      have hexp : ‖y - p y‖ ^ 2 = ‖x - p x‖ ^ 2 +
          2 * inner ℝ (x - p x) ((y - x) - (p y - p x)) + ‖(y - x) - (p y - p x)‖ ^ 2 := by
        rw [hsplit, norm_add_sq_real]
      rw [inner_sub_right] at hexp
      nlinarith [sq_nonneg ‖(y - x) - (p y - p x)‖]
    rw [Real.norm_of_nonneg hlower]
    exact hupper
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [(Asymptotics.isLittleO_iff.mp (isLittleO_const_mul_norm_sub_sq (1 / 2) x)) hε]
    with y hy
  have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnonneg] at hy
  exact (hbound y).trans hy

/-! ### Finite convex hull helpers -/

lemma convexHull_range_nonempty {I : Type*} [Nonempty I]
    (s : I → EuclideanSpace ℝ (Fin d)) :
    (convexHull ℝ (Set.range s)).Nonempty :=
  ⟨s (Classical.arbitrary I), subset_convexHull ℝ _ ⟨Classical.arbitrary I, rfl⟩⟩

lemma convexHull_range_isCompact {I : Type*} [Finite I]
    (s : I → EuclideanSpace ℝ (Fin d)) :
    IsCompact (convexHull ℝ (Set.range s)) :=
  (Set.finite_range s).isCompact_convexHull ℝ

lemma convexHull_range_isComplete {I : Type*} [Finite I]
    (s : I → EuclideanSpace ℝ (Fin d)) :
    IsComplete (convexHull ℝ (Set.range s)) :=
  (convexHull_range_isCompact s).isComplete

/-- Every point in `convexHull ℝ (Set.range s)` for a finite family `s : I → ℝ^d` admits a
convex representation `∑ i, α i • s i = x` with `α i ≥ 0` and `∑ i, α i = 1`. -/
lemma exists_convex_rep_of_mem_convexHull_range {I : Type*} [Fintype I]
    (s : I → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ (Set.range s)) :
    ∃ α : I → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ ∑ i, α i • s i = x := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hx
  rcases hx with ⟨t, w, hw0, hw1, hcomb⟩
  refine ⟨fun i ↦ if i ∈ t then w i else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · exact hw0 i hi
    · exact le_rfl
  · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hw1
  · rw [Finset.affineCombination_eq_linear_combination t s w hw1] at hcomb
    rw [← hcomb]
    have hsub := Finset.sum_subset (Finset.subset_univ t)
      (f := fun i ↦ (if i ∈ t then w i else 0) • s i) (fun i _ hi ↦ by simp [hi])
    rw [← hsub]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

end ConvexProjection

/-! ### Lemma 3.3 (`L:smoothed-interpolant`): Projection-based interpolant -/

section SmoothedInterpolant

variable {d : ℕ}

/-- Quadratic lower support `Q_s(x) := (L / 2) ‖x - x_*‖^2 - ((L - μ) / 2) ‖x - s‖^2`
(Eq. (3.5)). -/
noncomputable def supportQuadratic (μ L : ℝ)
    (xStar s x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (L / 2) * ‖x - xStar‖ ^ 2 - ((L - μ) / 2) * ‖x - s‖ ^ 2

/-- Gradient of the support quadratic `Q_s`. -/
lemma hasGradientAt_supportQuadratic (μ L : ℝ)
    (xStar s x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (supportQuadratic μ L xStar s)
      (μ • (x - xStar) + (L - μ) • (s - xStar)) x := by
  have h1 := hasGradientAt_const_mul (hasGradientAt_half_norm_sub_sq xStar x) L
  have h2 := hasGradientAt_const_mul (hasGradientAt_half_norm_sub_sq s x) (L - μ)
  have hsub := hasGradientAt_sub h1 h2
  have hfun : (fun y ↦ L * ((1 / 2 : ℝ) * ‖y - xStar‖ ^ 2) -
      (L - μ) * ((1 / 2 : ℝ) * ‖y - s‖ ^ 2)) = supportQuadratic μ L xStar s := by
    funext y
    simp only [supportQuadratic]
    ring
  have hvec : L • (x - xStar) - (L - μ) • (x - s) =
      μ • (x - xStar) + (L - μ) • (s - xStar) := by
    module
  rwa [hfun, hvec] at hsub

/-- Subtracting `(μ / 2) ‖x‖^2` from `supportQuadratic μ L xStar s x` leaves an affine
function. -/
lemma supportQuadratic_sub_quad_eq (μ L : ℝ)
    (xStar s x : EuclideanSpace ℝ (Fin d)) :
    supportQuadratic μ L xStar s x - (μ / 2) * ‖x‖ ^ 2 =
      inner ℝ ((L - μ) • s - L • xStar) x
        + (L / 2) * ‖xStar‖ ^ 2 - ((L - μ) / 2) * ‖s‖ ^ 2 := by
  simp only [supportQuadratic, norm_sub_sq_real, inner_sub_left, real_inner_smul_left]
  rw [real_inner_comm s x, real_inner_comm xStar x]
  ring

/-- `supportQuadratic μ L xStar s` is `μ`-strongly convex on `ℝ^d`. -/
lemma supportQuadratic_strongConvexOn (μ L : ℝ)
    (xStar s : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ μ (supportQuadratic μ L xStar s) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [supportQuadratic_sub_quad_eq, inner_add_right, real_inner_smul_right, smul_eq_mul]
  have hconst : (L / 2) * ‖xStar‖ ^ 2 - ((L - μ) / 2) * ‖s‖ ^ 2 =
      (a + b) * ((L / 2) * ‖xStar‖ ^ 2 - ((L - μ) / 2) * ‖s‖ ^ 2) := by
    rw [hab, one_mul]
  linarith

/-- First-order lower bound for `supportQuadratic μ L xStar s`. -/
lemma supportQuadratic_first_order_lower (μ L : ℝ)
    (xStar s x y : EuclideanSpace ℝ (Fin d)) :
    supportQuadratic μ L xStar s x
      + inner ℝ (μ • (x - xStar) + (L - μ) • (s - xStar)) (y - x)
      + (μ / 2) * ‖y - x‖ ^ 2 ≤ supportQuadratic μ L xStar s y := by
  have hg := hasGradientAt_supportQuadratic μ L xStar s x
  have hlow := first_order_lower_of_strongConvexOn hg.differentiableAt
    (supportQuadratic_strongConvexOn μ L xStar s) (y := y)
  rwa [hg.gradient] at hlow

/-- The projection-based interpolant `F(x) := (L / 2) ‖x - x_*‖^2 - ((L - μ) / 2) dist^2(x, K)`
(Eq. (3.2)). -/
noncomputable def smoothedInterpolant (μ L : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (hKne : K.Nonempty) (hKcomp : IsComplete K) (hKconv : Convex ℝ K)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (L / 2) * ‖x - xStar‖ ^ 2 - ((L - μ) / 2) * ‖x - projK K hKne hKcomp hKconv x‖ ^ 2

variable {K : Set (EuclideanSpace ℝ (Fin d))}
  {hKne : K.Nonempty} {hKcomp : IsComplete K} {hKconv : Convex ℝ K}

lemma smoothedInterpolant_eq_supportQuadratic_projK (μ L : ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    smoothedInterpolant μ L xStar K hKne hKcomp hKconv x =
      supportQuadratic μ L xStar (projK K hKne hKcomp hKconv x) x := rfl

/-- Support inequality (Eq. (3.6)): `Q_s(x) ≤ F(x)` for every `s ∈ K`. -/
lemma supportQuadratic_le_smoothedInterpolant {μ L : ℝ} (hμL : μ ≤ L)
    (xStar : EuclideanSpace ℝ (Fin d)) {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ K)
    (x : EuclideanSpace ℝ (Fin d)) :
    supportQuadratic μ L xStar s x ≤
      smoothedInterpolant μ L xStar K hKne hKcomp hKconv x := by
  simp only [supportQuadratic, smoothedInterpolant]
  have hdist := projK_norm_sq_le (hKne := hKne) (hKcomp := hKcomp) (hKconv := hKconv) x hs
  have hcoeff : 0 ≤ (L - μ) / 2 := by linarith
  nlinarith

/-- Gradient formula for `F` (Lemma 3.3(i), Eq. (3.4)):
`HasGradientAt F (μ • (x - x_*) + (L - μ) • (projK K x - x_*)) x`. -/
theorem hasGradientAt_smoothedInterpolant (μ L : ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (smoothedInterpolant μ L xStar K hKne hKcomp hKconv)
      (μ • (x - xStar) + (L - μ) • (projK K hKne hKcomp hKconv x - xStar)) x := by
  have h1 := hasGradientAt_const_mul (hasGradientAt_half_norm_sub_sq xStar x) L
  have h2 := hasGradientAt_const_mul
    (hasGradientAt_moreau_dist_sq (hKne := hKne) (hKcomp := hKcomp) (hKconv := hKconv) x) (L - μ)
  have hsub := hasGradientAt_sub h1 h2
  have hfun : (fun y ↦ L * ((1 / 2 : ℝ) * ‖y - xStar‖ ^ 2) -
      (L - μ) * ((1 / 2 : ℝ) * ‖y - projK K hKne hKcomp hKconv y‖ ^ 2)) =
      smoothedInterpolant μ L xStar K hKne hKcomp hKconv := by
    funext y
    simp only [smoothedInterpolant]
    ring
  have hvec : L • (x - xStar) - (L - μ) • (x - projK K hKne hKcomp hKconv x) =
      μ • (x - xStar) + (L - μ) • (projK K hKne hKcomp hKconv x - xStar) := by
    module
  rwa [hfun, hvec] at hsub

/-- Explicit gradient of `smoothedInterpolant` (Lemma 3.3(i), Eq. (3.4)). -/
theorem gradient_smoothedInterpolant (μ L : ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    ∇ (smoothedInterpolant μ L xStar K hKne hKcomp hKconv) x =
      μ • (x - xStar) + (L - μ) • (projK K hKne hKcomp hKconv x - xStar) :=
  (hasGradientAt_smoothedInterpolant μ L xStar x).gradient

/-- Lemma 3.3(i) (`L:smoothed-interpolant`): `F ∈ ℱ_{μ,L}(ℝ^d)`. -/
theorem smoothedInterpolant_isSmoothStronglyConvex {μ L : ℝ} (hμ0 : 0 ≤ μ) (hμL : μ ≤ L)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    IsSmoothStronglyConvex μ L (smoothedInterpolant μ L xStar K hKne hKcomp hKconv) where
  differentiable x := (hasGradientAt_smoothedInterpolant μ L xStar x).differentiableAt
  strongConvex := by
    rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set z := a • x + b • y
    set p := projK K hKne hKcomp hKconv z
    have hpK : p ∈ K := projK_mem z
    have haff : (supportQuadratic μ L xStar p z - (μ / 2) * ‖z‖ ^ 2) =
        a * (supportQuadratic μ L xStar p x - (μ / 2) * ‖x‖ ^ 2) +
        b * (supportQuadratic μ L xStar p y - (μ / 2) * ‖y‖ ^ 2) := by
      simp only [supportQuadratic_sub_quad_eq, z, inner_add_right, real_inner_smul_right]
      have hconst : (L / 2) * ‖xStar‖ ^ 2 - ((L - μ) / 2) * ‖p‖ ^ 2 =
          (a + b) * ((L / 2) * ‖xStar‖ ^ 2 - ((L - μ) / 2) * ‖p‖ ^ 2) := by
        rw [hab, one_mul]
      linarith
    have hx := supportQuadratic_le_smoothedInterpolant (hKne := hKne) (hKcomp := hKcomp)
      (hKconv := hKconv) hμL xStar hpK x
    have hy := supportQuadratic_le_smoothedInterpolant (hKne := hKne) (hKcomp := hKcomp)
      (hKconv := hKconv) hμL xStar hpK y
    change smoothedInterpolant μ L xStar K hKne hKcomp hKconv z - (μ / 2) * ‖z‖ ^ 2 ≤ _
    rw [smoothedInterpolant_eq_supportQuadratic_projK]
    simp only [smul_eq_mul]
    nlinarith
  lipschitzGrad x y := by
    rw [gradient_smoothedInterpolant, gradient_smoothedInterpolant]
    set px := projK K hKne hKcomp hKconv x
    set py := projK K hKne hKcomp hKconv y
    have hdiff : (μ • (x - xStar) + (L - μ) • (px - xStar)) -
        (μ • (y - xStar) + (L - μ) • (py - xStar)) =
        μ • (x - y) + (L - μ) • (px - py) := by
      simp only [smul_sub]
      abel
    rw [hdiff]
    have hproj := projK_nonexpansive (hKne := hKne) (hKcomp := hKcomp) (hKconv := hKconv) x y
    calc ‖μ • (x - y) + (L - μ) • (px - py)‖
        ≤ ‖μ • (x - y)‖ + ‖(L - μ) • (px - py)‖ := norm_add_le _ _
      _ = μ * ‖x - y‖ + (L - μ) * ‖px - py‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hμ0,
            Real.norm_of_nonneg (sub_nonneg.mpr hμL)]
      _ ≤ μ * ‖x - y‖ + (L - μ) * ‖x - y‖ := by
          gcongr
      _ = L * ‖x - y‖ := by ring

/-- Lemma 3.3(ii) (`L:smoothed-interpolant`): if `x_* ∈ K`, then `F(x_*) = 0`. -/
theorem smoothedInterpolant_apply_xStar (μ L : ℝ)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ K) :
    smoothedInterpolant μ L xStar K hKne hKcomp hKconv xStar = 0 := by
  simp [smoothedInterpolant, projK_eq_self hxStar]

/-- Lemma 3.3(ii) (`L:smoothed-interpolant`): if `x_* ∈ K`, then `x_*` is a global minimizer of
`F`. -/
theorem smoothedInterpolant_isMinimizer {μ L : ℝ} (hμ0 : 0 ≤ μ) (hμL : μ ≤ L)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ K) :
    IsMinimizer (smoothedInterpolant μ L xStar K hKne hKcomp hKconv) xStar := by
  intro x
  rw [smoothedInterpolant_apply_xStar μ L hxStar]
  simp only [smoothedInterpolant]
  have hdist := projK_norm_sq_le (hKne := hKne) (hKcomp := hKcomp) (hKconv := hKconv) x hxStar
  have h1 : 0 ≤ (L - μ) / 2 := by linarith
  have h2 : 0 ≤ (μ / 2) * ‖x - xStar‖ ^ 2 := by positivity
  nlinarith

end SmoothedInterpolant

/-! ### Lemma 3.4 (`L:face-exchange`): Elimination by weight transfer -/

section FaceExchange

variable {d : ℕ}

/-- Lemma 3.4 (`L:face-exchange`): Elimination by weight transfer.

Let `K = conv{s_i : i ∈ I}` for a nonempty finite family of sites `s : I → ℝ^d`, let `k ∈ I`, and
let `x ∈ ℝ^d`. If there exists `z ∈ K` with `z ≠ s_k` such that `⟪s_k - z, s_i - x⟫ ≥ 0` for all
`i ∈ I`, then every convex representation `projK K x = ∑ i, α_i s_i` has `α_k = 0`. -/
theorem face_exchange {I : Type*} [Fintype I] [Nonempty I]
    (s : I → EuclideanSpace ℝ (Fin d))
    {k : I} {x z : EuclideanSpace ℝ (Fin d)}
    (hzK : z ∈ convexHull ℝ (Set.range s))
    (hzne : z ≠ s k)
    (hinner : ∀ i : I, 0 ≤ inner ℝ (s k - z) (s i - x))
    {α : I → ℝ} (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    (hrep : ∑ i, α i • s i =
      projK (convexHull ℝ (Set.range s)) (convexHull_range_nonempty s)
        (convexHull_range_isComplete s) (convex_convexHull ℝ _) x) :
    α k = 0 := by
  classical
  set K := convexHull ℝ (Set.range s)
  have hKne := convexHull_range_nonempty s
  have hKcomp := convexHull_range_isComplete s
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  set p := projK K hKne hKcomp hKconv x
  -- Step 1: `⟪s k - z, z - x⟫ ≥ 0` since `z ∈ K` and the half-space is convex.
  have hz_inner : 0 ≤ inner ℝ (s k - z) (z - x) := by
    have hsub : K ⊆ { y | 0 ≤ inner ℝ (s k - z) (y - x) } := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨i, rfl⟩
        exact hinner i
      · intro u hu v hv a b ha hb hab
        simp only [Set.mem_ofPred_eq] at hu hv ⊢
        have hsplit : a • u + b • v - x = a • (u - x) + b • (v - x) := by
          rw [smul_sub, smul_sub]
          have : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
          calc a • u + b • v - x = a • u + b • v - (a • x + b • x) := by rw [this]
            _ = a • u - a • x + (b • v - b • x) := by abel
        rw [hsplit, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        positivity
    exact hsub hzK
  -- Step 2: `⟪s k - z, s k - x⟫ ≥ ‖s k - z‖^2`.
  have hsk_inner : ‖s k - z‖ ^ 2 ≤ inner ℝ (s k - z) (s k - x) := by
    have hsplit : s k - x = (s k - z) + (z - x) := by abel
    rw [hsplit, inner_add_right, real_inner_self_eq_norm_sq]
    linarith
  -- Step 3: `⟪s k - z, p - x⟫ ≥ α k * ‖s k - z‖^2`.
  have hp_inner : α k * ‖s k - z‖ ^ 2 ≤ inner ℝ (s k - z) (p - x) := by
    have hpx : p - x = ∑ i, α i • (s i - x) := by
      rw [← hrep]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hα1, one_smul]
    rw [hpx, inner_sum]
    have hterm : α k * inner ℝ (s k - z) (s k - x) ≤
        ∑ i, inner ℝ (s k - z) (α i • (s i - x)) := by
      have hsingle := Finset.single_le_sum
        (f := fun i ↦ inner ℝ (s k - z) (α i • (s i - x)))
        (fun i _ ↦ by
          rw [real_inner_smul_right]
          exact mul_nonneg (hα0 i) (hinner i))
        (Finset.mem_univ k)
      rwa [real_inner_smul_right] at hsingle
    have hmul := mul_le_mul_of_nonneg_left hsk_inner (hα0 k)
    exact hmul.trans hterm
  -- Step 4: Transfer weight `α k` from `s k` to `z`, so `w ∈ K` and `w - p = -α k • (s k - z)`.
  let w : EuclideanSpace ℝ (Fin d) := ∑ i, α i • (if i = k then z else s i)
  have hwK : w ∈ K := by
    refine hKconv.sum_mem (fun i _ ↦ hα0 i) hα1 (fun i _ ↦ ?_)
    split_ifs
    · exact hzK
    · exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hwp : w - p = -(α k • (s k - z)) := by
    rw [← hrep]
    dsimp only [w]
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ i : I, α i • (if i = k then z else s i) - α i • s i =
        if i = k then -(α k • (s k - z)) else 0 := by
      intro i
      split_ifs with hik
      · subst hik
        rw [smul_sub, neg_sub]
      · exact sub_self _
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i]
    simp
  -- Step 5: Apply the variational inequality at `w ∈ K`.
  have hvar : inner ℝ (x - p) (w - p) ≤ 0 := projK_inner_le_zero x hwK
  rw [hwp, inner_neg_right, real_inner_smul_right] at hvar
  have hneg : -inner ℝ (x - p) (s k - z) = inner ℝ (s k - z) (p - x) := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  have hprod_le : α k * inner ℝ (s k - z) (p - x) ≤ 0 := by
    rw [← hneg]
    linarith
  have hsq_le : α k ^ 2 * ‖s k - z‖ ^ 2 ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hp_inner (hα0 k)
    nlinarith
  have hnorm_pos : 0 < ‖s k - z‖ ^ 2 := by
    have hne : s k - z ≠ 0 := sub_ne_zero.mpr hzne.symm
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hαsq : α k ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hsq_le hnorm_pos
  nlinarith [hα0 k]

end FaceExchange

end Proofs

end WeightedOracleComplexity
