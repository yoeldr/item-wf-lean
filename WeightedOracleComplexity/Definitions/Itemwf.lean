module

public import WeightedOracleComplexity.Definitions.ScalarRecurrence

/-!
# The ITEM-wf First-Order Method (Algorithm 1 — Definitions Only)

This file contains the pure definitions for Algorithm 1 (*ITEM-wf associated with `η`*) from
Section 6 of [arXiv:2609.33360](https://arxiv.org/abs/2609.33360), with no proofs or tactics.

Starting from `z_0 = x_0` and `v_{-1} = x_0`, for `k = 0, ..., N - 1`, ITEM-wf performs:
```
  x_k     = z_k + (a_{k+1} / ((1 - q) (1 - a_{k+1}))) * (z_k - v_{k-1})
  x_k^+   = x_k - L⁻¹ * ∇ f(x_k)
  h_k     = (x_k - x_k^+) - q * (x_k - z_k)
  v_k     = v_{k-1} - (c_{k+1} / b_{k+1}) * h_k
  z_{k+1} = (1 - a_{k+1}) * x_k^+ + a_{k+1} * v_k
```
and returns `z_N`.

We define ITEM-wf in two forms (shown to compute the exact same vector in `Proofs/Basic.lean`):
1. `itemwfOutput`: the direct recursive formula on `f` and `x₀` (used in Theorem 6.5).
2. `itemwfMethod : FirstOrderMethod N d`: the same algorithm packaged as a black-box
   deterministic `N`-query first-order method in `𝒜_{N,d}`.
-/

@[expose] public section

open scoped Gradient

namespace WeightedOracleComplexity

/-- The two-vector internal state `(z_k, v_{k-1})` maintained by ITEM-wf (Algorithm 1)
after `k` iterations. -/
structure ItemwfState (d : ℕ) where
  /-- Current iterate `z_k ∈ ℝ^d`. -/
  z : EuclideanSpace ℝ (Fin d)
  /-- Auxiliary momentum state `v_{k-1} ∈ ℝ^d`. -/
  v : EuclideanSpace ℝ (Fin d)

/-- The query point `x_k` evaluated by ITEM-wf at iteration `k` (`0 ≤ k < N`)
from state `(z_k, v_{k-1})` (Algorithm 1, line 3):
`x_k = z_k + (a_{k+1} / ((1 - q) (1 - a_{k+1}))) (z_k - v_{k-1})`. -/
noncomputable def itemwfQuery (N : ℕ) (q : ℝ) (w : WeightVector) (η : ℝ)
    {d : ℕ} (k : ℕ) (s : ItemwfState d) : EuclideanSpace ℝ (Fin d) :=
  let r := inducedRadius q w η
  let a := seqA N q r (k + 1)
  s.z + (a / ((1 - q) * (1 - a))) • (s.z - s.v)

/-- One iteration of ITEM-wf (Algorithm 1, lines 3–7), advancing state `(z_k, v_{k-1})`
to `(z_{k+1}, v_k)` given the gradient `g = ∇ f(x_k)` at the query point `x_k`. -/
noncomputable def itemwfStep (N : ℕ) (L q : ℝ) (w : WeightVector) (η : ℝ)
    {d : ℕ} (k : ℕ) (s : ItemwfState d)
    (g : EuclideanSpace ℝ (Fin d)) : ItemwfState d :=
  let r := inducedRadius q w η
  let a := seqA N q r (k + 1)
  let b := seqB N q r (k + 1)
  let c := itemwfC N q w η (k + 1)
  let x := itemwfQuery N q w η k s
  let xPlus := x - L⁻¹ • g
  let h := (x - xPlus) - q • (x - s.z)
  let vNext := s.v - (c / b) • h
  let zNext := (1 - a) • xPlus + a • vNext
  ⟨zNext, vNext⟩

/-- Direct recursive state trajectory `(z_k, v_{k-1})` of ITEM-wf (Algorithm 1) run on a
function `f : ℝ^d → ℝ` from initial point `x₀ ∈ ℝ^d`. -/
noncomputable def itemwfState (N : ℕ) (L q : ℝ) (w : WeightVector) (η : ℝ)
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → ItemwfState d
  | 0 => ⟨x₀, x₀⟩
  | k + 1 =>
    let s := itemwfState N L q w η f x₀ k
    itemwfStep N L q w η k s (∇ f (itemwfQuery N q w η k s))

/-- Output `z_N` produced by ITEM-wf (Algorithm 1) after `N` iterations on `f` starting at `x₀`. -/
noncomputable def itemwfOutput (N : ℕ) (L q : ℝ) (w : WeightVector) (η : ℝ)
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (itemwfState N L q w η f x₀ N).z

/-! ### Black-box `FirstOrderMethod N d` packaging -/

/-- Replay `k` iterations of ITEM-wf solely from `x₀` and the first `k` oracle answers
`(f(x_0), ∇ f(x_0)), ..., (f(x_{k-1}), ∇ f(x_{k-1}))`. Notice that only the gradient component
`(hist i).2` is ever used. -/
noncomputable def itemwfStateFromHistory (N : ℕ) (L q : ℝ) (w : WeightVector) (η : ℝ)
    {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) :
    (k : ℕ) → (Fin k → OracleAnswer d) → ItemwfState d
  | 0, _ => ⟨x₀, x₀⟩
  | k + 1, hist =>
    let s := itemwfStateFromHistory N L q w η x₀ k (Fin.init hist)
    itemwfStep N L q w η k s (hist (Fin.last k)).2

/-- ITEM-wf (Algorithm 1) as a deterministic `N`-query first-order method in `𝒜_{N,d}`. -/
noncomputable def itemwfMethod (N : ℕ) (L q : ℝ) (w : WeightVector) (η : ℝ) (d : ℕ) :
    FirstOrderMethod N d where
  nextQuery k _ _ x₀ hist :=
    itemwfQuery N q w η k (itemwfStateFromHistory N L q w η x₀ k hist)
  output x₀ hist :=
    (itemwfStateFromHistory N L q w η x₀ N hist).z

end WeightedOracleComplexity
