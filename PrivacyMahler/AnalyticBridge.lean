/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.Convergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Basic

/-!
# Analytic Bridge: Formal Power Series to Complex Analytic Functions

Bridges the formal power series `uncoupledPGF` (in `R⟦X⟧`) to an actual
analytic function on `ℂ`: F(z) = ε·(1-αz)⁻¹.

## Main Definitions

* `uncoupledPGFeval` — the uncoupled PGF as a function ℂ → ℂ

## Main Results

* `uncoupledPGFeval_zero` — F(0) = ε
* `hasSum_uncoupled_complex` — Σ ε·(αz)ⁿ = ε·(1-αz)⁻¹ when ‖αz‖ < 1
* `summable_uncoupled_complex` — summability of the complex geometric series
* `analyticAt_uncoupledPGFeval` — F is analytic at any z where 1-αz ≠ 0
* `analyticOnNhd_uncoupledPGFeval` — F is AnalyticOnNhd on ball(0, ‖α‖⁻¹)
* `uncoupledPGFeval_ne_zero` — F(z) ≠ 0 for ε ≠ 0

## Mathematical Context

For the uncoupled case (β = γ = 0), the formal PGF F(z) = Σ ε·αⁿzⁿ
converges on {z : ‖αz‖ < 1} = ball(0, 1/‖α‖) to ε/(1-αz).
This file proves this convergence and the analyticity of the resulting function.

## Key Mathlib Results Used

* `hasSum_geometric_of_norm_lt_one` — geometric series for NormedDivisionRing
* `AnalyticAt.inv`, `AnalyticAt.mul` — composition of analytic functions
* `analyticAt_const`, `analyticAt_id` — basic analytic functions
-/

namespace PrivacyMahler

open Metric

/-! ### The Uncoupled PGF as a Complex Function -/

/-- The uncoupled PGF evaluated as a function ℂ → ℂ:
    F(z) = ε·(1-αz)⁻¹

This is the closed-form evaluation of Σ ε·αⁿ·zⁿ on the convergence disk. -/
noncomputable def uncoupledPGFeval (ε α : ℂ) : ℂ → ℂ :=
  fun z => ε * (1 - α * z)⁻¹

/-! ### Evaluation at Zero -/

/-- F(0) = ε: the PGF at the origin recovers the baseline advantage. -/
theorem uncoupledPGFeval_zero (ε α : ℂ) : uncoupledPGFeval ε α 0 = ε := by
  unfold uncoupledPGFeval
  simp [mul_zero, sub_zero]

/-! ### Complex Geometric Series -/

/-- The geometric series Σ ε·(αz)ⁿ converges to ε·(1-αz)⁻¹ when ‖αz‖ < 1.

This extends the real-variable `hasSum_uncoupled` to ℂ using `hasSum_geometric_of_norm_lt_one`. -/
theorem hasSum_uncoupled_complex (ε α z : ℂ) (h : ‖α * z‖ < 1) :
    HasSum (fun n : ℕ => ε * (α * z) ^ n) (ε * (1 - α * z)⁻¹) :=
  (hasSum_geometric_of_norm_lt_one h).mul_left ε

/-- Summability of ε·(αz)ⁿ when ‖αz‖ < 1. -/
theorem summable_uncoupled_complex (ε α z : ℂ) (h : ‖α * z‖ < 1) :
    Summable (fun n : ℕ => ε * (α * z) ^ n) :=
  (hasSum_uncoupled_complex ε α z h).summable

/-! ### Analyticity -/

/-- The uncoupled PGF is analytic at any z where 1-αz ≠ 0.

Decomposition: F = (const ε) · (const 1 - const α · id)⁻¹.
Each component is analytic, and the inverse is analytic at nonzero points. -/
theorem analyticAt_uncoupledPGFeval (ε α z : ℂ) (h : 1 - α * z ≠ 0) :
    AnalyticAt ℂ (uncoupledPGFeval ε α) z := by
  unfold uncoupledPGFeval
  have h_sub : AnalyticAt ℂ (fun w => 1 - α * w) z :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  exact analyticAt_const.mul (h_sub.inv h)

/-- The uncoupled PGF is analytic on ball(0, ‖α‖⁻¹) when α ≠ 0.

For any z in this ball, ‖αz‖ = ‖α‖·‖z‖ < ‖α‖·‖α‖⁻¹ = 1,
so 1-αz ≠ 0 and the function is analytic. -/
theorem analyticOnNhd_uncoupledPGFeval (ε α : ℂ) (hα : α ≠ 0) :
    AnalyticOnNhd ℂ (uncoupledPGFeval ε α) (ball 0 ‖α‖⁻¹) := by
  intro z hz
  apply analyticAt_uncoupledPGFeval
  have hz' : ‖z‖ < ‖α‖⁻¹ := by
    have h := mem_ball_iff_norm.mp hz
    rwa [sub_zero] at h
  intro heq
  -- heq : 1 - α * z = 0
  have haz : α * z = 1 := (sub_eq_zero.mp heq).symm
  have h1 : ‖α * z‖ = 1 := by rw [haz, norm_one]
  have hα_pos : (0 : ℝ) < ‖α‖ := norm_pos_iff.mpr hα
  have h2 : ‖α * z‖ < 1 := by
    rw [norm_mul]
    have hα_inv : ‖α‖ * ‖α‖⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hα)
    nlinarith
  linarith

/-! ### Nonvanishing -/

/-- The uncoupled PGF is nonzero wherever it is defined (ε ≠ 0, 1-αz ≠ 0).

Since F(z) = ε·(1-αz)⁻¹ is a product of two nonzero factors. -/
theorem uncoupledPGFeval_ne_zero (ε α z : ℂ) (hε : ε ≠ 0) (h : 1 - α * z ≠ 0) :
    uncoupledPGFeval ε α z ≠ 0 := by
  unfold uncoupledPGFeval
  exact mul_ne_zero hε (inv_ne_zero h)

end PrivacyMahler
