/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.AnalyticBridge
import PrivacyMahler.JensenCriterion
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Jensen's Formula for the Privacy Generating Function

**The publishable highlight of Tier 3.** Applies Mathlib's formally-verified
Jensen formula to the uncoupled PGF, obtaining an exact evaluation of the
circle average of log|F|.

## Mathematical Context

Jensen's formula for a zero-free analytic function g on closedBall(c, R) states:
  (1/2π) ∫₀²π log‖g(c + Re^{iθ})‖ dθ = log‖g(c)‖

For the uncoupled PGF F(z) = ε·(1-αz)⁻¹ on closedBall(0, R) with R < 1/‖α‖:
- F is analytic (from `analyticOnNhd_uncoupledPGFeval`)
- F is zero-free (from `uncoupledPGFeval_ne_zero`)
- F(0) = ε (from `uncoupledPGFeval_zero`)

Therefore: circleAverage(log‖F‖, 0, R) = log‖ε‖

This connects the complex-analytic Jensen formula to the algebraic Jensen
value from Tier 2, bridging the formal power series and analytic function worlds.

## Main Results

* `jensen_formula_PGF` — circleAverage(log‖F‖, 0, R) = log‖ε‖ for R < 1/‖α‖
* `jensen_integral_eq_jensenValue` — connects to `jensenValue` from Tier 2
* `jensen_secure_complex` — ‖ε‖ < 1 implies negative circle average

## Key Mathlib Theorem

`AnalyticOnNhd.circleAverage_log_norm_of_ne_zero`:
  AnalyticOnNhd ℂ g (closedBall c |R|) →
  (∀ u ∈ closedBall c |R|, g u ≠ 0) →
  circleAverage (Real.log ‖g ·‖) c R = Real.log ‖g c‖
-/

namespace PrivacyMahler

open Metric Real

/-! ### Jensen's Formula Applied to the PGF -/

/-- Helper: analyticity on closed sub-balls of the convergence disk.

For R ≤ R' < ‖α‖⁻¹, the closed ball of radius R is contained in the
open ball of radius ‖α‖⁻¹, so the PGF is analytic on the closed ball. -/
theorem analyticOnNhd_uncoupledPGFeval_closedBall (ε α : ℂ) (R : ℝ)
    (hα : α ≠ 0) (hR : |R| < ‖α‖⁻¹) :
    AnalyticOnNhd ℂ (uncoupledPGFeval ε α) (closedBall 0 |R|) := by
  apply (analyticOnNhd_uncoupledPGFeval ε α hα).mono
  exact closedBall_subset_ball hR

/-- Helper: nonvanishing on closed sub-balls of the convergence disk.

For any z with ‖z‖ ≤ R < ‖α‖⁻¹ and ε ≠ 0, F(z) ≠ 0. -/
theorem uncoupledPGFeval_ne_zero_closedBall (ε α : ℂ) (R : ℝ)
    (hε : ε ≠ 0) (hα : α ≠ 0) (hR_nonneg : 0 ≤ |R|) (hR : |R| < ‖α‖⁻¹) :
    ∀ u ∈ closedBall (0 : ℂ) |R|, uncoupledPGFeval ε α u ≠ 0 := by
  intro u hu
  have hu' : ‖u‖ ≤ |R| := by
    have h := mem_closedBall_iff_norm.mp hu
    rwa [sub_zero] at h
  apply uncoupledPGFeval_ne_zero _ _ _ hε
  intro heq
  have haz : α * u = 1 := (sub_eq_zero.mp heq).symm
  have h1 : ‖α * u‖ = 1 := by rw [haz, norm_one]
  have h2 : ‖α * u‖ < 1 := by
    rw [norm_mul]
    have hα_inv : ‖α‖ * ‖α‖⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hα)
    have hα_pos : (0 : ℝ) < ‖α‖ := norm_pos_iff.mpr hα
    nlinarith
  linarith

/-- **Jensen's formula for the uncoupled PGF.**

For the zero-free analytic function F(z) = ε·(1-αz)⁻¹ on closedBall(0, R)
with R < 1/‖α‖, the circle average of log‖F‖ equals log‖F(0)‖ = log‖ε‖.

This is the application of Mathlib's `AnalyticOnNhd.circleAverage_log_norm_of_ne_zero`
to our specific PGF, using:
1. Analyticity from `analyticOnNhd_uncoupledPGFeval`
2. Nonvanishing from `uncoupledPGFeval_ne_zero`
3. F(0) = ε from `uncoupledPGFeval_zero` -/
theorem jensen_formula_PGF (ε α : ℂ) (R : ℝ)
    (hε : ε ≠ 0) (hα : α ≠ 0) (hR : |R| < ‖α‖⁻¹) :
    circleAverage (fun z => Real.log ‖uncoupledPGFeval ε α z‖) 0 R =
    Real.log ‖ε‖ := by
  have hR_nonneg : 0 ≤ |R| := abs_nonneg R
  have h_analytic := analyticOnNhd_uncoupledPGFeval_closedBall ε α R hα hR
  have h_ne_zero := uncoupledPGFeval_ne_zero_closedBall ε α R hε hα hR_nonneg hR
  -- Apply Jensen's formula
  rw [AnalyticOnNhd.circleAverage_log_norm_of_ne_zero h_analytic h_ne_zero]
  -- Now the goal is: Real.log ‖uncoupledPGFeval ε α 0‖ = Real.log ‖ε‖
  rw [uncoupledPGFeval_zero]

/-! ### Connection to Tier 2 Jensen Value -/

/-- The circle average equals the Jensen value from Tier 2 when ε is real.

For real ε ≥ 0 (coerced to ℂ), ‖(ε : ℂ)‖ = |ε|, so
Real.log ‖(ε : ℂ)‖ = Real.log |ε| = jensenValue ε. -/
theorem jensen_integral_eq_jensenValue (ε : ℝ) (α : ℂ) (R : ℝ)
    (hε : (ε : ℂ) ≠ 0) (hα : α ≠ 0) (hR : |R| < ‖α‖⁻¹) :
    circleAverage (fun z => Real.log ‖uncoupledPGFeval (ε : ℂ) α z‖) 0 R =
    jensenValue ε := by
  rw [jensen_formula_PGF (ε : ℂ) α R hε hα hR]
  unfold jensenValue
  congr 1
  exact Complex.norm_real ε

/-! ### Security from Jensen's Formula -/

/-- When ‖ε‖ < 1, the circle average of log‖F‖ is negative.

This is the complex-analytic version of `jensen_secure` from Tier 2:
the Jensen integral being negative characterizes secure systems. -/
theorem jensen_secure_complex (ε α : ℂ) (R : ℝ)
    (hε : ε ≠ 0) (hα : α ≠ 0) (hR : |R| < ‖α‖⁻¹)
    (hε_small : ‖ε‖ < 1) :
    circleAverage (fun z => Real.log ‖uncoupledPGFeval ε α z‖) 0 R < 0 := by
  rw [jensen_formula_PGF ε α R hε hα hR]
  exact Real.log_neg (norm_pos_iff.mpr hε) hε_small

end PrivacyMahler
