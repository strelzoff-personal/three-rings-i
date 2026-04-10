/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.TestSystem
import PrivacyMahler.AnalyticBridge
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stitching Attack: Translation Attack on PGF

Formalizes the devastating stitching attack. External legs shift the adversary's
evaluation point by d, shrinking the effective convergence radius from R to R-d.
Multi-stitch cascades geometrically. This is THE central vulnerability.

## Main Definitions

* `stitchedPGF` — adversary evaluates PGF at z+d (translation)
* `residualRadius` — remaining convergence radius after stitching
* `displacementFraction` — d/R, fraction of horizon consumed per stitch
* `multiStitchRadius` — radius after k stitches with displacement fraction f
* `EnrichedStitch` — active attack increases displacement

## Main Results

* `residualRadius_lt` — stitching reduces radius
* `residualRadius_pos` — residual is positive when d < R
* `multiStitch_decreasing` — each stitch further reduces radius
* `multiStitch_tendsto_zero` — iterated stitching drives radius to 0
* `two_stitches_devastating` — f ≥ 0.65 → after 2 stitches ≤ 0.13·R
* `enrichment_increases_damage` — active enrichment worsens each stitch
* `stitched_analytic` — stitched PGF is analytic on smaller ball
-/

namespace PrivacyMahler

open Complex Metric

/-! ### Definitions -/

/-- Stitched PGF: adversary evaluates at z+d (translation). -/
noncomputable def stitchedPGF (F : ℂ → ℂ) (d : ℂ) : ℂ → ℂ := fun z => F (z + d)

/-- Residual radius after stitching: R - d. -/
def residualRadius (R d : ℝ) : ℝ := R - d

/-- Displacement fraction: d/R (fraction of horizon consumed per stitch). -/
noncomputable def displacementFraction (d R : ℝ) : ℝ := d / R

/-- Multi-stitch cascade: k stitches with same displacement fraction f.
    After each stitch, the radius is multiplied by (1-f). -/
def multiStitchRadius (R : ℝ) (k : ℕ) (f : ℝ) : ℝ := R * (1 - f) ^ k

/-- Enriched displacement: active attack increases displacement. -/
structure EnrichedStitch where
  /-- d/R from passive observation -/
  passive_fraction : ℝ
  /-- Multiplicative increase from active attack -/
  enrichment_factor : ℝ
  /-- Passive fraction is positive -/
  h_passive : 0 < passive_fraction
  /-- Passive fraction is less than 1 -/
  h_passive_lt : passive_fraction < 1
  /-- Enrichment factor is at least 1 -/
  h_enrich : 1 ≤ enrichment_factor

/-- Effective displacement fraction after enrichment. -/
def EnrichedStitch.effectiveFraction (e : EnrichedStitch) : ℝ :=
  e.passive_fraction * e.enrichment_factor

/-! ### Basic Properties -/

/-- Stitching reduces the radius. -/
theorem residualRadius_lt (R d : ℝ) (hd : 0 < d) :
    residualRadius R d < R := by
  unfold residualRadius
  linarith

/-- Residual radius is positive when d < R. -/
theorem residualRadius_pos (R d : ℝ) (h : d < R) :
    0 < residualRadius R d := by
  unfold residualRadius
  linarith

/-! ### Multi-Stitch Properties -/

/-- Each additional stitch further reduces the radius. -/
theorem multiStitch_decreasing (R : ℝ) (k : ℕ) (f : ℝ) (hR : 0 < R)
    (hf_pos : 0 < f) (hf_lt : f < 1) :
    multiStitchRadius R (k + 1) f < multiStitchRadius R k f := by
  unfold multiStitchRadius
  have h1mf_pos : 0 < 1 - f := by linarith
  have h1mf_lt : 1 - f < 1 := by linarith
  have hpow_pos : 0 < (1 - f) ^ k := pow_pos h1mf_pos k
  calc R * (1 - f) ^ (k + 1)
      = R * ((1 - f) ^ k * (1 - f)) := by rw [pow_succ]
    _ = (R * (1 - f) ^ k) * (1 - f) := by ring
    _ < R * (1 - f) ^ k := mul_lt_of_lt_one_right (mul_pos hR hpow_pos) h1mf_lt

/-- Multi-stitch radius is always positive when f < 1 and R > 0. -/
theorem multiStitch_pos (R : ℝ) (k : ℕ) (f : ℝ) (hR : 0 < R)
    (hf_lt : f < 1) :
    0 < multiStitchRadius R k f := by
  unfold multiStitchRadius
  apply mul_pos hR
  exact pow_pos (by linarith : 0 < 1 - f) k

/-- Iterated stitching drives the radius toward zero.

The radius after k stitches is R·(1-f)^k → 0 as k → ∞. -/
theorem multiStitch_tendsto_zero (R : ℝ) (f : ℝ) (_hR : 0 < R)
    (hf_pos : 0 < f) (hf_lt : f < 1) :
    Filter.Tendsto (fun k => multiStitchRadius R k f) Filter.atTop (nhds 0) := by
  have h1mf_nn : 0 ≤ 1 - f := by linarith
  have h1mf_lt : 1 - f < 1 := by linarith
  have htends := tendsto_pow_atTop_nhds_zero_of_lt_one h1mf_nn h1mf_lt
  have key : (fun k => multiStitchRadius R k f) = (fun k => (1 - f) ^ k * R) := by
    ext k; unfold multiStitchRadius; ring
  rw [key, show (0 : ℝ) = 0 * R from (zero_mul R).symm]
  exact htends.mul tendsto_const_nhds

/-- Two stitches with f ≥ 0.65 leave at most 12.25% of original radius.

(1-0.65)² = 0.35² = 0.1225 < 0.13 -/
theorem two_stitches_devastating (R : ℝ) (f : ℝ) (hR : 0 < R)
    (hf : 0.65 ≤ f) (hf_lt : f < 1) :
    multiStitchRadius R 2 f ≤ 0.13 * R := by
  unfold multiStitchRadius
  have h1mf : 1 - f ≤ 0.35 := by linarith
  have h1mf_nn : 0 ≤ 1 - f := by linarith
  have : (1 - f) ^ 2 ≤ 0.35 ^ 2 := by
    apply sq_le_sq'
    · linarith
    · exact h1mf
  have : (0.35 : ℝ) ^ 2 = 0.1225 := by norm_num
  nlinarith

/-! ### Enrichment -/

/-- Active enrichment increases the effective displacement fraction. -/
theorem enrichment_increases_damage (e : EnrichedStitch) :
    e.passive_fraction ≤ e.effectiveFraction := by
  unfold EnrichedStitch.effectiveFraction
  have : e.passive_fraction * 1 ≤ e.passive_fraction * e.enrichment_factor :=
    mul_le_mul_of_nonneg_left e.h_enrich (le_of_lt e.h_passive)
  linarith [mul_one e.passive_fraction]

/-! ### Analyticity of Stitched PGF -/

/-- The stitched PGF is analytic on a smaller ball.

If F is analytic at z+d, then stitchedPGF F d is analytic at z. -/
theorem stitched_analytic (F : ℂ → ℂ) (d : ℂ) (z : ℂ)
    (hF : AnalyticAt ℂ F (z + d)) :
    AnalyticAt ℂ (stitchedPGF F d) z := by
  show AnalyticAt ℂ (fun z => F (z + d)) z
  have h_trans : AnalyticAt ℂ (fun w => w + d) z :=
    analyticAt_id.add analyticAt_const
  exact AnalyticAt.comp (f := fun w => w + d) hF h_trans

end PrivacyMahler
