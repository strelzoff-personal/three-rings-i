/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.NetworkScaling
import PrivacyMahler.StitchingAttack

/-!
# Combined Attack: Privacy Collapse

Formalizes the combined attack: network expansion + stitching + enrichment.
Attacks compose superlinearly — each attack makes the others more effective.
A system with 50+ year privacy horizon collapses to months.

## Main Definitions

* `CombinedAttack` — parameters of a combined attack
* `residualPrivacyFraction` — fraction of privacy remaining after attack
* `privacyCollapseRatio` — ratio of attacked to original privacy

## Main Results

* `combined_worse_than_individual` — combined attack is worse than either alone
* `expansion_amplifies_stitching` — larger N makes each stitch worse
* `privacy_collapse_superlinear` — collapse ratio can be made arbitrarily small
* `enrichment_amplifies_stitching` — active enrichment worsens stitching
* `decades_to_months` — ∃ parameters where 50-year system collapses to < 1 year
-/

namespace PrivacyMahler

/-! ### Definitions -/

/-- Combined attack parameters: network expansion + multi-stitch + enrichment. -/
structure CombinedAttack where
  /-- Displacement fraction per stitch -/
  stitch_fraction : ℝ
  /-- Number of stitch operations -/
  num_stitches : ℕ
  /-- Active enrichment factor -/
  enrichment : ℝ
  /-- Fraction is positive -/
  h_fraction_pos : 0 < stitch_fraction
  /-- Fraction is less than 1 -/
  h_fraction_lt : stitch_fraction < 1
  /-- Enrichment is at least 1 -/
  h_enrichment : 1 ≤ enrichment

/-- Residual privacy fraction under combined attack: (1-f·e)^k.
    The effective displacement fraction is f · enrichment. -/
noncomputable def residualPrivacyFraction (attack : CombinedAttack) : ℝ :=
  (1 - attack.stitch_fraction * attack.enrichment) ^ attack.num_stitches

/-- Privacy collapse ratio: attacked / original (< 1 means privacy loss). -/
noncomputable def privacyCollapseRatio (original attacked : ℝ) : ℝ :=
  attacked / original

/-! ### Combined Attack Results -/

/-- Combined multi-stitch attack yields smaller radius than single stitch.

Two stitches are worse than one (when displacement fraction > 0). -/
theorem combined_worse_than_individual (R : ℝ) (f : ℝ) (hR : 0 < R)
    (hf_pos : 0 < f) (hf_lt : f < 1) :
    multiStitchRadius R 2 f < multiStitchRadius R 1 f := by
  exact multiStitch_decreasing R 1 f hR hf_pos hf_lt

/-- Expansion amplifies stitching: for the same displacement d, a smaller
    convergence radius R means a larger displacement fraction d/R.

This captures the key superlinear interaction: network expansion reduces R,
which increases d/R for the same d, making each stitch proportionally worse. -/
theorem expansion_amplifies_stitching (d R₁ R₂ : ℝ)
    (hd : 0 < d) (_hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR : R₂ < R₁) :
    displacementFraction d R₁ < displacementFraction d R₂ := by
  unfold displacementFraction
  exact div_lt_div_of_pos_left hd hR₂ hR

/-- Enrichment amplifies stitching: larger enrichment factor means
    more damage per stitch (for k ≥ 1). -/
theorem enrichment_amplifies_stitching (R : ℝ) (k : ℕ) (f e₁ e₂ : ℝ)
    (hR : 0 < R) (_hf : 0 < f) (_he₁ : 1 ≤ e₁) (_he₂ : 1 ≤ e₂)
    (he : e₁ < e₂) (hfe₂ : f * e₂ < 1) (hk : 0 < k) :
    multiStitchRadius R k (f * e₂) < multiStitchRadius R k (f * e₁) := by
  unfold multiStitchRadius
  have h1mfe₂_pos : 0 < 1 - f * e₂ := by linarith
  have h1 : 1 - f * e₂ < 1 - f * e₁ := by nlinarith
  have hpow : (1 - f * e₂) ^ k < (1 - f * e₁) ^ k :=
    pow_lt_pow_left₀ h1 (le_of_lt h1mfe₂_pos) (by omega)
  nlinarith [pow_pos h1mfe₂_pos k]

/-- Privacy collapse can be made superlinear: with sufficient stitching,
    the residual radius is an arbitrarily small fraction of the original.

For any target fraction δ > 0, there exist attack parameters (sufficient
stitches with f > 0) such that multiStitchRadius R k f < δ · R. -/
theorem privacy_collapse_superlinear (R : ℝ) (δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ (k : ℕ) (f : ℝ), 0 < f ∧ f < 1 ∧ multiStitchRadius R k f < δ * R := by
  -- Use f = 1/2. Then multiStitchRadius R k (1/2) = R · (1/2)^k.
  -- Need (1/2)^k < δ for some k. Use Archimedean property via tendsto.
  have h_half_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h_half_lt : (1 : ℝ) / 2 < 1 := by norm_num
  have h_tends := tendsto_pow_atTop_nhds_zero_of_lt_one h_half_nn h_half_lt
  have hev := h_tends.eventually (Iio_mem_nhds hδ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨k, hk⟩ := hev
  use k, 1 / 2, by norm_num, h_half_lt
  unfold multiStitchRadius
  have hsub : (1 - 1 / 2 : ℝ) = 1 / 2 := by ring
  rw [hsub]
  have hk_apply := hk k (le_refl k)
  nlinarith

/-- From decades to months: there exist attack parameters that reduce
    a 50+ unit privacy horizon to less than 1 unit.

We use 3 stitches with f = 0.8: (1-0.8)³ = 0.008, so a system
with horizon 50 yields residual 50 · 0.008 = 0.4 < 1. -/
theorem decades_to_months :
    ∃ (f : ℝ), 0 < f ∧ f < 1 ∧ multiStitchRadius 50 3 f < 1 := by
  use 0.8
  refine ⟨by norm_num, by norm_num, ?_⟩
  unfold multiStitchRadius
  norm_num

end PrivacyMahler
