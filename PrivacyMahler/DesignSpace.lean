/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.TestSystem
import PrivacyMahler.StitchingAttack

/-!
# Design Space: From Analysis to Design

THE PIVOT. Instead of analyzing an existing system, compute what parameters a
new system needs to achieve target privacy. Given desired R_target, what
constraints on ε, α, β, N? This is where the framework becomes a design tool.

## Main Definitions

* `PrivacyTarget` — design constraint specifying minimum privacy
* `designFeasible` — can a system meet the target?

## Main Results

* `uncoupled_always_feasible` — β = 0 system meets any target if α small enough
* `design_tradeoff` — increasing N requires decreasing β
* `maxNetworkSize_finite` — for β > 0, max N is finite
* `stitch_resistance_constrains_design` — stitch resistance constrains parameters
-/

namespace PrivacyMahler

/-! ### Definitions -/

/-- Design constraint: target privacy horizon and stitch resistance. -/
structure PrivacyTarget where
  /-- Minimum convergence radius -/
  min_radius : ℝ
  /-- Minimum is positive -/
  min_radius_pos : 0 < min_radius
  /-- Maximum tolerable displacement fraction per stitch -/
  max_displacement : ℝ
  /-- Displacement bound is positive -/
  max_disp_pos : 0 < max_displacement
  /-- Displacement bound is less than 1 -/
  max_disp_lt : max_displacement < 1

/-- Design feasibility: a system meets the target if its effective radius
    exceeds the minimum. -/
def designFeasible (target : PrivacyTarget) (sys : SystemSigma)
    (R : EffectiveRadius sys.toMahlerParams) : Prop :=
  target.min_radius ≤ R.val

/-- Stitch resistance: the system can withstand k stitches while
    maintaining at least the target radius. -/
def stitchResistant (target : PrivacyTarget) (R : ℝ) (f : ℝ) (k : ℕ) : Prop :=
  target.min_radius ≤ multiStitchRadius R k f

/-! ### Uncoupled Systems Are Always Feasible -/

/-- An uncoupled system (β = 0) is feasible whenever α⁻¹ ≥ target.

For any privacy target, choosing α small enough makes the uncoupled system
meet it. The key insight: with β = 0, R_eff = 1/α can be made arbitrarily large. -/
theorem uncoupled_always_feasible (target : PrivacyTarget)
    (α : ℝ) (hα : 0 < α) (hα_sufficient : target.min_radius ≤ α⁻¹) :
    ∃ (sys : SystemSigma), sys.β_pair = 0 ∧
    ∀ (R : EffectiveRadius sys.toMahlerParams),
      R.val = sys.α_seq⁻¹ → designFeasible target sys R := by
  use { N := 2, ε_base := 0.01, α_seq := α, β_pair := 0, γ_higher := 0,
        hN := by norm_num, hε := by norm_num, hα := hα,
        hβ := le_refl 0, hγ := le_refl 0 }
  constructor
  · rfl
  · intro R hR
    unfold designFeasible
    simp only at hR
    linarith

/-! ### Design Tradeoffs -/

/-- Design tradeoff: for two systems with identical parameters except β,
    the one with smaller β has larger effective radius.

This is the design implication of `effectiveRadius_anti_beta`:
to maintain privacy while increasing network size (which increases
effective β), one must reduce per-pair coupling. -/
theorem design_tradeoff (p₁ p₂ : MahlerParams ℝ)
    (R₁ : EffectiveRadius p₁) (R₂ : EffectiveRadius p₂)
    (hα : p₁.α = p₂.α) (hS : R₁.couplingTerm = R₂.couplingTerm)
    (hβ₁ : 0 ≤ p₁.β) (hβ₂ : 0 ≤ p₂.β)
    (hβ : p₁.β < p₂.β) :
    R₂.val < R₁.val :=
  effectiveRadius_anti_beta p₁ p₂ R₁ R₂ hα hS hβ₁ hβ₂ hβ

/-- Maximum network size is finite for β > 0: there exists a critical N*
    beyond which the coupling term β · N(N-1)/2 exceeds 1/α.

This follows from the quadratic growth of coupling: β_eff = β · N(N-1)/2
grows without bound, eventually driving R_eff → 0. -/
theorem maxNetworkSize_finite (_target : PrivacyTarget) (β : ℝ) (hβ : 0 < β)
    (α : ℝ) (hα : 0 < α) :
    ∃ (N_star : ℕ), β * ((N_star : ℝ) * ((N_star : ℝ) - 1) / 2) > α⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (α⁻¹ / β + 1)
  use N + 1
  have hαβ_pos : 0 < α⁻¹ / β := div_pos (inv_pos.mpr hα) hβ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_gt_bound : (N : ℝ) > α⁻¹ / β := by linarith
  -- (N+1)*N/2 ≥ N since (N+1)/2 ≥ 1 (from N ≥ 1)
  have h_pairs_ge : ((N : ℝ) + 1) * (N : ℝ) / 2 ≥ (N : ℝ) := by nlinarith
  -- α⁻¹/β < N ≤ (N+1)*N/2, so α⁻¹ < β * (N+1)*N/2
  have h_bound : α⁻¹ / β < ((N : ℝ) + 1) * (N : ℝ) / 2 := by linarith
  -- Simplify the cast expression
  have h_cast : ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) / 2 =
      ((N : ℝ) + 1) * (N : ℝ) / 2 := by push_cast; ring
  rw [h_cast]
  rw [div_lt_iff₀ hβ] at h_bound
  -- h_bound: α⁻¹ < ((↑N + 1) * ↑N / 2) * β
  -- Goal: β * ((↑N + 1) * ↑N / 2) > α⁻¹
  nlinarith

/-! ### Stitch Resistance -/

/-- Stitch resistance constrains design: to resist k stitches with
    displacement fraction f, the original radius must satisfy
    R ≥ target.min_radius.

This provides a lower bound on the required convergence radius. -/
theorem stitch_resistance_constrains_design (target : PrivacyTarget)
    (R : ℝ) (f : ℝ) (k : ℕ) (_hR : 0 < R) (_hf : 0 < f) (hf_lt : f < 1)
    (h_resist : stitchResistant target R f k) :
    target.min_radius ≤ R := by
  unfold stitchResistant at h_resist
  have h_multi_le : multiStitchRadius R k f ≤ R := by
    unfold multiStitchRadius
    have h1mf_le : 1 - f ≤ 1 := by linarith
    have h1mf_nn : 0 ≤ 1 - f := by linarith
    have hpow : (1 - f) ^ k ≤ 1 := pow_le_one₀ h1mf_nn h1mf_le
    nlinarith
  linarith

end PrivacyMahler
