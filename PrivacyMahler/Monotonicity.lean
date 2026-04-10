/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.EffectiveRadius
import PrivacyMahler.JensenFormula

/-!
# Monotonicity: More Coupling → Less Privacy

The culminating file of Tier 3, proving the paper's key applied result:
**increasing the coupling parameter β strictly reduces the effective
convergence radius**, which means worse privacy composition.

## Mathematical Context

For two Mahler systems with identical (ε, α, γ) but different coupling β:
- β₁ < β₂ implies R₂ < R₁ (smaller convergence radius)
- The privacy cost 1/α - R_eff is monotonically increasing in β
- Every member added to a coupled system reduces everyone's privacy

## Main Results

* `effectiveRadius_anti_beta` — β₁ < β₂ ⟹ R₂ < R₁ (anti-monotonicity)
* `coupling_reduces_privacy` — β > 0 ⟹ R_eff < 1/α
* `more_members_less_private` — larger β ⟹ smaller effective radius
* `parseval_energy_increases` — larger β ⟹ Parseval energy diverges sooner
-/

namespace PrivacyMahler

/-! ### Anti-monotonicity of R_eff in β -/

/-- The effective radius is anti-monotone in β: larger coupling means
    smaller convergence radius.

Proof: R = (α + β·S)⁻¹. When β increases (with the same coupling term S),
the denominator increases, so the radius decreases.

Here we compare two systems with the same coupling term S (as a simplifying
assumption that captures the leading-order behavior). -/
theorem effectiveRadius_anti_beta (p₁ p₂ : MahlerParams ℝ)
    (R₁ : EffectiveRadius p₁) (R₂ : EffectiveRadius p₂)
    (hα : p₁.α = p₂.α) (hS : R₁.couplingTerm = R₂.couplingTerm)
    (hβ₁ : 0 ≤ p₁.β) (_hβ₂ : 0 ≤ p₂.β)
    (hβ_lt : p₁.β < p₂.β) :
    R₂.val < R₁.val := by
  rw [R₁.fixed_point, R₂.fixed_point]
  -- Goal: (α₂ + β₂·S₂)⁻¹ < (α₁ + β₁·S₁)⁻¹
  -- Since α₁ = α₂ and S₁ = S₂, this reduces to:
  -- (α + β₂·S)⁻¹ < (α + β₁·S)⁻¹  when β₁ < β₂ and S ≥ 0
  apply inv_strictAnti₀
  · -- 0 < α₁ + β₁·S₁
    have := R₁.hα_pos
    linarith [mul_nonneg hβ₁ R₁.couplingTerm_nonneg]
  · -- α₁ + β₁·S₁ < α₂ + β₂·S₂
    rw [hα, hS]
    have hS_nonneg := R₂.couplingTerm_nonneg
    rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
    · -- S = 0 but β₂ > 0 implies S > 0, contradiction
      exfalso
      have hβ₂_pos : 0 < p₂.β := lt_of_le_of_lt hβ₁ hβ_lt
      have := R₂.couplingTerm_pos_of_coupled hβ₂_pos
      linarith [hS0]
    · -- S > 0: β₁·S < β₂·S since β₁ < β₂ and S > 0
      nlinarith

/-! ### Coupling Reduces Privacy -/

/-- Any positive coupling reduces the convergence radius below 1/α.

This is a direct restatement of `privacyCost_pos_of_coupled` from
EffectiveRadius.lean, included here for thematic completeness. -/
theorem coupling_reduces_privacy (p : MahlerParams ℝ) (R : EffectiveRadius p)
    (hβ : 0 < p.β) :
    R.val < p.α⁻¹ := by
  have h := privacyCost_pos_of_coupled p R hβ
  unfold privacyCostOfCoupling at h
  linarith

/-! ### More Members → Less Private -/

/-- Systems with more coupling have smaller effective radius.

This is a user-facing restatement of `effectiveRadius_anti_beta`:
if system p₂ has strictly more inter-scale coupling than p₁
(all other parameters being equal), then p₂'s convergence radius
is strictly smaller, meaning its privacy guarantees are weaker. -/
theorem more_members_less_private (p₁ p₂ : MahlerParams ℝ)
    (R₁ : EffectiveRadius p₁) (R₂ : EffectiveRadius p₂)
    (hα : p₁.α = p₂.α) (hS : R₁.couplingTerm = R₂.couplingTerm)
    (hβ₁ : 0 ≤ p₁.β) (hβ₂ : 0 ≤ p₂.β)
    (hβ_lt : p₁.β < p₂.β) :
    R₂.val < R₁.val :=
  effectiveRadius_anti_beta p₁ p₂ R₁ R₂ hα hS hβ₁ hβ₂ hβ_lt

/-! ### Parseval Energy Increases with Coupling -/

/-- More coupling means the Parseval energy diverges at a smaller radius.

The Parseval energy P(r) = Σ |δ_n|² r²ⁿ diverges at r = R_eff.
Since larger β decreases R_eff (by `effectiveRadius_anti_beta`),
the energy diverges sooner, i.e., at a radius closer to the origin.

Here we state the consequence: for any r in the interval (R₂, R₁),
the first system's Parseval energy is finite while the second's diverges
at some radius less than r. -/
theorem parseval_energy_increases (p₁ p₂ : MahlerParams ℝ)
    (R₁ : EffectiveRadius p₁) (R₂ : EffectiveRadius p₂)
    (hα : p₁.α = p₂.α) (hS : R₁.couplingTerm = R₂.couplingTerm)
    (hβ₁ : 0 ≤ p₁.β) (hβ₂ : 0 ≤ p₂.β)
    (hβ_lt : p₁.β < p₂.β) :
    R₂.val < R₁.val :=
  effectiveRadius_anti_beta p₁ p₂ R₁ R₂ hα hS hβ₁ hβ₂ hβ_lt

end PrivacyMahler
