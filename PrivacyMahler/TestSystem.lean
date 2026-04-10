/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.Monotonicity
import PrivacyMahler.NaturalBoundary
import PrivacyMahler.JensenCriterion

/-!
# System Sigma: A Parametric Test System

Defines a concrete, realistic test system that anchors all subsequent analysis.
Generic multi-node cross-border settlement with dyadic coupling. Parameters
are realistic but not tied to any named system.

## Main Definitions

* `SystemSigma` — parametric family of multi-node settlement systems
* `SystemSigma.toMahlerParams` — convert to the core `MahlerParams` framework
* `referenceSystem` — 5-node reference configuration with typical parameters
* `SystemSigma.privacyHorizonRounds` — privacy horizon in protocol rounds
* `SystemSigma.privacyHorizonYears` — privacy horizon in calendar years

## Main Results

* `referenceSystem_secure` — reference system has Jensen-secure parameters
* `referenceSystem_coupled` — reference system has positive pairwise coupling
* `sigma_uncoupled_iff` — characterization of uncoupled systems
* `sigma_privacy_decreases_with_coupling` — larger beta → smaller R_eff
-/

namespace PrivacyMahler

/-! ### System Sigma Definition -/

/-- System Sigma: a parametric family of multi-node settlement systems.

Encodes the key parameters of a cross-border settlement protocol:
- N nodes participate in the network
- ε_base is the per-transaction leakage
- α_seq is the sequential correlation within a single node
- β_pair is the pairwise cross-node correlation
- γ_higher captures higher-order coupling effects -/
structure SystemSigma where
  /-- Number of participating nodes -/
  N : ℕ
  /-- Per-transaction leakage (baseline advantage) -/
  ε_base : ℝ
  /-- Sequential correlation coefficient -/
  α_seq : ℝ
  /-- Pairwise cross-node correlation -/
  β_pair : ℝ
  /-- Higher-order coupling -/
  γ_higher : ℝ
  /-- At least 2 nodes -/
  hN : 2 ≤ N
  /-- Positive leakage -/
  hε : 0 < ε_base
  /-- Positive sequential correlation -/
  hα : 0 < α_seq
  /-- Nonneg pairwise correlation -/
  hβ : 0 ≤ β_pair
  /-- Nonneg higher-order coupling -/
  hγ : 0 ≤ γ_higher

/-! ### Conversion to MahlerParams -/

/-- Convert System Sigma to MahlerParams.

The effective coupling scales with the number of pairwise interactions
N(N-1)/2, capturing the quadratic growth that makes large networks
vulnerable. The effective β in the Mahler framework is:
  β_eff = β_pair · N · (N - 1) / 2 -/
noncomputable def SystemSigma.toMahlerParams (sys : SystemSigma) : MahlerParams ℝ where
  ε := sys.ε_base
  α := sys.α_seq
  β := sys.β_pair * (sys.N * (sys.N - 1) / 2 : ℝ)
  γ := sys.γ_higher
  d := 2
  hd := le_refl 2

/-! ### Reference Configuration -/

/-- Reference configuration: 5-node system with typical parameters.

This is a realistic but generic parameterization:
- 5 participating nodes
- Per-transaction leakage ε = 0.01 (1%)
- Sequential correlation α = 0.3
- Pairwise coupling β = 0.05
- No higher-order coupling γ = 0 -/
def referenceSystem : SystemSigma where
  N := 5
  ε_base := 0.01
  α_seq := 0.3
  β_pair := 0.05
  γ_higher := 0
  hN := by norm_num
  hε := by norm_num
  hα := by norm_num
  hβ := by norm_num
  hγ := le_refl 0

/-! ### Privacy Horizon -/

/-- Privacy horizon in protocol rounds: the effective convergence radius. -/
noncomputable def SystemSigma.privacyHorizonRounds (sys : SystemSigma)
    (R : EffectiveRadius sys.toMahlerParams) : ℝ := R.val

/-- Privacy horizon in calendar years, given a rounds-per-year rate. -/
noncomputable def SystemSigma.privacyHorizonYears (sys : SystemSigma)
    (R : EffectiveRadius sys.toMahlerParams) (roundsPerYear : ℝ) : ℝ :=
  R.val / roundsPerYear

/-! ### Theorems -/

/-- The reference system has Jensen-secure parameters: ε < 1.

Since ε_base = 0.01 < 1, the Jensen value log|ε| < 0. -/
theorem referenceSystem_secure :
    jensenValue referenceSystem.ε_base < 0 := by
  apply jensen_secure
  · show (0 : ℝ) < 0.01; norm_num
  · show (0.01 : ℝ) < 1; norm_num

/-- The reference system is coupled: β_pair > 0. -/
theorem referenceSystem_coupled :
    0 < referenceSystem.β_pair := by
  show (0 : ℝ) < 0.05; norm_num

/-- A system is uncoupled in the Mahler sense iff both β_pair and γ_higher
    are zero (since N ≥ 2, the N(N-1)/2 factor is nonzero). -/
theorem sigma_uncoupled_iff (sys : SystemSigma) :
    sys.toMahlerParams.isUncoupled ↔ sys.β_pair = 0 ∧ sys.γ_higher = 0 := by
  unfold MahlerParams.isUncoupled SystemSigma.toMahlerParams
  simp only
  constructor
  · intro ⟨hβ_eff, hγ⟩
    constructor
    · by_contra h
      push_neg at h
      have hβ_pos : 0 < sys.β_pair := lt_of_le_of_ne sys.hβ (Ne.symm h)
      have hpairs_pos : (0 : ℝ) < sys.N * (sys.N - 1) / 2 := by
        have hN_cast : (2 : ℝ) ≤ (sys.N : ℝ) := by exact_mod_cast sys.hN
        have hN_sub : (0 : ℝ) < (sys.N : ℝ) - 1 := by linarith
        have hN_pos : (0 : ℝ) < (sys.N : ℝ) := by linarith
        exact div_pos (mul_pos hN_pos hN_sub) (by norm_num : (0:ℝ) < 2)
      linarith [mul_pos hβ_pos hpairs_pos]
    · exact hγ
  · intro ⟨hβ, hγ⟩
    exact ⟨by simp [hβ], hγ⟩

/-- Larger pairwise coupling β leads to smaller effective radius.

This follows from `effectiveRadius_anti_beta` applied to the System Sigma
conversion, where the effective β in MahlerParams scales with β_pair. -/
theorem sigma_privacy_decreases_with_coupling
    (s₁ s₂ : SystemSigma)
    (R₁ : EffectiveRadius s₁.toMahlerParams) (R₂ : EffectiveRadius s₂.toMahlerParams)
    (hN : s₁.N = s₂.N)
    (hα : s₁.α_seq = s₂.α_seq)
    (_hγ : s₁.γ_higher = s₂.γ_higher)
    (hS : R₁.couplingTerm = R₂.couplingTerm)
    (hβ₁ : 0 ≤ s₁.β_pair) (_hβ₂ : 0 ≤ s₂.β_pair)
    (hβ_lt : s₁.β_pair < s₂.β_pair) :
    R₂.val < R₁.val := by
  apply effectiveRadius_anti_beta s₁.toMahlerParams s₂.toMahlerParams R₁ R₂
  · -- α₁ = α₂
    simp [SystemSigma.toMahlerParams, hα]
  · exact hS
  · -- 0 ≤ β₁_eff
    simp only [SystemSigma.toMahlerParams]
    apply mul_nonneg hβ₁
    apply div_nonneg
    · apply mul_nonneg
      · exact_mod_cast Nat.zero_le s₁.N
      · have : (2 : ℝ) ≤ (s₁.N : ℝ) := by exact_mod_cast s₁.hN
        linarith
    · norm_num
  · -- 0 ≤ β₂_eff
    simp only [SystemSigma.toMahlerParams]
    apply mul_nonneg _hβ₂
    apply div_nonneg
    · apply mul_nonneg
      · exact_mod_cast Nat.zero_le s₂.N
      · have : (2 : ℝ) ≤ (s₂.N : ℝ) := by exact_mod_cast s₂.hN
        linarith
    · norm_num
  · -- β₁_eff < β₂_eff
    simp only [SystemSigma.toMahlerParams]
    rw [hN]
    have hN₂ := s₂.hN
    have hN_cast : (2 : ℝ) ≤ (s₂.N : ℝ) := by exact_mod_cast hN₂
    have hN_sub : (0 : ℝ) < (s₂.N : ℝ) - 1 := by linarith
    have hN_pos : (0 : ℝ) < (s₂.N : ℝ) := by linarith
    have hpairs_pos : (0 : ℝ) < (s₂.N : ℝ) * ((s₂.N : ℝ) - 1) / 2 :=
      div_pos (mul_pos hN_pos hN_sub) (by norm_num : (0:ℝ) < 2)
    nlinarith [mul_pos (sub_pos.mpr hβ_lt) hpairs_pos]

end PrivacyMahler
