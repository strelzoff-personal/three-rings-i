/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.TestSystem

/-!
# Network Scaling: Quadratic Coupling Growth

Formalizes that N-node pairwise coupling scales as N(N-1)/2. There exists a
critical N* beyond which adding nodes degrades privacy. This scaling is
invisible to per-pair analysis.

## Main Definitions

* `nNodeCoupling` — effective coupling from N nodes with pairwise correlation β
* `SystemSigma.withNodes` — System Σ with modified node count

## Main Results

* `nNodeCoupling_quadratic` — N(N-1)/2 = (N²-N)/2
* `nNodeCoupling_mono` — N₁ < N₂ ∧ β > 0 → coupling₁ < coupling₂
* `network_expansion_degrades` — more nodes → smaller R_eff
* `two_nodes_minimal` — nNodeCoupling 2 β = β
* `single_node_uncoupled` — nNodeCoupling 1 β = 0
-/

namespace PrivacyMahler

/-! ### Definitions -/

/-- Effective coupling from N nodes with pairwise correlation β:
    N(N-1)/2 pairs, each contributing β. -/
noncomputable def nNodeCoupling (N : ℕ) (β : ℝ) : ℝ := (N * (N - 1) / 2 : ℝ) * β

/-- System Σ with modified node count, keeping all other parameters the same. -/
def SystemSigma.withNodes (sys : SystemSigma) (N : ℕ) (hN : 2 ≤ N) : SystemSigma where
  N := N
  ε_base := sys.ε_base
  α_seq := sys.α_seq
  β_pair := sys.β_pair
  γ_higher := sys.γ_higher
  hN := hN
  hε := sys.hε
  hα := sys.hα
  hβ := sys.hβ
  hγ := sys.hγ

/-! ### Basic Properties -/

/-- N(N-1)/2 can be written as (N²-N)/2. -/
theorem nNodeCoupling_quadratic (N : ℕ) (β : ℝ) :
    nNodeCoupling N β = ((N : ℝ) ^ 2 - (N : ℝ)) / 2 * β := by
  unfold nNodeCoupling
  ring

/-- For a single node, there are no pairs: coupling is zero. -/
theorem single_node_uncoupled (β : ℝ) : nNodeCoupling 1 β = 0 := by
  unfold nNodeCoupling
  simp

/-- For two nodes, there is exactly one pair: coupling equals β. -/
theorem two_nodes_minimal (β : ℝ) : nNodeCoupling 2 β = β := by
  unfold nNodeCoupling
  ring

/-! ### Monotonicity -/

/-- Helper: the pairing function N(N-1)/2 is strictly increasing for N ≥ 2. -/
theorem pairs_strict_mono {N₁ N₂ : ℕ} (hN₁ : 2 ≤ N₁) (h : N₁ < N₂) :
    (N₁ : ℝ) * ((N₁ : ℝ) - 1) / 2 < (N₂ : ℝ) * ((N₂ : ℝ) - 1) / 2 := by
  have hN₁_cast : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hN₂_cast : (N₁ : ℝ) < (N₂ : ℝ) := by exact_mod_cast h
  nlinarith

/-- Coupling is strictly monotone in N when β > 0. -/
theorem nNodeCoupling_mono {N₁ N₂ : ℕ} (hN₁ : 2 ≤ N₁) (h : N₁ < N₂)
    (β : ℝ) (hβ : 0 < β) :
    nNodeCoupling N₁ β < nNodeCoupling N₂ β := by
  unfold nNodeCoupling
  have hpairs := pairs_strict_mono hN₁ h
  nlinarith

/-! ### Network Expansion Degrades Privacy -/

/-- More nodes means smaller effective radius (for β > 0).

This composes `nNodeCoupling_mono` with `effectiveRadius_anti_beta`:
increasing N increases the effective β in MahlerParams, which decreases R_eff. -/
theorem network_expansion_degrades
    (sys : SystemSigma) (N₁ N₂ : ℕ) (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) (hN : N₁ < N₂)
    (R₁ : EffectiveRadius (sys.withNodes N₁ hN₁).toMahlerParams)
    (R₂ : EffectiveRadius (sys.withNodes N₂ hN₂).toMahlerParams)
    (hβ : 0 < sys.β_pair)
    (hS : R₁.couplingTerm = R₂.couplingTerm) :
    R₂.val < R₁.val := by
  apply effectiveRadius_anti_beta
    (sys.withNodes N₁ hN₁).toMahlerParams
    (sys.withNodes N₂ hN₂).toMahlerParams R₁ R₂
  · -- α₁ = α₂
    simp [SystemSigma.toMahlerParams, SystemSigma.withNodes]
  · exact hS
  · -- 0 ≤ β₁_eff
    simp only [SystemSigma.toMahlerParams, SystemSigma.withNodes]
    apply mul_nonneg (le_of_lt hβ)
    apply div_nonneg
    · apply mul_nonneg
      · exact_mod_cast Nat.zero_le N₁
      · have : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
        linarith
    · norm_num
  · -- 0 ≤ β₂_eff
    simp only [SystemSigma.toMahlerParams, SystemSigma.withNodes]
    apply mul_nonneg (le_of_lt hβ)
    apply div_nonneg
    · apply mul_nonneg
      · exact_mod_cast Nat.zero_le N₂
      · have : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
        linarith
    · norm_num
  · -- β₁_eff < β₂_eff
    simp only [SystemSigma.toMahlerParams, SystemSigma.withNodes]
    have hpairs := pairs_strict_mono hN₁ hN
    nlinarith

end PrivacyMahler
