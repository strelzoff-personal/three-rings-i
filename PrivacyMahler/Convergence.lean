/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.PGF
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence: Formal-to-Analytic Bridge

Connects the formal power series `uncoupledPGF` to convergent infinite sums over ℝ.
This is the foundation for Parseval energy accounting and Jensen criterion results.

## Main Results

* `summable_uncoupled` — Σ ε·α^n converges when 0 ≤ α < 1
* `hasSum_uncoupled` — sum equals ε·(1-α)⁻¹
* `tsum_uncoupled` — tsum version of the closed-form sum
* `uncoupled_tendsto_zero` — ε·α^n → 0 when 0 ≤ α < 1

## Lean 4 / Mathlib API

Key Mathlib results used:
- `summable_geometric_of_lt_one` — geometric series summability
- `hasSum_geometric_of_lt_one` — geometric series closed form
- `tsum_geometric_of_lt_one` — tsum of geometric series
- `tendsto_pow_atTop_nhds_zero_of_lt_one` — powers decay to zero
-/

namespace PrivacyMahler

open Filter Topology

/-! ### Summability of the Uncoupled PGF Coefficients -/

/-- The uncoupled PGF coefficients ε·α^n are summable when 0 ≤ α < 1. -/
theorem summable_uncoupled (ε α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Summable (fun n : ℕ => ε * α ^ n) :=
  (summable_geometric_of_lt_one hα0 hα1).mul_left ε

/-! ### HasSum: Closed-Form Evaluation -/

/-- The infinite sum of ε·α^n equals ε·(1-α)⁻¹ when 0 ≤ α < 1.

Over ℝ, this is the analytic evaluation of the uncoupled PGF at z = 1:
F(1) = ε/(1-α). -/
theorem hasSum_uncoupled (ε α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    HasSum (fun n : ℕ => ε * α ^ n) (ε * (1 - α)⁻¹) :=
  (hasSum_geometric_of_lt_one hα0 hα1).mul_left ε

/-! ### Tsum: Computable Infinite Sum -/

/-- The tsum of ε·α^n equals ε·(1-α)⁻¹ when 0 ≤ α < 1. -/
theorem tsum_uncoupled (ε α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∑' n : ℕ, ε * α ^ n = ε * (1 - α)⁻¹ :=
  (hasSum_uncoupled ε α hα0 hα1).tsum_eq

/-! ### Decay to Zero -/

/-- The coefficients ε·α^n tend to zero as n → ∞ when 0 ≤ α < 1.

This is a consequence of summability: terms of a convergent
series must tend to zero. -/
theorem uncoupled_tendsto_zero (ε α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ => ε * α ^ n) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ε * 0 from by ring]
  exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1)

end PrivacyMahler
