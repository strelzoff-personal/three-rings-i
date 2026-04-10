/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.Defs
import PrivacyMahler.GeometricDecay

/-!
# Privacy Generating Function: Power Series Representation

This file connects the advantage sequence {δ_n} to its formal power series
F(z) = Σ δ_n z^n. For the uncoupled case (β = γ = 0):

1. The PGF has coefficients ε·α^n
2. Consecutive coefficients have ratio α (convergence radius 1/|α|)
3. The PGF is determined by the Mahler recurrence

## Power Series in Lean 4 / Mathlib

`PowerSeries R` (notation `R⟦X⟧`) is the type of formal power series.
Key operations:
- `mk (f : ℕ → R)` — construct from coefficient function
- `coeff n` — extract n-th coefficient (with R inferred from context)
- `C R r` — constant series
- `X` — the indeterminate
-/

namespace PrivacyMahler

open PowerSeries

/-! ### The Uncoupled PGF -/

/-- The privacy generating function for the uncoupled case:
    F(z) = Σ_{n≥0} ε·α^n·z^n -/
noncomputable def uncoupledPGF {R : Type*} [Semiring R] (ε α : R) : R⟦X⟧ :=
  mk fun n => ε * α ^ n

/-! ### Coefficient Extraction -/

/-- The n-th coefficient of the uncoupled PGF is ε·α^n. -/
@[simp]
theorem coeff_uncoupledPGF {R : Type*} [Semiring R] (ε α : R) (n : ℕ) :
    coeff n (uncoupledPGF ε α : R⟦X⟧) = ε * α ^ n := by
  simp [uncoupledPGF, coeff_mk]

/-! ### Coefficient Ratio — The Convergence Radius -/

/-- Consecutive coefficients have ratio α: coeff_{n+1} = α · coeff_n.

Over ℝ or ℂ, this implies convergence radius R = 1/|α| by the ratio test.
In the coupled case, R reduces to R_eff < 1/|α|. -/
theorem uncoupled_coeff_ratio {R : Type*} [CommRing R] (ε α : R) (n : ℕ) :
    coeff (n + 1) (uncoupledPGF ε α : R⟦X⟧) =
    α * coeff n (uncoupledPGF ε α : R⟦X⟧) := by
  simp only [coeff_uncoupledPGF]
  ring

/-! ### Connecting Sequences to Power Series -/

/-- If a sequence satisfies the uncoupled Mahler recurrence,
then its values match the coefficients of the uncoupled PGF. -/
theorem uncoupled_mahler_pgf {R : Type*} [CommRing R]
    (p : MahlerParams R) (δ : ℕ → R)
    (hunc : p.isUncoupled) (hrec : satisfiesMahlerRecurrence p δ) :
    ∀ n : ℕ, coeff n (uncoupledPGF p.ε p.α : R⟦X⟧) = δ n := by
  intro n
  rw [coeff_uncoupledPGF, uncoupled_solution p δ hunc hrec n]

/-! ### Partial Sum Identity -/

/-- The geometric partial sum in multiplication-cleared form:
    (1 - α) · Σ_{n=0}^{N} ε·α^n = ε · (1 - α^{N+1})

Stated without division to work over arbitrary commutative rings. -/
theorem partial_sum_geometric {R : Type*} [CommRing R] (ε α : R) :
    ∀ (N : ℕ), (1 - α) * (Finset.range (N + 1)).sum (fun n => ε * α ^ n) =
    ε * (1 - α ^ (N + 1)) := by
  intro N
  induction N with
  | zero =>
    simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

end PrivacyMahler
