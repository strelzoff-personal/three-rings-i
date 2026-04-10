/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Privacy Generating Functions: Core Definitions

## Main Definitions

* `MahlerParams` — parameters encoding a protocol's correlation structure
* `satisfiesMahlerRecurrence` — the recurrence for advantage sequences
* `dilate` — the dilation operator F(z) ↦ F(z^d) on formal power series

## Lean 4 Note: `autoImplicit = false`

This project has `autoImplicit = false`, so every type variable must be
explicitly introduced. We write `{R : Type*}` before each definition.
-/

namespace PrivacyMahler

open PowerSeries

/-! ### Parameter Structure -/

/-- Parameters of a Mahler-representable privacy system. -/
structure MahlerParams (R : Type*) where
  /-- Baseline single-round distinguishing advantage -/
  ε : R
  /-- Sequential correlation coefficient -/
  α : R
  /-- Cross-scale correlation coefficient -/
  β : R
  /-- Second-order cross-scale coupling -/
  γ : R
  /-- Dilation base (typically 2) -/
  d : ℕ
  /-- Proof that d ≥ 2 -/
  hd : 2 ≤ d

/-- A system is uncoupled when β = γ = 0 (pure sequential composition). -/
def MahlerParams.isUncoupled {R : Type*} [Zero R] (p : MahlerParams R) : Prop :=
  p.β = 0 ∧ p.γ = 0

/-! ### The Mahler Recurrence -/

/-- The Mahler recurrence for the advantage sequence:
    δ₀ = ε, δ_{n+1} = α·δ_n + β·δ_n·δ_{⌊n/d⌋} + γ·(δ_{⌊n/d²⌋})² -/
def satisfiesMahlerRecurrence {R : Type*} [Semiring R] (p : MahlerParams R)
    (δ : ℕ → R) : Prop :=
  δ 0 = p.ε ∧
  ∀ n : ℕ, δ (n + 1) = p.α * δ n + p.β * δ n * δ (n / p.d) +
                         p.γ * (δ (n / p.d ^ 2)) ^ 2

/-! ### Dilation Operator -/

/-- The dilation operator: F(z) ↦ F(z^d).
    Coefficient k of dilate d f is: coeff (k/d) f if d ∣ k, else 0. -/
noncomputable def dilate {R : Type*} [Semiring R] (d : ℕ) (f : R⟦X⟧) : R⟦X⟧ :=
  mk fun k => if d ∣ k then coeff (k / d) f else 0

/-- Coefficient extraction for the dilation operator. -/
theorem coeff_dilate {R : Type*} [Semiring R] (d : ℕ) (f : R⟦X⟧) (n : ℕ) :
    coeff n (dilate d f) = if d ∣ n then coeff (n / d) f else 0 := by
  simp [dilate, coeff_mk]

end PrivacyMahler
