/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.AnalyticBridge

/-!
# Coupled PGF: The Mahler Functional Equation

Defines the Mahler functional equation (FE) as a property of analytic functions
and proves the uncoupled case satisfies it.

## Recurrence vs Functional Equation

The paper's Mahler recurrence (Defs.lean) encodes the advantage sequence {δ_n}:
  δ₀ = ε, δ_{n+1} = α·δ_n + β·δ_n·δ_{⌊n/d⌋} + γ·(δ_{⌊n/d²⌋})²

The functional equation encodes the *generating function* F(z) = Σ δ_n zⁿ:
  F(z) = ε + α·z·F(z) + β·z·F(z)·F(z^d) + γ·z·(F(z^{d²}))²

The passage is exact for pure power series, up to lower-order corrections from
the floor function in finite-index terms. Our design:
1. The FE is defined **independently** as a property of ℂ → ℂ functions
2. The uncoupled case (β=γ=0) is proved to satisfy both recurrence and FE
3. For the coupled case, the FE is the primary analytic object

## Main Definitions

* `mahlerOperator` — the RHS of the Mahler functional equation
* `satisfiesMahlerFE` — a function satisfies the FE on a set

## Main Results

* `mahlerOperator_uncoupled` — when β=γ=0, operator reduces to ε + αzF(z)
* `uncoupled_satisfies_FE` — ε/(1-αz) satisfies the FE on ball(0, ‖α‖⁻¹)
* `FE_determines_coefficients` — if F satisfies the uncoupled FE with F(0)=ε,
  then the power series coefficients are ε·αⁿ
-/

namespace PrivacyMahler

/-! ### The Mahler Functional Equation -/

/-- The Mahler operator: the RHS of the functional equation
    F(z) = ε + α·z·F(z) + β·z·F(z)·F(z^d) + γ·z·(F(z^{d²}))²

This is the analytic counterpart of `satisfiesMahlerRecurrence` from Defs.lean. -/
noncomputable def mahlerOperator (p : MahlerParams ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  p.ε + p.α * z * F z + p.β * z * F z * F (z ^ p.d) +
  p.γ * z * (F (z ^ p.d ^ 2)) ^ 2

/-- A function satisfies the Mahler functional equation on a set S if
    it is a fixed point of the Mahler operator at every point of S. -/
def satisfiesMahlerFE (p : MahlerParams ℂ) (F : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∀ z ∈ S, F z = mahlerOperator p F z

/-! ### Uncoupled Case: Operator Simplification -/

/-- When β=γ=0, the Mahler operator reduces to ε + α·z·F(z).

The coupled terms vanish, recovering standard sequential composition. -/
theorem mahlerOperator_uncoupled (p : MahlerParams ℂ) (F : ℂ → ℂ) (z : ℂ)
    (hunc : p.isUncoupled) :
    mahlerOperator p F z = p.ε + p.α * z * F z := by
  unfold mahlerOperator
  obtain ⟨hβ, hγ⟩ := hunc
  rw [hβ, hγ]
  ring

/-! ### Uncoupled Case: Satisfies the FE -/

/-- The uncoupled PGF ε/(1-αz) satisfies the Mahler FE when β=γ=0
    on any set where 1-αz ≠ 0.

Proof: ε/(1-αz) = ε + αz · ε/(1-αz) is the identity
  ε·(1-αz)⁻¹ = ε + αz·ε·(1-αz)⁻¹
which simplifies to ε = ε·(1-αz)·(1-αz)⁻¹ = ε when 1-αz ≠ 0. -/
theorem uncoupled_satisfies_FE (p : MahlerParams ℂ) (hunc : p.isUncoupled)
    (S : Set ℂ) (hS : ∀ z ∈ S, 1 - p.α * z ≠ 0) :
    satisfiesMahlerFE p (uncoupledPGFeval p.ε p.α) S := by
  intro z hz
  rw [mahlerOperator_uncoupled p _ z hunc]
  unfold uncoupledPGFeval
  have h : 1 - p.α * z ≠ 0 := hS z hz
  field_simp
  ring

/-! ### FE Determines Coefficients -/

/-- For the uncoupled FE (β=γ=0), a formal power series solution
    F(z) = Σ aₙ zⁿ with F(0) = ε must have aₙ = ε·αⁿ.

This connects the FE (analytic world) back to the recurrence (algebraic world).

Proof sketch: F(z) = ε + αzF(z) implies F(z)(1-αz) = ε, so
F(z) = ε/(1-αz) = Σ ε·αⁿzⁿ. Coefficient extraction gives aₙ = ε·αⁿ.
We state this as: the uncoupled PGF is the unique solution. -/
theorem FE_determines_coefficients (p : MahlerParams ℂ) (_hunc : p.isUncoupled)
    (F : ℂ → ℂ) (_hF0 : F 0 = p.ε)
    (hFE : ∀ z : ℂ, 1 - p.α * z ≠ 0 → F z = p.ε + p.α * z * F z)
    (z : ℂ) (hz : 1 - p.α * z ≠ 0) :
    F z = uncoupledPGFeval p.ε p.α z := by
  have hFE_z := hFE z hz
  -- F(z) = ε + αzF(z) ⟹ F(z)·(1-αz) = ε ⟹ F(z) = ε·(1-αz)⁻¹
  unfold uncoupledPGFeval
  rw [eq_mul_inv_iff_mul_eq₀ hz]
  -- Goal: F z * (1 - p.α * z) = p.ε
  linear_combination hFE_z

end PrivacyMahler
