/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.Defs

/-!
# Uncoupled Composition: Geometric Decay

When the cross-scale coupling vanishes (β = γ = 0), the Mahler recurrence
reduces to δ_{n+1} = α·δ_n, whose solution is the geometric sequence
δ_n = ε·α^n.

This is the framework's **consistency check**: it recovers standard
sequential composition in the independent-mechanisms limit.

## Main Results

* `uncoupled_recurrence_eq` — Mahler recurrence simplifies when β = γ = 0
* `seq_eq_geometric` — solution of δ_{n+1} = α·δ_n is δ_n = ε·α^n
* `uncoupled_solution` — the complete theorem for uncoupled systems
* `uncoupled_unique` — uniqueness of the solution

## Lean 4 Tactics Used

* `intro` — introduce universally quantified variables
* `obtain ⟨h₁, h₂⟩ := h` — destructure conjunction hypotheses
* `induction n with` — structural induction on natural numbers
* `rw [lemma]` — rewrite using an equality
* `ring` — commutative ring arithmetic
* `simp` — automated simplification
-/

namespace PrivacyMahler

/-! ### Uncoupled Recurrence Simplification -/

/-- When β = γ = 0, the Mahler recurrence reduces to δ_{n+1} = α·δ_n. -/
theorem uncoupled_recurrence_eq {R : Type*} [CommRing R]
    (p : MahlerParams R) (δ : ℕ → R)
    (hunc : p.isUncoupled) (hrec : satisfiesMahlerRecurrence p δ) :
    ∀ n : ℕ, δ (n + 1) = p.α * δ n := by
  intro n
  -- Destructure: hunc gives us p.β = 0 ∧ p.γ = 0
  obtain ⟨hβ, hγ⟩ := hunc
  -- Destructure: hrec gives us initial condition and recurrence step
  obtain ⟨_, hrec_step⟩ := hrec
  -- Apply the recurrence, substitute β = 0 and γ = 0, simplify
  rw [hrec_step n, hβ, hγ]
  ring

/-! ### Geometric Sequence Solution -/

/-- Any sequence satisfying δ_{n+1} = α·δ_n with δ_0 = ε equals ε·α^n.

In Lean 4, `induction n with` gives two goals:
- `| zero =>` — the base case (n = 0)
- `| succ n ih =>` — the step, where `ih : δ n = ε * α ^ n` -/
theorem seq_eq_geometric {R : Type*} [CommRing R] (ε α : R) (δ : ℕ → R)
    (h0 : δ 0 = ε) (hrec : ∀ n, δ (n + 1) = α * δ n) :
    ∀ n : ℕ, δ n = ε * α ^ n := by
  intro n
  induction n with
  | zero =>
    -- Goal: δ 0 = ε * α ^ 0 = ε * 1 = ε
    simp [h0]
  | succ n ih =>
    -- Goal: δ (n + 1) = ε * α ^ (n + 1)
    -- Step 1: δ (n + 1) = α * δ n  (by hrec)
    -- Step 2: δ n = ε * α ^ n       (by ih)
    -- Step 3: α * (ε * α ^ n) = ε * α ^ (n + 1)  (by ring)
    rw [hrec n, ih, pow_succ]
    ring

/-! ### Main Theorem -/

/-- The solution to the uncoupled Mahler system is δ_n = ε·α^n.

This is a **term-mode proof**: we compose results directly without
entering tactic mode. `hrec.1` extracts the first component of
the conjunction (the initial condition δ 0 = ε). -/
theorem uncoupled_solution {R : Type*} [CommRing R]
    (p : MahlerParams R) (δ : ℕ → R)
    (hunc : p.isUncoupled) (hrec : satisfiesMahlerRecurrence p δ) :
    ∀ n : ℕ, δ n = p.ε * p.α ^ n :=
  seq_eq_geometric p.ε p.α δ hrec.1 (uncoupled_recurrence_eq p δ hunc hrec)

/-- Uniqueness: any two solutions of the uncoupled system are equal. -/
theorem uncoupled_unique {R : Type*} [CommRing R]
    (p : MahlerParams R) (δ₁ δ₂ : ℕ → R)
    (hunc : p.isUncoupled)
    (h₁ : satisfiesMahlerRecurrence p δ₁)
    (h₂ : satisfiesMahlerRecurrence p δ₂) :
    ∀ n : ℕ, δ₁ n = δ₂ n := by
  intro n
  rw [uncoupled_solution p δ₁ hunc h₁ n, uncoupled_solution p δ₂ hunc h₂ n]

end PrivacyMahler
