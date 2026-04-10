/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.PGF
import PrivacyMahler.Convergence

/-!
# k-fold Composition Bounds

Basic composition theorem: k independent mechanisms with identical
advantage sequences compose with total advantage bounded by k·ε.

## Main Results

* `basic_composition_sum` — k-fold partial sum factors as ε · Σ α^n
* `basic_composition_bound` — over ℝ: Σ_{n<k} εα^n ≤ kε when 0 ≤ α ≤ 1
* `convolution_coeff` — n-th coefficient of PGF product via antidiagonal sum
* `composition_amplifies` — convolution grows linearly vs single PGF

## Privacy Interpretation

The basic bound k·ε is tight for α = 1 (worst-case sequential composition).
The advanced √k bound (Kairouz–Oh–Viswanath) requires saddle-point analysis
of the moment generating function — this is Tier 3 material.

## Lean 4 / Mathlib API

Key results used:
- `Finset.sum_le_sum` — pointwise bound implies sum bound
- `Finset.sum_const` — sum of constant = card · constant
- `coeff_mul` — convolution formula for power series multiplication
-/

namespace PrivacyMahler

open PowerSeries

/-! ### Basic Composition: Sum Factoring -/

/-- The k-fold partial sum factors: Σ_{n<k} εα^n = ε · Σ_{n<k} α^n. -/
theorem basic_composition_sum {R : Type*} [CommRing R] (ε α : R) (k : ℕ) :
    (Finset.range k).sum (fun n => ε * α ^ n) =
    ε * (Finset.range k).sum (fun n => α ^ n) := by
  rw [← Finset.mul_sum]

/-! ### Basic Composition Bound -/

/-- Over ℝ: the k-fold partial sum is bounded by k·ε when 0 ≤ α ≤ 1.

This is the **basic composition theorem**: k sequential applications
of a mechanism with advantage ε have total advantage ≤ kε. -/
theorem basic_composition_bound (ε α : ℝ) (k : ℕ)
    (hε : 0 ≤ ε) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (Finset.range k).sum (fun n => ε * α ^ n) ≤ k * ε := by
  rw [basic_composition_sum]
  rw [show (k : ℝ) * ε = ε * k from by ring]
  apply mul_le_mul_of_nonneg_left _ hε
  calc (Finset.range k).sum (fun n => α ^ n)
      ≤ (Finset.range k).sum (fun _ => (1 : ℝ)) := by
        apply Finset.sum_le_sum
        intro n _
        exact pow_le_one₀ hα0 hα1
    _ = k := by
        rw [Finset.sum_const, Finset.card_range, Nat.smul_one_eq_cast]

/-! ### Convolution via Power Series Multiplication -/

/-- The n-th coefficient of the product of two uncoupled PGFs is
    a convolution over the antidiagonal:
    coeff_n(F₁·F₂) = Σ_{i+j=n} (ε₁α₁^i)(ε₂α₂^j). -/
theorem convolution_coeff {R : Type*} [CommRing R] (ε₁ α₁ ε₂ α₂ : R) (n : ℕ) :
    coeff n ((uncoupledPGF ε₁ α₁ : R⟦X⟧) * (uncoupledPGF ε₂ α₂ : R⟦X⟧)) =
    (Finset.antidiagonal n).sum (fun p => (ε₁ * α₁ ^ p.1) * (ε₂ * α₂ ^ p.2)) := by
  rw [coeff_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp [coeff_uncoupledPGF]

/-! ### Self-Convolution: Composition Amplification -/

/-- The n-th coefficient of F² (self-convolution) simplifies:
    coeff_n(F²) = ε² · Σ_{i+j=n} α^i · α^j = (n+1)·ε²·α^n

The last equality uses the fact that the antidiagonal of n has n+1 pairs
and α^i · α^j = α^n for all (i,j) with i + j = n. -/
theorem self_convolution_coeff {R : Type*} [CommRing R] (ε α : R) (n : ℕ) :
    coeff n ((uncoupledPGF ε α : R⟦X⟧) * (uncoupledPGF ε α : R⟦X⟧)) =
    (n + 1) * ε ^ 2 * α ^ n := by
  rw [convolution_coeff]
  have key : ∀ p ∈ Finset.antidiagonal n,
      (ε * α ^ p.1) * (ε * α ^ p.2) = ε ^ 2 * α ^ n := by
    intro ⟨i, j⟩ hmem
    rw [Finset.mem_antidiagonal] at hmem
    have h : α ^ i * α ^ j = α ^ n := by rw [← pow_add, hmem]
    calc (ε * α ^ i) * (ε * α ^ j) = ε ^ 2 * (α ^ i * α ^ j) := by ring
      _ = ε ^ 2 * α ^ n := by rw [h]
  rw [Finset.sum_congr rfl key, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  ring

/-- Composition amplification: the n-th coefficient of F² grows linearly
    in n compared to the n-th coefficient of F.

    coeff_n(F²) = (n+1) · ε · coeff_n(F) -/
theorem composition_amplifies {R : Type*} [CommRing R] (ε α : R) (n : ℕ) :
    coeff n ((uncoupledPGF ε α : R⟦X⟧) * (uncoupledPGF ε α : R⟦X⟧)) =
    (n + 1) * ε * coeff n (uncoupledPGF ε α : R⟦X⟧) := by
  rw [self_convolution_coeff, coeff_uncoupledPGF]
  ring

end PrivacyMahler
