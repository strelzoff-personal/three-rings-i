/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.Convergence

/-!
# Parseval Privacy Accounting

The L² energy P = Σ|δ_n|² = Σ(εα^n)² measures total information leakage.
For the uncoupled case, P = ε²/(1-α²) — a geometric series in α².

## Main Results

* `parsevalTerm_eq` — (εα^n)² = ε²·(α²)^n
* `parsevalTerm_nonneg` — squared terms are nonneg
* `summable_parseval` — Parseval series converges when 0 ≤ α < 1
* `hasSum_parseval` — sum = ε²·(1-α²)⁻¹
* `tsum_parseval` — tsum version
* `parseval_partial_closed` — partial sum identity in multiplication-cleared form

## Privacy Interpretation

The Parseval energy P(r) at r = 1 gives the total squared advantage:
- P < ∞ iff the PGF is in H² (Hardy space)
- The **criticality exponent** σ = 1 since P ~ (1-α²r²)⁻¹ near r = 1/α
-/

namespace PrivacyMahler

open Filter Topology

/-! ### Squared Coefficient Identity -/

/-- The squared PGF coefficient simplifies: (εα^n)² = ε²·(α²)^n. -/
theorem parsevalTerm_eq (ε α : ℝ) (n : ℕ) :
    (ε * α ^ n) ^ 2 = ε ^ 2 * (α ^ 2) ^ n := by
  ring

/-- Squared coefficients are nonneg. -/
theorem parsevalTerm_nonneg (ε α : ℝ) (n : ℕ) :
    0 ≤ (ε * α ^ n) ^ 2 :=
  sq_nonneg _

/-! ### α² < 1 from α < 1 -/

/-- If 0 ≤ α < 1 then 0 ≤ α² < 1. -/
theorem sq_nonneg_lt_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    0 ≤ α ^ 2 ∧ α ^ 2 < 1 :=
  ⟨sq_nonneg α, by nlinarith⟩

/-! ### Summability of the Parseval Series -/

/-- The Parseval series Σ(εα^n)² converges when 0 ≤ α < 1. -/
theorem summable_parseval (ε α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Summable (fun n : ℕ => (ε * α ^ n) ^ 2) := by
  simp_rw [parsevalTerm_eq]
  exact summable_uncoupled (ε ^ 2) (α ^ 2)
    (sq_nonneg_lt_one hα0 hα1).1 (sq_nonneg_lt_one hα0 hα1).2

/-! ### HasSum: Closed-Form Parseval Energy -/

/-- The Parseval energy sums to ε²·(1-α²)⁻¹. -/
theorem hasSum_parseval (ε α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    HasSum (fun n : ℕ => (ε * α ^ n) ^ 2) (ε ^ 2 * (1 - α ^ 2)⁻¹) := by
  simp_rw [parsevalTerm_eq]
  exact hasSum_uncoupled (ε ^ 2) (α ^ 2)
    (sq_nonneg_lt_one hα0 hα1).1 (sq_nonneg_lt_one hα0 hα1).2

/-! ### Tsum: Computable Parseval Energy -/

/-- The tsum of squared coefficients equals ε²·(1-α²)⁻¹. -/
theorem tsum_parseval (ε α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∑' n : ℕ, (ε * α ^ n) ^ 2 = ε ^ 2 * (1 - α ^ 2)⁻¹ :=
  (hasSum_parseval ε α hα0 hα1).tsum_eq

/-! ### Partial Sum Identity -/

/-- Parseval partial sum identity in multiplication-cleared form:
    (1 - α²) · Σ_{n=0}^{N} ε²(α²)^n = ε² · (1 - (α²)^{N+1})

This is the `partial_sum_geometric` from PGF.lean applied with α² in place of α. -/
theorem parseval_partial_closed (ε α : ℝ) :
    ∀ (N : ℕ), (1 - α ^ 2) * (Finset.range (N + 1)).sum (fun n => ε ^ 2 * (α ^ 2) ^ n) =
    ε ^ 2 * (1 - (α ^ 2) ^ (N + 1)) :=
  partial_sum_geometric (ε ^ 2) (α ^ 2)

/-! ### Parseval Energy at Radius r -/

/-- The Parseval energy P(r) = Σ (εα^n·r^n)² as a function of r,
    evaluated in closed form ε²/(1-(αr)²).

For r in the convergence disk |r| < 1/|α|, this converges to the
sum of squared advantage terms weighted by the observation budget r. -/
noncomputable def parsevalAt (ε α r : ℝ) : ℝ :=
  ε ^ 2 / (1 - (α * r) ^ 2)

/-- The Parseval series at radius r factors as a real geometric series
    in (αr)². -/
theorem hasSum_parsevalAt (ε α r : ℝ)
    (h_nn : 0 ≤ (α * r) ^ 2) (h_lt : (α * r) ^ 2 < 1) :
    HasSum (fun n : ℕ => (ε * α ^ n * r ^ n) ^ 2) (parsevalAt ε α r) := by
  unfold parsevalAt
  have hsum : HasSum (fun n : ℕ => ε ^ 2 * ((α * r) ^ 2) ^ n)
                     (ε ^ 2 * (1 - (α * r) ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one h_nn h_lt).mul_left (ε ^ 2)
  have key : (fun n : ℕ => (ε * α ^ n * r ^ n) ^ 2) =
             (fun n : ℕ => ε ^ 2 * ((α * r) ^ 2) ^ n) := by
    funext n; ring
  rw [key, div_eq_mul_inv]
  exact hsum

/-! ### Pole Form: P(r) Factors at the Boundary -/

/-- The Parseval energy factors as ε²/((1-αr)(1+αr)).

This exposes the simple-pole structure at r = 1/α: the denominator
has a simple zero coming from the (1-αr) factor. -/
theorem parsevalAt_pole_form (ε α r : ℝ) :
    parsevalAt ε α r = ε ^ 2 / ((1 - α * r) * (1 + α * r)) := by
  unfold parsevalAt
  have h : 1 - (α * r) ^ 2 = (1 - α * r) * (1 + α * r) := by ring
  rw [h]

/-! ### Residue at the Pole -/

/-- **The residue identity.** Multiplying the Parseval energy by (1 - αr)
    eliminates the simple pole and leaves the regular part ε²/(1+αr).

This is the algebraic content of the criticality exponent σ = 1: the
Parseval energy has a simple pole at r = 1/α, and the residue is
ε²/2 (obtained by evaluating ε²/(1+αr) at r = 1/α). -/
theorem parsevalAt_times_one_minus (ε α r : ℝ)
    (h1 : 1 - α * r ≠ 0) (h2 : 1 + α * r ≠ 0) :
    (1 - α * r) * parsevalAt ε α r = ε ^ 2 / (1 + α * r) := by
  rw [parsevalAt_pole_form]
  field_simp

/-! ### Criticality: The Limit at the Boundary -/

open Filter Topology

/-- **The criticality limit.** The function r ↦ ε²/(1+αr) is continuous
    at r = 1/α and evaluates there to ε²/2.

This is the formal statement that the residual factor in the simple-pole
decomposition of P(r) approaches ε²/2 as r → 1/α. The full criticality
statement says P(r) ~ (ε²/2)·(1-αr)⁻¹ near the boundary; this lemma is
the regular-part input to that asymptotic. -/
theorem parseval_criticality_limit (ε α : ℝ) (hα : 0 < α) :
    Tendsto (fun r => ε ^ 2 / (1 + α * r))
      (nhds (α⁻¹)) (nhds (ε ^ 2 / 2)) := by
  have h_eval : ε ^ 2 / (1 + α * α⁻¹) = ε ^ 2 / 2 := by
    rw [mul_inv_cancel₀ (ne_of_gt hα)]; norm_num
  rw [← h_eval]
  apply ContinuousAt.tendsto
  apply ContinuousAt.div continuousAt_const
  · exact continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  · rw [mul_inv_cancel₀ (ne_of_gt hα)]; norm_num

/-! ### Criticality Exponent (Symbolic) -/

/-- The criticality exponent σ = 1 for the uncoupled Parseval energy.

Mathematical content: near the convergence boundary r → 1/α, the
energy P(r) ~ (ε²/(2α)) · (1/α - r)⁻¹, i.e., a simple pole. The
exponent σ = 1 captures the order of the pole. -/
noncomputable def criticalityExponent : ℕ := 1

theorem criticalityExponent_eq_one : criticalityExponent = 1 := rfl

end PrivacyMahler
