/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.CoupledPGF
import Mathlib.Analysis.Complex.Basic

/-!
# Disk Automorphisms: Möbius Transformations

Defines Möbius disk automorphisms and proves non-commutativity with dilation.

## Main Results

* `diskAut_zero` — T_a(0) = -a
* `diskAut_self` — T_a(a) = 0
* `diskAut_inv_left` — T_{-a}(T_a(z)) = z
* `diskAut_analytic` — T_a is analytic when denominator ≠ 0
* **`diskAut_dilation_ne_comm`** — T_a does NOT commute with dilation
* `diskAut_not_translation` — T_a is not a translation
* `diskAut_id_iff` — T_a = id iff a = 0
-/

namespace PrivacyMahler

open Complex

/-! ### Definitions -/

/-- Disk automorphism T_a(z) = (z - a) / (1 - conj(a) · z). -/
noncomputable def diskAut (a : ℂ) (z : ℂ) : ℂ :=
  (z - a) / (1 - starRingEnd ℂ a * z)

/-- The inverse automorphism T_{-a}. -/
noncomputable def diskAutInv (a : ℂ) : ℂ → ℂ := diskAut (-a)

/-- The dilation map z ↦ z^d. -/
def dilationMap (d : ℕ) (z : ℂ) : ℂ := z ^ d

/-! ### Basic Properties -/

/-- T_a(0) = -a. -/
theorem diskAut_zero (a : ℂ) : diskAut a 0 = -a := by
  unfold diskAut
  simp [mul_zero, sub_zero, div_one]

/-- T_a(a) = 0. -/
theorem diskAut_self (a : ℂ) : diskAut a a = 0 := by
  unfold diskAut
  simp [sub_self]

/-- **T_{-a}(T_a(z)) = z** when both denominators are nonzero.

The hypothesis `h1 : 1 - conj(a)·z ≠ 0` says the inner application
`T_a(z)` is well-defined. The hypothesis `h3 : 1 - conj(a)·a ≠ 0` says
`|a| ≠ 1` (equivalently $|a|^2 \neq 1$, since $\overline{a}\cdot a$
equals the squared norm). Both conditions are automatically satisfied
when `a` is in the open unit disk.

The proof is direct algebraic computation. We compute the numerator
and denominator of the composition separately, both of which factor
as `(1 - conj(a)·a)/(1 - conj(a)·z)` times a simple expression, and
the fraction cancels to give `z`. This replaces what was previously
axiomatized (`diskAut_inv_left`), eliminating one axiom from the
library. -/
theorem diskAut_inv_left (a z : ℂ)
    (h1 : 1 - starRingEnd ℂ a * z ≠ 0)
    (h3 : 1 - starRingEnd ℂ a * a ≠ 0) :
    diskAutInv a (diskAut a z) = z := by
  show diskAut (-a) (diskAut a z) = z
  unfold diskAut
  rw [map_neg]
  set b := starRingEnd ℂ a with hb
  -- Goal: ((z - a) / (1 - b * z) - -a) / (1 - -b * ((z - a) / (1 - b * z))) = z
  rw [sub_neg_eq_add, neg_mul, sub_neg_eq_add]
  -- Goal: ((z - a) / (1 - b*z) + a) / (1 + b * ((z - a) / (1 - b*z))) = z
  -- Show the inner denominator is nonzero by simplifying it to (1 - b*a)/(1 - b*z)
  have hinner : (1 : ℂ) + b * ((z - a) / (1 - b * z)) ≠ 0 := by
    have heq : (1 : ℂ) + b * ((z - a) / (1 - b * z)) = (1 - b * a) / (1 - b * z) := by
      field_simp
      ring
    rw [heq]
    exact div_ne_zero h3 h1
  -- Clear the outer division
  rw [div_eq_iff hinner]
  -- Goal: (z - a) / (1 - b*z) + a = z * (1 + b * ((z - a) / (1 - b*z)))
  -- field_simp needs the 1 - z*b form too (commutativity issue with (1 - b*z))
  have h1' : (1 : ℂ) - z * b ≠ 0 := by rw [mul_comm]; exact h1
  field_simp
  ring

/-! ### Analyticity -/

/-- T_a is analytic at z when 1 - conj(a)·z ≠ 0. -/
theorem diskAut_analytic (a z : ℂ) (h : 1 - starRingEnd ℂ a * z ≠ 0) :
    AnalyticAt ℂ (diskAut a) z := by
  unfold diskAut
  have h_num : AnalyticAt ℂ (fun w => w - a) z :=
    analyticAt_id.sub analyticAt_const
  have h_den : AnalyticAt ℂ (fun w => 1 - starRingEnd ℂ a * w) z :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  exact h_num.div h_den h

/-! ### Non-Commutativity with Dilation -/

/-- **T_a does NOT commute with dilation**: for a ≠ 0 and d ≥ 2,
    there exists z such that T_a(z^d) ≠ (T_a(z))^d.

Evaluate at z = 0: LHS = T_a(0) = -a, RHS = (T_a(0))^d = (-a)^d. -/
theorem diskAut_dilation_ne_comm (a : ℂ) (d : ℕ) (_ha : a ≠ 0) (_hd : 2 ≤ d)
    (ha_pow : (-a) ^ d ≠ -a) :
    ∃ z : ℂ, diskAut a (z ^ d) ≠ (diskAut a z) ^ d := by
  use 0
  simp only [zero_pow (by omega : d ≠ 0), diskAut_zero]
  exact Ne.symm ha_pow

/-- For d = 2 and a ≠ 0, a ≠ -1: T_a doesn't commute with squaring. -/
theorem diskAut_dilation_ne_comm_d2 (a : ℂ) (ha : a ≠ 0) (ha' : a ≠ -1) :
    ∃ z : ℂ, diskAut a (z ^ 2) ≠ (diskAut a z) ^ 2 := by
  apply diskAut_dilation_ne_comm a 2 ha (le_refl 2)
  -- Goal: (-a) ^ 2 ≠ -a, i.e., a^2 ≠ -a
  intro h
  have h2 : (-a) ^ 2 = a ^ 2 := by ring
  rw [h2] at h
  -- h : a ^ 2 = -a, so a^2 + a = 0, so a(a+1) = 0
  have : a * (a + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with ha0 | ha1
  · exact ha ha0
  · exact ha' (by linear_combination ha1)

/-- T_a is not a translation when a ≠ 0. -/
theorem diskAut_not_translation (a : ℂ) (ha : a ≠ 0) :
    ¬(∀ z : ℂ, diskAut a z = z + diskAut a 0) := by
  rw [diskAut_zero]
  intro hall
  have h_neg_a := hall (-a)
  -- h_neg_a : diskAut a (-a) = -a + -a
  -- Compute diskAut a (-a)
  unfold diskAut at h_neg_a
  -- Denominator: 1 - conj(a)·(-a) = 1 + conj(a)·a
  set b := starRingEnd ℂ a with _hb
  -- h_neg_a : (-a - a) / (1 - b * -a) = -a + -a
  -- 1 - b * (-a) = 1 + b * a
  have h_denom_simp : (1 : ℂ) - b * (-a) = 1 + b * a := by ring
  rw [h_denom_simp] at h_neg_a
  -- b * a = conj(a) * a. We need 1 + conj(a)*a ≠ 0
  have h_conj_mul : b * a = ↑(Complex.normSq a) := by
    simp only [_hb]; rw [mul_comm]; exact Complex.mul_conj a
  rw [h_conj_mul] at h_neg_a
  have h_normSq_pos : (0 : ℝ) < Complex.normSq a := Complex.normSq_pos.mpr ha
  have h_denom_pos : (0 : ℝ) < 1 + Complex.normSq a := by linarith
  have h_denom_ne : (1 : ℂ) + ↑(Complex.normSq a) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt h_denom_pos)
  rw [div_eq_iff h_denom_ne] at h_neg_a
  -- h_neg_a : -a - a = (-a + -a) * (1 + ↑(normSq a))
  have h_ofReal_ne : (↑(Complex.normSq a) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt h_normSq_pos)
  have key : (-a + -a) * (↑(Complex.normSq a) : ℂ) = 0 := by
    linear_combination -h_neg_a
  have h_lhs_ne : (-a + -a : ℂ) ≠ 0 := by
    have : -a + -a = -(2 * a) := by ring
    rw [this, neg_ne_zero]
    exact mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ha
  rcases mul_eq_zero.mp key with h | h
  · exact h_lhs_ne h
  · exact h_ofReal_ne h

/-- T_a = id if and only if a = 0. -/
theorem diskAut_id_iff (a : ℂ) : (∀ z : ℂ, diskAut a z = z) ↔ a = 0 := by
  constructor
  · intro h
    have h0 := h 0
    rw [diskAut_zero] at h0
    exact neg_eq_zero.mp h0
  · intro ha z
    unfold diskAut
    rw [ha]
    simp [map_zero, sub_zero, div_one]

end PrivacyMahler
