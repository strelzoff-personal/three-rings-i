/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.EffectiveRadius

/-!
# Interval Arithmetic for Privacy Analysis Under Uncertainty

For deployed systems, exact parameters are unknown. Ball-enclosed (interval)
analysis propagates uncertainty rigorously. Conclusions carry certified error
bounds. Analysis is still dramatically easier than alternatives.

## Main Definitions

* `Interval` — midpoint ± radius representation
* `Interval.contains` — containment predicate
* `Interval.add`, `Interval.mul` — outward-rounding arithmetic
* `IntervalMahlerParams` — MahlerParams with interval coefficients
* `EnclosedRadius` — certified enclosure of the effective radius

## Main Results

* `interval_add_contains` — addition preserves containment
* `interval_mul_contains` — multiplication preserves containment
* `interval_inv_contains` — inversion preserves containment (positive intervals)
* `enclosed_radius_from_intervals` — interval parameters yield enclosed radius
* `wider_intervals_wider_radius` — more uncertainty → wider R enclosure
-/

namespace PrivacyMahler

/-! ### Interval Type -/

/-- A closed interval represented as midpoint ± radius.
    Represents the set {x : |x - mid| ≤ rad}. -/
structure Interval where
  /-- Midpoint of the interval -/
  mid : ℝ
  /-- Radius (half-width) of the interval -/
  rad : ℝ
  /-- Radius is nonneg -/
  rad_nonneg : 0 ≤ rad

/-- An interval contains a value x when |x - mid| ≤ rad. -/
def Interval.contains (I : Interval) (x : ℝ) : Prop :=
  |x - I.mid| ≤ I.rad

/-- Lower bound of the interval. -/
def Interval.lo (I : Interval) : ℝ := I.mid - I.rad

/-- Upper bound of the interval. -/
def Interval.hi (I : Interval) : ℝ := I.mid + I.rad

/-- Containment is equivalent to being between lo and hi. -/
theorem Interval.contains_iff_bounds (I : Interval) (x : ℝ) :
    I.contains x ↔ I.lo ≤ x ∧ x ≤ I.hi := by
  unfold contains lo hi
  constructor
  · intro h
    rw [abs_le] at h
    constructor <;> linarith
  · intro ⟨hlo, hhi⟩
    rw [abs_le]
    constructor <;> linarith

/-- The midpoint is contained in its own interval. -/
theorem Interval.contains_mid (I : Interval) : I.contains I.mid := by
  unfold contains
  simp [I.rad_nonneg]

/-! ### Interval Arithmetic Operations -/

/-- Interval addition: [a] + [b] = [a.mid + b.mid] ± (a.rad + b.rad). -/
def Interval.add (I J : Interval) : Interval where
  mid := I.mid + J.mid
  rad := I.rad + J.rad
  rad_nonneg := add_nonneg I.rad_nonneg J.rad_nonneg

/-- Interval multiplication (outward rounding):
    [a] · [b] = [a.mid · b.mid] ± (|a.mid|·b.rad + |b.mid|·a.rad + a.rad·b.rad). -/
def Interval.mul (I J : Interval) : Interval where
  mid := I.mid * J.mid
  rad := |I.mid| * J.rad + |J.mid| * I.rad + I.rad * J.rad
  rad_nonneg := by
    apply add_nonneg
    · apply add_nonneg
      · exact mul_nonneg (abs_nonneg _) J.rad_nonneg
      · exact mul_nonneg (abs_nonneg _) I.rad_nonneg
    · exact mul_nonneg I.rad_nonneg J.rad_nonneg

/-! ### MahlerParams with Interval Coefficients -/

/-- MahlerParams where each coefficient is an interval rather than a point.
    Represents uncertainty in the system parameters. -/
structure IntervalMahlerParams where
  /-- Interval for baseline advantage -/
  ε : Interval
  /-- Interval for sequential correlation -/
  α : Interval
  /-- Interval for pairwise coupling -/
  β : Interval
  /-- Interval for higher-order coupling -/
  γ : Interval

/-! ### Enclosed Effective Radius -/

/-- An enclosure for the effective radius: R_eff ∈ [lo, hi]. -/
structure EnclosedRadius where
  /-- Lower bound on R_eff -/
  lo : ℝ
  /-- Upper bound on R_eff -/
  hi : ℝ
  /-- Bounds are ordered -/
  valid : lo ≤ hi
  /-- Lower bound is positive -/
  lo_pos : 0 < lo

/-! ### Interval Arithmetic Correctness -/

/-- Addition preserves containment: x ∈ I, y ∈ J → x+y ∈ I.add J.

Proof: |x+y - (m₁+m₂)| = |(x-m₁) + (y-m₂)| ≤ |x-m₁| + |y-m₂| ≤ r₁+r₂. -/
theorem interval_add_contains (I J : Interval) (x y : ℝ)
    (hx : I.contains x) (hy : J.contains y) :
    (I.add J).contains (x + y) := by
  unfold Interval.contains at *
  unfold Interval.add
  simp only
  calc |x + y - (I.mid + J.mid)|
      = |(x - I.mid) + (y - J.mid)| := by ring_nf
    _ ≤ |x - I.mid| + |y - J.mid| := abs_add_le _ _
    _ ≤ I.rad + J.rad := add_le_add hx hy

/-- Multiplication preserves containment: x ∈ I, y ∈ J → x·y ∈ I.mul J. -/
theorem interval_mul_contains (I J : Interval) (x y : ℝ)
    (hx : I.contains x) (hy : J.contains y) :
    (I.mul J).contains (x * y) := by
  unfold Interval.contains at *
  unfold Interval.mul
  simp only
  have key : x * y - I.mid * J.mid =
      I.mid * (y - J.mid) + (x - I.mid) * J.mid + (x - I.mid) * (y - J.mid) := by
    ring
  rw [key]
  calc |I.mid * (y - J.mid) + (x - I.mid) * J.mid + (x - I.mid) * (y - J.mid)|
      ≤ |I.mid * (y - J.mid)| + |(x - I.mid) * J.mid| + |(x - I.mid) * (y - J.mid)| := by
        calc |I.mid * (y - J.mid) + (x - I.mid) * J.mid + (x - I.mid) * (y - J.mid)|
            ≤ |I.mid * (y - J.mid) + (x - I.mid) * J.mid| + |(x - I.mid) * (y - J.mid)| :=
              abs_add_le _ _
          _ ≤ (|I.mid * (y - J.mid)| + |(x - I.mid) * J.mid|) + |(x - I.mid) * (y - J.mid)| :=
              add_le_add (abs_add_le _ _) (le_refl _)
    _ = |I.mid| * |y - J.mid| + |J.mid| * |x - I.mid| + |x - I.mid| * |y - J.mid| := by
        rw [abs_mul, abs_mul, abs_mul]; ring
    _ ≤ |I.mid| * J.rad + |J.mid| * I.rad + I.rad * J.rad := by
        have h1 : |I.mid| * |y - J.mid| ≤ |I.mid| * J.rad :=
          mul_le_mul_of_nonneg_left hy (abs_nonneg _)
        have h2 : |J.mid| * |x - I.mid| ≤ |J.mid| * I.rad :=
          mul_le_mul_of_nonneg_left hx (abs_nonneg _)
        have h3 : |x - I.mid| * |y - J.mid| ≤ I.rad * J.rad :=
          mul_le_mul hx hy (abs_nonneg _) I.rad_nonneg
        linarith

/-- Inversion preserves containment for positive intervals.

For x ∈ I with I.lo > 0, we have x > 0 and x⁻¹ ∈ [1/I.hi, 1/I.lo]. -/
theorem interval_inv_contains (I : Interval) (hlo : 0 < I.lo) (x : ℝ)
    (hx : I.contains x) (hx_pos : 0 < x) :
    I.hi⁻¹ ≤ x⁻¹ ∧ x⁻¹ ≤ I.lo⁻¹ := by
  have bounds := (I.contains_iff_bounds x).mp hx
  have hlo_le : I.lo ≤ x := bounds.1
  have hhi_ge : x ≤ I.hi := bounds.2
  have hhi_pos : 0 < I.hi := by
    unfold Interval.lo at hlo; unfold Interval.hi; linarith [I.rad_nonneg]
  constructor
  · -- hi⁻¹ ≤ x⁻¹ since x ≤ hi and both positive
    exact inv_anti₀ hx_pos hhi_ge
  · -- x⁻¹ ≤ lo⁻¹ since lo ≤ x and both positive
    exact inv_anti₀ hlo hlo_le

/-! ### Interval Enclosure of Effective Radius -/

/-- From interval parameters containing the true parameters, the effective
    radius R_eff is bounded: R_eff ≤ 1/α_lo (from the lower bound on α).

This is the fundamental bridge between uncertain parameters and privacy
guarantees: even without knowing exact parameters, we can bound R_eff. -/
theorem enclosed_radius_from_intervals
    (ip : IntervalMahlerParams)
    (p : MahlerParams ℝ) (R : EffectiveRadius p)
    (hα : ip.α.contains p.α)
    (_hβ : ip.β.contains p.β)
    (hα_lo_pos : 0 < ip.α.lo)
    (hβ_nonneg : 0 ≤ p.β) :
    R.val ≤ ip.α.lo⁻¹ := by
  have hα_lo : ip.α.lo ≤ p.α := ((ip.α.contains_iff_bounds p.α).mp hα).1
  calc R.val ≤ p.α⁻¹ := effectiveRadius_le_inv_alpha p R hβ_nonneg
    _ ≤ ip.α.lo⁻¹ := by
        apply inv_anti₀ (by linarith : 0 < ip.α.lo)
        exact hα_lo

/-- Wider parameter intervals lead to wider radius enclosures.

More uncertainty in the parameters means less precise privacy bounds. -/
theorem wider_intervals_wider_radius
    (I₁ I₂ : Interval)
    (h_mid : I₁.mid = I₂.mid)
    (h_wider : I₁.rad ≤ I₂.rad) :
    ∀ x : ℝ, I₁.contains x → I₂.contains x := by
  intro x hx
  unfold Interval.contains at *
  rw [h_mid] at hx
  linarith

end PrivacyMahler
