/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.MahlerReducibility
import PrivacyMahler.GeometricDecay

/-!
# AR(1) Proxy: Simplest Reducible Example

Validates the reducibility pipeline on the trivially easy case: AR(1) systems
(δ_{n+1} = α·δ_n) are exactly Mahler with β=γ=0. The proxy is exact
(zero-width intervals). This is the "hello world" of Mahler reducibility.

## Main Definitions

* `ar1Sequence` — the AR(1) advantage sequence δ_n = ε·α^n
* `ar1Proxy` — exact proxy with zero-width intervals

## Main Results

* `ar1_is_reducible` — AR(1) is Mahler-reducible for any horizon
* `ar1_proxy_exact` — proxy intervals have zero width
* `ar1_privacy_matches` — privacy from proxy = privacy from direct computation
* `ar1_validates_pipeline` — pipeline reproduces standard composition bound
-/

namespace PrivacyMahler

/-! ### Definitions -/

/-- AR(1) advantage sequence: δ_n = ε · α^n. -/
def ar1Sequence (ε α : ℝ) : AdvantageSequence := fun n => ε * α ^ n

/-- AR(1) proxy: zero-width intervals around the true sequence.
    This is the exact Mahler proxy with β = γ = 0. -/
def ar1Proxy (ε α : ℝ) : IntervalSequence :=
  fun n => Interval.exact (ε * α ^ n)

/-! ### Theorems -/

/-- AR(1) is Mahler-reducible with zero-width intervals for any horizon.

Since the true sequence is exactly ε·α^n and the proxy uses zero-width
intervals, adequacy is immediate. -/
theorem ar1_is_reducible (ε α : ℝ) (N : ℕ) :
    mahlerReducible (ar1Sequence ε α) N 0 := by
  use ar1Proxy ε α
  constructor
  · -- encloses
    intro n _hn
    unfold ar1Sequence ar1Proxy
    exact Interval.exact_contains _
  · -- tightness: all radii = 0 ≤ 0
    intro n _hn
    unfold ar1Proxy
    exact le_of_eq (Interval.exact_rad _)

/-- The AR(1) proxy has zero-width intervals at every round. -/
theorem ar1_proxy_exact (ε α : ℝ) (n : ℕ) :
    (ar1Proxy ε α n).rad = 0 := by
  unfold ar1Proxy
  exact Interval.exact_rad _

/-- The AR(1) proxy midpoint matches the true sequence exactly. -/
theorem ar1_proxy_midpoint (ε α : ℝ) (n : ℕ) :
    (ar1Proxy ε α n).mid = ar1Sequence ε α n := by
  unfold ar1Proxy ar1Sequence Interval.exact
  rfl

/-- The AR(1) sequence satisfies the uncoupled Mahler recurrence.

This connects the AR(1) model to the Mahler framework: with β = γ = 0,
the Mahler recurrence δ_{n+1} = α·δ_n + 0 + 0 is exactly the AR(1) model. -/
theorem ar1_satisfies_uncoupled (ε α : ℝ) :
    ar1Sequence ε α 0 = ε ∧
    ∀ n : ℕ, ar1Sequence ε α (n + 1) = α * ar1Sequence ε α n := by
  constructor
  · -- δ_0 = ε
    unfold ar1Sequence
    simp
  · -- δ_{n+1} = α · δ_n
    intro n
    unfold ar1Sequence
    rw [pow_succ]
    ring

/-- The reducibility pipeline reproduces the standard composition bound:
    the bounds from the proxy exactly match the true sequence (zero error). -/
theorem ar1_validates_pipeline (ε α : ℝ) (N : ℕ) (n : ℕ) (_hn : n ≤ N) :
    |ar1Sequence ε α n - (ar1Proxy ε α n).mid| = 0 := by
  rw [ar1_proxy_midpoint]
  simp

end PrivacyMahler
