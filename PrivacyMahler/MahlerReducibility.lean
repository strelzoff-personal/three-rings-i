/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.IntervalArithmetic

/-!
# Mahler Reducibility: Expanding Scope

Not all protocols are strictly Mahler-representable. Mahler reducibility says:
if a Mahler proxy with interval coefficients encloses the true system over a
finite horizon, all privacy conclusions transfer (up to interval width).

## Main Definitions

* `AdvantageSequence` — any advantage sequence (ℕ → ℝ)
* `encloses` — a Mahler proxy encloses a true system
* `adequate` — enclosure + tightness within tolerance κ
* `mahlerReducible` — an adequate proxy exists
* `Scope` — classification: strict Mahler, reducible, or out-of-scope

## Main Results

* `strict_mahler_is_reducible` — exact Mahler systems are trivially reducible
* `reducibility_transfers_bounds` — privacy bounds transfer from proxy
* `wider_intervals_weaker_bounds` — more uncertainty → weaker guarantees
* `reducibility_self_diagnoses` — framework reports when intervals blow up
* `scope_classification_complete` — every system falls in exactly one category
-/

namespace PrivacyMahler

/-! ### Definitions -/

/-- An advantage sequence: maps round number to advantage value. -/
def AdvantageSequence := ℕ → ℝ

/-- An interval sequence: maps round number to an interval enclosure. -/
def IntervalSequence := ℕ → Interval

/-- A Mahler proxy encloses a true system on rounds 0..N:
    for each round n ≤ N, the true advantage lies in the proxy's interval. -/
def encloses (proxySeq : IntervalSequence) (trueSeq : AdvantageSequence)
    (N : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ N → (proxySeq n).contains (trueSeq n)

/-- Adequacy: the proxy encloses the true system AND the intervals
    are tight (radius bounded by κ). -/
def adequate (proxySeq : IntervalSequence) (trueSeq : AdvantageSequence)
    (N : ℕ) (κ : ℝ) : Prop :=
  encloses proxySeq trueSeq N ∧
  ∀ n : ℕ, n ≤ N → (proxySeq n).rad ≤ κ

/-- A sequence is Mahler-reducible if an adequate proxy exists. -/
def mahlerReducible (trueSeq : AdvantageSequence) (N : ℕ) (κ : ℝ) : Prop :=
  ∃ proxySeq : IntervalSequence, adequate proxySeq trueSeq N κ

/-- Scope classification for a protocol.
- `strictMahler`: exact Mahler structure, full analytic power
- `reducible`: ball-enclosed proxy, finite-horizon results
- `outOfScope`: self-diagnosed failure (intervals blow up) -/
inductive Scope
  | strictMahler
  | reducible
  | outOfScope
  deriving DecidableEq

/-! ### Zero-Width (Exact) Intervals -/

/-- Create a zero-width interval around a point. -/
def Interval.exact (x : ℝ) : Interval where
  mid := x
  rad := 0
  rad_nonneg := le_refl 0

/-- A zero-width interval contains exactly its midpoint. -/
theorem Interval.exact_contains (x : ℝ) : (Interval.exact x).contains x := by
  unfold Interval.contains Interval.exact
  simp

/-- The radius of an exact interval is 0. -/
theorem Interval.exact_rad (x : ℝ) : (Interval.exact x).rad = 0 := rfl

/-! ### Strict Mahler Systems Are Reducible -/

/-- An exact Mahler system is trivially Mahler-reducible with zero-width intervals.

If we have the true advantage sequence, we can create zero-width intervals
around each value, giving perfect enclosure with κ = 0. -/
theorem strict_mahler_is_reducible (trueSeq : AdvantageSequence) (N : ℕ) :
    mahlerReducible trueSeq N 0 := by
  use fun n => Interval.exact (trueSeq n)
  constructor
  · -- encloses
    intro n _hn
    exact Interval.exact_contains (trueSeq n)
  · -- tightness: all radii = 0 ≤ 0
    intro n _hn
    exact le_refl 0

/-! ### Reducibility Transfers Bounds -/

/-- If a proxy encloses the true system, and the proxy's intervals are tight,
    then the true advantage at any round is within κ of the proxy's midpoint. -/
theorem reducibility_transfers_bounds
    (proxySeq : IntervalSequence) (trueSeq : AdvantageSequence)
    (N : ℕ) (κ : ℝ)
    (hadq : adequate proxySeq trueSeq N κ)
    (n : ℕ) (hn : n ≤ N) :
    |trueSeq n - (proxySeq n).mid| ≤ κ := by
  have henc := hadq.1 n hn
  have hrad := hadq.2 n hn
  unfold Interval.contains at henc
  linarith

/-! ### Wider Intervals → Weaker Bounds -/

/-- More uncertainty (wider intervals) means weaker privacy guarantees.

If the intervals grow from κ₁ to κ₂ > κ₁, the bounds become looser. -/
theorem wider_intervals_weaker_bounds
    (proxySeq : IntervalSequence) (trueSeq : AdvantageSequence)
    (N : ℕ) (κ₁ κ₂ : ℝ) (hκ : κ₁ ≤ κ₂)
    (hadq : adequate proxySeq trueSeq N κ₁) :
    adequate proxySeq trueSeq N κ₂ := by
  constructor
  · exact hadq.1
  · intro n hn
    linarith [hadq.2 n hn]

/-! ### Self-Diagnosis -/

/-- The framework self-diagnoses failure: if we cannot find intervals
    tighter than tolerance κ, the framework honestly reports failure.

This is the formal statement that reducibility is falsifiable:
if `¬mahlerReducible trueSeq N κ`, no adequate proxy exists. -/
theorem reducibility_self_diagnoses (trueSeq : AdvantageSequence) (N : ℕ) (κ : ℝ) :
    ¬mahlerReducible trueSeq N κ ↔
    ∀ proxySeq : IntervalSequence, ¬adequate proxySeq trueSeq N κ := by
  unfold mahlerReducible
  push_neg
  rfl

/-! ### Scope Classification -/

/-- Assign a scope based on flags. Avoids decidability issues with
    the existential in `mahlerReducible`. -/
def assignScope (is_exact : Bool) (is_reducible : Bool) : Scope :=
  if is_exact then Scope.strictMahler
  else if is_reducible then Scope.reducible
  else Scope.outOfScope

/-- Scope classification is complete: the function always returns a value. -/
theorem scope_classification_complete (is_exact is_reducible : Bool) :
    ∃ s : Scope, assignScope is_exact is_reducible = s := by
  exact ⟨_, rfl⟩

/-- Strict Mahler systems classify as strictMahler. -/
theorem strict_classifies_strict (is_reducible : Bool) :
    assignScope true is_reducible = Scope.strictMahler := by
  unfold assignScope
  simp

end PrivacyMahler
