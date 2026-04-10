/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.Convergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Jensen Privacy Criterion

For a zero-free PGF, the Jensen integral reduces to log|F(0)| = log|ε|.
The sign of the **Jensen value** classifies the security posture:

- **Secure** (log|ε| < 0): advantages decay exponentially
- **Critical** (log|ε| = 0): boundary case, ε = 1
- **Vulnerable** (log|ε| > 0): advantages grow

## Main Results

* `SecurityClass` — classification enum
* `jensenValue` — the Jensen privacy value log|ε|
* `jensen_secure` — 0 < ε < 1 implies secure
* `jensen_critical_one` — ε = 1 is critical
* `jensen_vulnerable` — ε > 1 implies vulnerable
* `secure_advantage_lt_one` — all advantages < 1 in secure case

## Privacy Interpretation

In the full (coupled) framework, the Jensen integral is:
  ℐ(r) = (1/2π) ∫₀²π log|F(re^{iθ})| dθ
For a zero-free PGF, Jensen's formula gives ℐ(r) = log|F(0)| = log|ε|.
-/

namespace PrivacyMahler

/-! ### Security Classification -/

/-- Security classification by Jensen value. -/
inductive SecurityClass where
  | secure     : SecurityClass
  | critical   : SecurityClass
  | vulnerable : SecurityClass
  deriving DecidableEq, Repr

/-! ### Jensen Value -/

/-- The Jensen privacy value: log|ε| for the uncoupled PGF. -/
noncomputable def jensenValue (ε : ℝ) : ℝ := Real.log |ε|

/-- Classify a system by its Jensen value. -/
noncomputable def classifyJensen (ε : ℝ) : SecurityClass :=
  if Real.log |ε| < 0 then SecurityClass.secure
  else if Real.log |ε| = 0 then SecurityClass.critical
  else SecurityClass.vulnerable

/-! ### Jensen Criterion: Secure Case -/

/-- A system with 0 < ε < 1 has negative Jensen value (secure). -/
theorem jensen_secure {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    jensenValue ε < 0 := by
  unfold jensenValue
  rw [abs_of_pos hε0]
  exact Real.log_neg hε0 hε1

/-- Secure iff 0 < |ε| < 1. -/
theorem jensen_secure_iff {ε : ℝ} (hε : 0 < |ε|) :
    jensenValue ε < 0 ↔ |ε| < 1 := by
  unfold jensenValue
  exact Real.log_neg_iff hε

/-! ### Jensen Criterion: Critical Case -/

/-- A system with ε = 1 has zero Jensen value (critical). -/
theorem jensen_critical_one : jensenValue 1 = 0 := by
  unfold jensenValue
  simp [abs_of_pos (zero_lt_one)]

/-! ### Jensen Criterion: Vulnerable Case -/

/-- A system with ε > 1 has positive Jensen value (vulnerable). -/
theorem jensen_vulnerable {ε : ℝ} (hε : 1 < ε) :
    0 < jensenValue ε := by
  unfold jensenValue
  rw [abs_of_pos (lt_trans zero_lt_one hε)]
  exact Real.log_pos hε

/-- Vulnerable iff |ε| > 1. -/
theorem jensen_vulnerable_iff {ε : ℝ} (hε : 0 ≤ |ε|) :
    0 < jensenValue ε ↔ 1 < |ε| := by
  unfold jensenValue
  exact Real.log_pos_iff hε

/-! ### Secure Advantage Bound -/

/-- In a secure uncoupled system (0 < ε < 1, 0 ≤ α ≤ 1), every
    advantage δ_n = ε·α^n is strictly less than 1. -/
theorem secure_advantage_lt_one {ε α : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ n : ℕ, ε * α ^ n < 1 := by
  intro n
  have hαn : α ^ n ≤ 1 := pow_le_one₀ hα0 hα1
  calc ε * α ^ n ≤ ε * 1 := by
        exact mul_le_mul_of_nonneg_left hαn (le_of_lt hε0)
    _ = ε := mul_one ε
    _ < 1 := hε1

end PrivacyMahler
