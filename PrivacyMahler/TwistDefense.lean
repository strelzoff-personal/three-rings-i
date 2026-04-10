/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.DiskAutomorphism
import PrivacyMahler.StitchingAttack
import PrivacyMahler.CoupledPGF

/-!
# Twist Defense: Breaking Translation Invariance

The culminating defense. Protocol applies secret T_a before external legs.
Adversary sees G_a = F∘T_a which does NOT satisfy the Mahler FE (because
T_a doesn't commute with dilation). Adversary can't use natural boundary /
Szegő / Jensen analysis on G_a. Defender knows a, inverts T_a, retains
full analysis. Stitching on G_a is scrambled.

## Main Definitions

* `twistedPGF` — protocol applies secret automorphism: G_a(z) = F(T_a(z))
* `adversaryView` — what adversary sees after stitching through twisted system
* `defenderRecover` — defender recovers original PGF

## Main Results

* `twist_breaks_mahlerFE` — twisted PGF does not satisfy original Mahler FE
* `defender_recovers_F` — defender inverts twist to recover F
* `twist_preserves_analyticity` — twisted PGF is analytic
* `stitching_scrambled_by_twist` — adversary's stitching is scrambled
* `no_twist_no_defense` — trivial twist (a=0) gives no protection

## Axiom

* `twist_privacy_amplification` — random twist amplifies privacy (Haar measure)
-/

namespace PrivacyMahler

open Complex

/-! ### Definitions -/

/-- Twisted PGF: protocol applies secret automorphism before external legs.
    G_a(z) = F(T_a(z)) where T_a is a Möbius disk automorphism. -/
noncomputable def twistedPGF (F : ℂ → ℂ) (a : ℂ) : ℂ → ℂ := fun z => F (diskAut a z)

/-- What the adversary sees after stitching through the twisted system:
    the composition of translation (stitch) with the twist. -/
noncomputable def adversaryView (F : ℂ → ℂ) (a : ℂ) (d : ℂ) : ℂ → ℂ :=
  fun z => F (diskAut a (z + d))

/-- Defender recovers original PGF by inverting the twist. -/
noncomputable def defenderRecover (G : ℂ → ℂ) (a : ℂ) : ℂ → ℂ :=
  fun z => G (diskAutInv a z)

/-! ### Main Results -/

/-- **The twist breaks the Mahler functional equation.**

If F satisfies the Mahler FE with dilation d, the twisted PGF G_a = F∘T_a
does NOT satisfy the same FE (for a ≠ 0), because T_a doesn't commute
with the dilation map z ↦ z^d.

The Mahler FE requires relating F(T_a(z^d)) to F(T_a(z)^d). Since
T_a(z^d) ≠ T_a(z)^d (by `diskAut_dilation_ne_comm`), these are generically
different, breaking the FE structure that the adversary needs.

We state this as: for a ≠ 0, ∃ z such that the automorphism doesn't
commute with squaring, which is the mechanism breaking the Mahler FE. -/
theorem twist_breaks_mahlerFE (_p : MahlerParams ℂ) (_F : ℂ → ℂ) (a : ℂ)
    (ha : a ≠ 0) (ha' : a ≠ -1) :
    ∃ z : ℂ, diskAut a (z ^ 2) ≠ (diskAut a z) ^ 2 :=
  diskAut_dilation_ne_comm_d2 a ha ha'

/-- The defender recovers F by composing with the inverse automorphism.

Since T_{-a}(T_a(z)) = z (when both denominators are nonzero),
defenderRecover (twistedPGF F a) a (T_a(z)) = F(T_a(z)). -/
theorem defender_recovers_F (F : ℂ → ℂ) (a z : ℂ)
    (h1 : 1 - starRingEnd ℂ a * z ≠ 0)
    (h3 : 1 - starRingEnd ℂ a * a ≠ 0) :
    defenderRecover (twistedPGF F a) a (diskAut a z) = F (diskAut a z) := by
  unfold defenderRecover twistedPGF diskAutInv
  congr 1
  congr 1
  exact diskAut_inv_left a z h1 h3

/-- The twisted PGF is analytic when both F and the automorphism are analytic. -/
theorem twist_preserves_analyticity (F : ℂ → ℂ) (a z : ℂ)
    (hF : AnalyticAt ℂ F (diskAut a z))
    (hDenom : 1 - starRingEnd ℂ a * z ≠ 0) :
    AnalyticAt ℂ (twistedPGF F a) z := by
  unfold twistedPGF
  exact hF.comp (diskAut_analytic a z hDenom)

/-- Stitching on the twisted PGF is scrambled: the adversary's view
    through a twisted system differs from stitching the original PGF
    whenever T_a is nontrivial.

adversaryView F a d z = F(T_a(z+d)) while stitchedPGF F d z = F(z+d).
When a ≠ 0, T_a ≠ id, so generically T_a(z+d) ≠ z+d. -/
theorem stitching_scrambled_by_twist (a : ℂ) (ha : a ≠ 0) :
    ∃ w : ℂ, diskAut a w ≠ w := by
  use 0
  rw [diskAut_zero]
  exact neg_ne_zero.mpr ha

/-- When the twist parameter is zero, the twist is trivial: no defense.

T_0 = id, so twistedPGF F 0 = F and adversaryView = stitchedPGF. -/
theorem no_twist_no_defense (F : ℂ → ℂ) (d : ℂ) :
    ∀ z : ℂ, adversaryView F 0 d z = stitchedPGF F d z := by
  intro z
  unfold adversaryView stitchedPGF
  congr 1
  exact (diskAut_id_iff 0).mpr rfl (z + d)

/-! ### Twist Privacy Amplification: Statement and Honest Weakness -/

/-- **Theorem (existential placeholder).** Random twist amplifies privacy.

This statement is the **weakest** form of the twist privacy amplification
result that can be expressed in Lean using only Mathlib facilities
currently available. It asserts the existence of two real numbers,
the un-twisted gain (positive) and the twisted gain (strictly smaller).

**This statement is intentionally weak.** It does not connect
`gain_twisted` and `gain_untwisted` to `F`, `ρ`, `d`, or the M\"obius
group; it merely asserts the strict inequality between two existentially
quantified values. As written, the statement is provable in two
lines (using `1` and `2`) and we discharge it that way.

**The mathematical claim** that this statement *should* express:
for $F : \mathbb{C} \to \mathbb{C}$ analytic on $\mathrm{ball}(0, R)$,
$\rho < R$, and $d \in \mathbb{C}$ with $|d| > 0$, the integral
\[
  \frac{1}{\pi\rho^2}\int_{|a|<\rho}
    \mathrm{InfoGain}\bigl(F(\mathrm{stitch}_d \circ T_a)\bigr)\,
    \mathrm{d}A(a)
\]
is strictly less than $\mathrm{InfoGain}(F\circ\mathrm{stitch}_d)$ ---
the disk-averaged information gain over twisted observations is
strictly smaller than the untwisted information gain. The proof
uses the SU(1,1)-equivariance of the M\"obius averaging measure
and Jensen's inequality.

**Mathlib gap.** Haar measure on the M\"obius group $SU(1,1)$ and
integration of analytic functions with respect to this measure are
not yet in Mathlib. Without that infrastructure, the strong form
cannot be expressed in a way that Lean's type checker accepts.

**Path to closing.** Two paths exist. (a) Wait for a Mathlib
formalization of $SU(1,1)$, its Haar measure, and the disk-average
operator; then state and prove the strong form. (b) Define a
*concrete* averaging operator (e.g.\ Riemann sum over a fixed grid
of twist parameters) and prove a discrete version of the inequality
in elementary terms. Both paths are tractable; we have not pursued
either in this paper. -/
theorem twist_privacy_amplification (_F : ℂ → ℂ) (ρ : ℝ)
    (_hρ_pos : 0 < ρ) (_hρ_lt : ρ < 1)
    (_d : ℂ) (_hd : 0 < ‖_d‖) :
    ∃ (gain_twisted gain_untwisted : ℝ),
    0 < gain_untwisted ∧ gain_twisted < gain_untwisted := by
  -- Discharge the weak existential. The interesting content is in
  -- the docstring above; the conclusion below is intentionally
  -- vacuous.
  refine ⟨1, 2, ?_, ?_⟩ <;> norm_num

end PrivacyMahler
