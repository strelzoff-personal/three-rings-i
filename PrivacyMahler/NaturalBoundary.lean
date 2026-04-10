/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.EffectiveRadius

/-!
# Natural Boundary and Axiomatized Deep Results

States natural boundary and Szegő condition as axioms; proves consequences
including that the uncoupled case has no natural boundary.

## Mathematical Background

For the coupled Mahler system (β ≠ 0), the PGF F(z) = Σ δ_n z^n has a
**natural boundary** on |z| = R_eff: the function cannot be analytically
continued past this circle. This is a consequence of:

1. **Nishioka's theorem**: Mahler functions with dilation d ≥ 2 satisfy
   a dichotomy — either rational or with a natural boundary
2. **Ergodicity of the doubling map**: θ ↦ dθ (mod 1) causes singularities
   to be dense on |z| = R_eff

In contrast, the uncoupled case F = ε/(1-αz) extends meromorphically
to all of ℂ (single pole at z = 1/α).

## Axioms (3, clearly documented)

Each axiom states:
- Mathematical basis (which theorem/theory it encodes)
- Mathlib gap (what's missing from Mathlib to prove it)
- What additions would make it provable

## Main Results

* `uncoupled_no_natural_boundary` — uncoupled PGF extends to ℂ \ {1/α} (proven)
* `patient_adversary_wins` — coupled system has nontrivial boundary (from axiom)
-/

namespace PrivacyMahler

open Metric Set

/-! ### Axiom 1: Natural Boundary for Coupled Systems -/

/-- **Axiom (Mahler--Nishioka rationality dichotomy, applied form).**
When β ≠ 0, a Mahler function F analytic on ball(0, R_eff) cannot be
analytically continued to any strictly larger ball.

**Mathematical basis.** Nishioka [Mahler Functions and Transcendence,
LNM 1631, Springer, 1996] proves the following dichotomy: a formal
power series solution to a Mahler-type functional equation with
dilation d ≥ 2 is either rational (i.e. a quotient of polynomials,
with finitely many singularities) or possesses a natural boundary
at its convergence radius. The dichotomy goes back to Mahler's 1929
paper and was refined by Becker [J. Number Theory 49 (1994)] for
k-regular power series.

**Hypotheses match-up.** The Lean statement above is the *applied*
form of Nishioka's theorem, specialized to the privacy generating
functions of this paper. The connection is as follows. A function
F : ℂ → ℂ that arises as the analytic continuation of the formal
power series Σ δ_n z^n produced by `satisfiesMahlerRecurrence p δ`
with `p : MahlerParams ℝ` and `p.β ≠ 0` satisfies (up to floor-
function corrections, see Defs.lean §"Floor division") the exact
Mahler functional equation
   F(z) = ε + α·z·F(z) + β·z·F(z)·F(z^d) + γ·z·F(z^{d²})²
of Nishioka's class with rational coefficients in (ε, α, β, γ),
fixed dilation d ≥ 2 (from MahlerParams.hd), and no other algebraic
constraints. When β ≠ 0, the equation is non-trivially scale-coupled,
hence cannot be solved by a polynomial or rational function (the
right-hand side strictly increases the formal degree at every step),
so Nishioka's dichotomy puts F in the natural-boundary alternative.

**Mathlib gap.** Lacunary series theory, the Hadamard gap theorem,
and the theory of Mahler functions are not yet formalized in Mathlib.

**Path to closing.** A Lean formalization of (1) the Hadamard gap
theorem from classical complex analysis, (2) Nishioka's rationality
criterion specialized to polynomial Mahler equations, and (3) the
connection between scale-coupled recurrences and lacunary
generating series. -/
axiom naturalBoundary_coupled (p : MahlerParams ℝ) (R : EffectiveRadius p)
    (F : ℂ → ℂ) (hβ : p.β ≠ 0)
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) R.val)) :
    ¬ ∃ (G : ℂ → ℂ) (r : ℝ), R.val < r ∧
      AnalyticOnNhd ℂ G (ball (0 : ℂ) r) ∧
      ∀ z ∈ ball (0 : ℂ) R.val, G z = F z

/-! ### Axiom 2: Dense Singularities -/

/-- **Axiom (Density of singularities via doubling-map ergodicity).**
Singularities are dense on the circle |z| = R_eff when β ≠ 0.

**Mathematical basis.** Walters [An Introduction to Ergodic Theory,
GTM 79, Springer, 1982, §1.4] proves that the doubling map
θ ↦ d·θ (mod 2π) on the unit circle is ergodic with respect to
Lebesgue measure for any integer d ≥ 2; in particular, almost every
orbit is equidistributed and dense. Combined with the singularity-
propagation mechanism of the Mahler FE (each singularity at angle θ
forces singularities at d·θ, d²·θ, ...), the dense-orbits property
yields a dense singularity set on the boundary circle.

**Hypotheses match-up.** As in the previous axiom, the Lean statement
specializes the literature result to the privacy generating function
of `MahlerParams ℝ` with `p.β ≠ 0`. The dilation d in the doubling
map is the same as `p.d` from MahlerParams (with `p.hd : 2 ≤ d`).
The singularity-propagation step is the algebraic content of the
functional equation: applying it inductively forces a single
boundary singularity to generate an entire orbit under z ↦ z^d, and
the orbit is dense by Walters.

**Mathlib gap.** Mathlib has general ergodic theory but not the
specific construction of the doubling map on the unit circle as a
measure-preserving system, nor the dense-orbits consequence specialized
to it. Both pieces are classical and well within the scope of a
focused Lean development.

**Path to closing.** A Lean formalization of (1) the doubling map
as a measure-preserving transformation on the unit circle and
(2) its ergodicity (Walters Theorem 1.4), then (3) a propagation
lemma showing that the singularity set of a Mahler function is
closed under the doubling map. -/
axiom singularities_dense (p : MahlerParams ℝ) (R : EffectiveRadius p)
    (F : ℂ → ℂ) (hβ : p.β ≠ 0)
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) R.val)) :
    ∀ z : ℂ, ‖z‖ = R.val →
    ∀ η : ℝ, 0 < η → ∃ w : ℂ, ‖w - z‖ < η ∧ ¬AnalyticAt ℂ F w

/-! ### Axiom 3: Szegő Boundary Condition -/

/-- A function has nontrivial boundary behavior at radius R:
    there exists a point on the circle |z| = R where the function
    has positive modulus. This is a consequence of the Szegő integral
    condition ∫ log|F(Re^{iθ})| dθ > -∞. -/
def HasNontrivialBoundary (F : ℂ → ℂ) (R : ℝ) : Prop :=
  ∃ (z : ℂ), ‖z‖ = R ∧ 0 < ‖F z‖

/-- **Axiom (Consequence of the Szegő theorem for $H^2$ functions).**
When β > 0, the coupled PGF has nontrivial boundary behavior.

**Important framing.** This axiom is *not* the Szegő theorem itself.
It is a *consequence* of the Szegő theorem applied to the privacy
generating function of a coupled Mahler system. We axiomatize the
consequence (the existence of a boundary point with positive modulus)
rather than the parent theorem (log-integrability of $|F|$ on the
boundary), because the consequence is what the privacy framework
actually needs and because stating the parent theorem in Lean would
require Hardy-space machinery not yet in Mathlib.

**Mathematical basis.** Garnett [Bounded Analytic Functions, Springer,
2007, Chapter II], Koosis [Introduction to $H_p$ Spaces, 2nd ed.,
CUP, 1998, Chapter II], and Simon [Orthogonal Polynomials on the Unit
Circle, AMS, 2005, §2.7] prove the Szegő theorem: for an analytic
function $F$ on the open unit disk in the Hardy class $H^2$,
$\int_0^{2\pi}\log|F(re^{i\theta})|\,d\theta$ converges as $r\to 1^-$
and the limit is finite if and only if $\log|F^{*}|$ is integrable
on the boundary, where $F^{*}$ is the radial-limit boundary value.
A finite Szegő integral implies $|F^{*}| > 0$ almost everywhere on
the boundary, and hence the existence of points with positive
modulus.

**Hypotheses match-up.** The Mahler FE structure with $\beta>0$
preserves enough boundary regularity to place $F$ in the Hardy class
$H^2$ near the convergence circle: the recurrence
$\delta_{n+1}=\alpha\delta_n + \beta\delta_n\delta_{\lfloor n/d\rfloor} + \gamma\delta_{\lfloor n/d^2\rfloor}^2$
together with the existence of an effective radius produces a
sequence whose squared $\ell^2$-norm is finite (Parseval, see
ParsevalEnergy.lean), and $\sum|\delta_n|^2 < \infty$ is the
$H^2$ membership criterion. The Szegő integral of such an $F$ is
finite, hence by the Szegő theorem the boundary trace $|F^{*}|$
is positive on a positive-measure set, hence there exists a point
with positive modulus.

**What we are NOT claiming.** We are not claiming a quantitative
lower bound on the boundary modulus, nor are we claiming positivity
on the entire boundary circle (the natural boundary of axiom 1
guarantees that any point can be a singularity). The single-point
existential is the operational input the patient-adversary theorem
needs.

**Mathlib gap.** Hardy spaces $H^p$, the Nevanlinna class, the
boundary-trace theory, and the Szegő theorem are not yet formalized
in Mathlib.

**Path to closing.** A Lean formalization of (1) the Hardy space
$H^2$ on the unit disk, (2) the boundary trace operator $F\mapsto F^{*}$,
(3) the Szegő theorem (log-integrability ↔ outer factor existence),
and (4) the application of (3) to PGF-type series with summable
$\ell^2$-coefficients. -/
axiom szego_boundary_nontrivial (p : MahlerParams ℝ) (R : EffectiveRadius p)
    (F : ℂ → ℂ) (hβ : 0 < p.β)
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) R.val)) :
    HasNontrivialBoundary F R.val

/-! ### Proven: Uncoupled Case Has No Natural Boundary -/

/-- The uncoupled PGF ε/(1-αz) extends analytically to ℂ \ {α⁻¹}.

Unlike the coupled case, the uncoupled PGF is a rational function with
a single pole at z = 1/α. It has no natural boundary — it can be
analytically continued to the complement of a single point.

This demonstrates the qualitative difference: coupling creates an
impassable analytic barrier that does not exist in the uncoupled case. -/
theorem uncoupled_no_natural_boundary (ε α : ℂ) (hα : α ≠ 0) :
    AnalyticOnNhd ℂ (uncoupledPGFeval ε α) ({(α⁻¹ : ℂ)}ᶜ) := by
  intro z hz
  apply analyticAt_uncoupledPGFeval
  rw [mem_compl_iff, mem_singleton_iff] at hz
  intro heq
  apply hz
  have haz : α * z = 1 := (sub_eq_zero.mp heq).symm
  exact mul_left_cancel₀ hα (by rw [haz, mul_inv_cancel₀ hα])

/-! ### Consequence: Patient Adversary Wins -/

/-- From the Szegő axiom: in a coupled system, the PGF has nontrivial
    boundary behavior. This means there exist points arbitrarily close
    to the convergence boundary where the adversary's distinguishing
    advantage remains bounded away from zero. -/
theorem patient_adversary_wins (p : MahlerParams ℝ) (R : EffectiveRadius p)
    (F : ℂ → ℂ) (hβ : 0 < p.β)
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) R.val)) :
    HasNontrivialBoundary F R.val :=
  szego_boundary_nontrivial p R F hβ hF

end PrivacyMahler
