import PrivacyMahler.Defs
import PrivacyMahler.GeometricDecay
import PrivacyMahler.PGF
import PrivacyMahler.Convergence
import PrivacyMahler.ParsevalEnergy
import PrivacyMahler.JensenCriterion
import PrivacyMahler.Composition
import PrivacyMahler.AnalyticBridge
import PrivacyMahler.CoupledPGF
import PrivacyMahler.EffectiveRadius
import PrivacyMahler.NaturalBoundary
import PrivacyMahler.JensenFormula
import PrivacyMahler.Monotonicity
import PrivacyMahler.TestSystem
import PrivacyMahler.NetworkScaling
import PrivacyMahler.StitchingAttack
import PrivacyMahler.CombinedAttack
import PrivacyMahler.DesignSpace
import PrivacyMahler.IntervalArithmetic
import PrivacyMahler.MahlerReducibility
import PrivacyMahler.AR1Proxy
import PrivacyMahler.BatchedReducibility
import PrivacyMahler.RandomRoutingReducibility
import PrivacyMahler.DiskAutomorphism
import PrivacyMahler.TwistDefense

/-!
# PrivacyMahler: Complex-Analytic Privacy Composition in Lean 4

This library formalizes the complex-analytic framework for privacy
composition analysis developed in "Privacy Composition Is Not
Sequential Composition."

## Module Structure

### Tier 1 — Core Definitions and Uncoupled Case
* `Defs` — Core definitions: MahlerParams, recurrence, dilation operator
* `GeometricDecay` — Uncoupled case: geometric sequence solution
* `PGF` — Power series representation and coefficient analysis

### Tier 2 — Analytic Results
* `Convergence` — Formal-to-analytic bridge: summability, HasSum, tsum, decay
* `ParsevalEnergy` — L² energy accounting: Parseval series and closed form
* `JensenCriterion` — Security classification by Jensen value sign
* `Composition` — k-fold composition bounds and convolution structure

### Tier 3 — Complex-Analytic Extensions and Monotonicity

#### Part A: Fully Proven (~14 theorems, 1 existence axiom)
* `AnalyticBridge` — Formal PS → analytic ℂ function: uncoupledPGFeval,
  complex geometric series, analyticity, nonvanishing
* `CoupledPGF` — Mahler functional equation: operator, uncoupled satisfaction,
  coefficient determination
* `EffectiveRadius` — R_eff ≤ 1/α with equality iff β = 0, privacy cost

#### Part B: Axiomatized Deep Results (~5 theorems, 3 axioms)
* `NaturalBoundary` — Natural boundary (Nishioka), dense singularities
  (ergodic theory), Szegő condition (Hardy spaces). Uncoupled case proven
  to have no natural boundary.
* `JensenFormula` — Mathlib's Jensen formula applied to PGF: circle average
  of log‖F‖ = log‖ε‖, connection to Tier 2 Jensen value, security criterion

#### Part C: Applied Results (4 theorems, 0 axioms)
* `Monotonicity` — More coupling → less privacy: anti-monotonicity of R_eff
  in β, coupling reduces privacy, Parseval energy increases with coupling

### Tier 4 — "Privacy Composition Is Not Sequential Composition"

#### Test System and Attacks
* `TestSystem` — System Σ: parametric multi-node settlement system,
  conversion to MahlerParams, reference configuration, security/coupling proofs
* `NetworkScaling` — Quadratic coupling growth N(N-1)/2, monotonicity in N,
  network expansion degrades privacy
* `StitchingAttack` — Translation attack on PGF, residual radius, multi-stitch
  cascade, geometric convergence to zero, enrichment amplification
* `CombinedAttack` — Combined attack composition, superlinear privacy collapse,
  decades-to-months demonstration

#### Design Space and Interval Arithmetic
* `DesignSpace` — From analysis to design: privacy targets, feasibility,
  design tradeoffs, maximum network size, stitch resistance constraints
* `IntervalArithmetic` — Ball-enclosed analysis under parameter uncertainty,
  interval add/mul/inv with containment proofs, enclosed effective radius

#### Reducibility
* `MahlerReducibility` — Expanding scope beyond strict Mahler: advantage
  sequences, enclosure, adequacy, reducibility, self-diagnosing scope
* `AR1Proxy` — AR(1) as simplest reducible example, zero-width intervals,
  validates the reducibility pipeline

#### Twist Defense
* `DiskAutomorphism` — Möbius disk automorphisms T_a, inversion, analyticity,
  non-commutativity with dilation (key: T_a(z^d) ≠ (T_a(z))^d)
* `TwistDefense` — Breaking translation invariance: twisted PGF, defender
  recovery, analyticity preservation, stitching scrambling, privacy
  amplification axiom

## Overview

The framework encodes a privacy protocol's advantage sequence {δ_n}
as a formal power series F(z) = Σ δ_n z^n, whose analytic structure
(singularities, convergence radius, angular behavior) reveals privacy
properties invisible to standard real-variable methods.

Tier 1 establishes the uncoupled case (β = γ = 0), recovering standard
sequential composition as the geometric series ε/(1-αz).

Tier 2 extends this with convergence theory, Parseval energy accounting,
Jensen-based security classification, and k-fold composition bounds.

Tier 3 bridges formal power series to complex analysis, introduces the
coupled functional equation, applies Mathlib's Jensen formula, and proves
the key monotonicity result: more coupling → less privacy.

Tier 4 applies the framework to a realistic test system (System Σ),
demonstrates three attack categories (network scaling, stitching,
combined), pivots from analysis to design, introduces interval arithmetic
for uncertain parameters, expands scope via Mahler reducibility, and
presents the twist defense that breaks translation invariance.

## Summary Statistics

| Tier | Files | Theorems | Axioms | gaps |
|------|-------|----------|--------|------|
| 1    | 3     | ~8       | 0      | 0    |
| 2    | 4     | ~18      | 0      | 0    |
| 3    | 6     | ~24      | 3      | 0    |
| 4    | 13    | ~60      | 0      | 0    |
| Total| 26    | ~110     | 3      | 0    |

The three remaining axioms are all in `NaturalBoundary.lean` and
encode classical results: the Mahler-Nishioka rationality dichotomy,
the doubling-map ergodicity, and the Szego H^2 boundary-trace
existence theorem.
-/
