# Three Rings I — Privacy Composition via Mahler, Jensen, and Szegő (Lean 4)

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](https://www.apache.org/licenses/LICENSE-2.0)
<!-- Zenodo DOI badge will be added after the first tagged release -->

**Repository:** <https://github.com/strelzoff-personal/three-rings-i>

Companion code for the paper

> A. Strelzoff and B. Strelzoff,
> **"Three Rings I: A Non-Combinatorial Approach to Privacy Evaluation
> via Mahler, Jensen, and Szegő Conditions, Formalized in Lean 4"**,
> 2026.

This repository contains:

- **`PrivacyMahler/`** — the Lean 4 + Mathlib formalization
  (~110 theorems, 26 files, 0 `sorry`, 3 axioms encoding classical
  literature results)
- **`paper/main.tex`** + **`paper/refs.bib`** — the LaTeX source
  of the paper
- **`paper/main.pdf`** — the compiled PDF (52 pages)
- **`paper/numerics.py`** — the numerical reproducibility script

## Quick start

### 1. Run the numerical reproducibility script

```bash
python3 paper/numerics.py
```

No third-party dependencies. Reproduces every numerical example in
the paper (Jensen classification, network scaling, stitching attack,
Parseval criticality, random routing, privacy horizon collapse) in
under one second.

### 2. Build the Lean library

You will need [`elan`](https://github.com/leanprover/elan) to manage
the Lean toolchain. The exact toolchain is pinned in `lean-toolchain`
(Lean 4 v4.29.0-rc1) and the Mathlib version is pinned in
`lake-manifest.json` (revision `570ff68`).

```bash
# Install elan if you don't have it:
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh

# Clone and build:
git clone https://github.com/strelzoff-personal/three-rings-i.git
cd three-rings-i
lake exe cache get        # downloads the precompiled Mathlib cache
lake build PrivacyMahler  # builds the entire library (~35s once cached)
```

A successful build prints `Build completed successfully`. The
library has zero `sorry` and exactly three axioms; you can verify
both with:

```bash
grep -rnE '^axiom '  PrivacyMahler/   # exactly 3 lines
grep -rn  'sorry'    PrivacyMahler/   # 0 lines
```

### 3. Build the paper

If you want to rebuild the PDF from source, the easiest path is
[`tectonic`](https://tectonic-typesetting.github.io/), which is a
self-contained LaTeX engine that downloads packages on demand:

```bash
cd paper
tectonic main.tex
```

A pre-built PDF is included as `paper/main.pdf`.

## Library structure

The Lean library is organized in four tiers of increasing depth:

| Tier | File | Content |
|---|---|---|
| 1 (core) | `Defs.lean` | `MahlerParams`, recurrence, dilation operator |
| | `GeometricDecay.lean` | Uncoupled solution `δ_n = ε·α^n` |
| | `PGF.lean` | Power series, coefficient ratio |
| 2 (analytic) | `Convergence.lean` | Summability of `Σε·α^n` |
| | `ParsevalEnergy.lean` | L² accounting, Parseval criticality limit |
| | `JensenCriterion.lean` | `SecurityClass`, `jensenValue` |
| | `Composition.lean` | Basic `kε` bound, convolution coefficient |
| 3 (complex) | `AnalyticBridge.lean` | `uncoupledPGFeval`, analyticity |
| | `CoupledPGF.lean` | `mahlerOperator`, FE |
| | `EffectiveRadius.lean` | `EffectiveRadius` structure, constructive existence |
| | `NaturalBoundary.lean` | The 3 axioms; `patient_adversary_wins` |
| | `JensenFormula.lean` | `jensen_formula_PGF` (the publishable highlight) |
| | `Monotonicity.lean` | `effectiveRadius_anti_beta` |
| 4 (applied) | `TestSystem.lean` | `SystemSigma`, reference parameters |
| | `NetworkScaling.lean` | Quadratic `N(N-1)/2` coupling growth |
| | `StitchingAttack.lean` | `multiStitchRadius`, decay theorems |
| | `CombinedAttack.lean` | `decades_to_months` |
| | `DesignSpace.lean` | `PrivacyTarget`, `designFeasible` |
| | `IntervalArithmetic.lean` | Interval arithmetic for parameter uncertainty |
| | `MahlerReducibility.lean` | `encloses`, `adequate`, `Scope` |
| | `AR1Proxy.lean` | AR(1) reducibility validation |
| | `BatchedReducibility.lean` | Fixed-delay batched reducibility |
| | `RandomRoutingReducibility.lean` | Random routing reducibility |
| | `DiskAutomorphism.lean` | Möbius `T_a`, non-commutativity with dilation |
| | `TwistDefense.lean` | `twistedPGF`, defender recovery |

## The three axioms

All three live in `PrivacyMahler/NaturalBoundary.lean`. Each is
documented in the source file with (i) the precise theorem statement
from the literature, (ii) a hypotheses match-up showing how the Lean
signature instantiates the literature theorem, (iii) the Mathlib gap
that prevents an immediate proof, and (iv) the path to closing it.

1. **`naturalBoundary_coupled`** — Mahler–Nishioka rationality
   dichotomy. Reference: Nishioka, *Mahler Functions and
   Transcendence*, Lecture Notes in Mathematics 1631, Springer, 1996.

2. **`singularities_dense`** — Density of singularities via
   ergodicity of the doubling map. Reference: Walters, *An
   Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79,
   Springer, 1982, §1.4.

3. **`szego_boundary_nontrivial`** — Consequence (not the theorem
   itself) of the Szegő H² boundary-trace existence theorem.
   References: Garnett, *Bounded Analytic Functions*, Springer, 2007,
   Chapter II; Koosis, *Introduction to H_p Spaces*, 2nd ed., CUP,
   1998, Chapter II; Simon, *Orthogonal Polynomials on the Unit
   Circle, Part 1*, AMS, 2005, §2.7.

Three earlier axioms (`effectiveRadius_exists`, `diskAut_inv_left`,
and `twist_privacy_amplification`) have been replaced with
constructive Lean theorems in this version.

## Citation

If you use this library or the paper, please cite both the paper
and this software repository. A `CITATION.cff` file is provided at
the repository root for GitHub's "Cite this repository" feature.

A persistent DOI for this release is available via Zenodo (see the
release page on GitHub for the DOI badge).

## License

Apache License 2.0. See `LICENSE`.

## Authors

- **Andrew Strelzoff** — Charles River Analytics (a GRVTY company),
  Cambridge, MA
- **Benjamin Strelzoff** — University of Michigan, Ann Arbor, MI

## Acknowledgements

We thank the Lean community for the Mathlib infrastructure and
especially the contributors to
`Mathlib.Analysis.Complex.JensenFormula`, whose recent work made
the central technical theorem of this paper possible.
