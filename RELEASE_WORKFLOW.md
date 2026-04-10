# Release workflow: GitHub → Zenodo → AFM

This file is a step-by-step checklist for taking the staged release
in this directory all the way to a Zenodo DOI and an AFM submission.
It is internal documentation, not part of the public release; you can
delete it before pushing if you prefer, or leave it in.

---

## 0. Where you are right now

The directory `three_rings_i_release/` contains a fully staged
release with one git commit:

```
0267a26 Andrew Strelzoff <andrew.strelzoff@gmail.com>
        Initial release: Three Rings I
```

39 files: the Lean library (`PrivacyMahler/`), the build infrastructure
(`lakefile.toml`, `lean-toolchain`, `lake-manifest.json`), the paper
(`paper/main.tex`, `paper/main.pdf`, `paper/refs.bib`), the
reproducibility script (`paper/numerics.py`), and metadata files
(`README.md`, `LICENSE`, `CITATION.cff`, `.zenodo.json`, `.gitignore`).

There is no remote configured. The next steps are: (1) create the
GitHub repo, (2) push, (3) connect to Zenodo, (4) cut a release.

---

## 1. Create the GitHub repository

Go to <https://github.com/new> while logged in as `strelzoff-personal`
and create a repository with:

| field | value |
|---|---|
| Owner | `strelzoff-personal` |
| Name | `three-rings-i` (or `privacy-mahler`, your choice) |
| Description | `Lean 4 formalization of complex-analytic privacy composition (Three Rings I)` |
| Visibility | Public |
| Initialize with README | **No** (we already have one) |
| Initialize with .gitignore | **No** |
| Initialize with license | **No** (we already have Apache 2.0) |

Click **Create repository**. GitHub will show you a page with the
suggested commands; you can ignore those — use the ones below
instead.

---

## 2. Push the local commit (HTTPS + Personal Access Token)

SSH is not set up on this machine, so we use HTTPS with a Personal
Access Token (PAT). One-time PAT setup:

1. Go to <https://github.com/settings/tokens?type=beta> while logged
   in as `strelzoff-personal`.
2. **Generate new token**.
3. Settings:
   - Token name: `three-rings-i push`
   - Expiration: 90 days (or longer)
   - Repository access: "Only select repositories" → pick this repo
     after creating it, or "All repositories" if you'd rather not
     come back
   - Permissions → Repository permissions → **Contents: Read and
     write**
4. **Generate token**.
5. **Copy the token immediately**. It's shown exactly once and
   starts with `github_pat_`.

Now push from this directory:

```bash
cd /home/astrelzoff/projects/2027_2_lean_complex/three_rings_i_release

# Remote should already be set to HTTPS:
git remote -v
# expected:
#   origin  https://github.com/strelzoff-personal/three-rings-i.git ...

# If not, set it:
git remote set-url origin https://github.com/strelzoff-personal/three-rings-i.git

# Push
git push -u origin main
```

When git prompts:
- **Username:** `strelzoff-personal`
- **Password:** paste the PAT (NOT your GitHub account password)

If git doesn't prompt because of a stale credential cache, force
a fresh prompt with:

```bash
git -c credential.helper= push -u origin main
```

After the push succeeds, visit
`https://github.com/strelzoff-personal/three-rings-i` and verify
that the README renders, the file tree shows 40 files, the
"Cite this repository" button (top right) shows the CITATION.cff
data, and the single commit's author is
`Andrew Strelzoff <andrew.strelzoff@gmail.com>`.

---

## 3. Set up Zenodo (one-time)

Zenodo (<https://zenodo.org>) is the standard research-archive that
mints DOIs for software. The standard workflow is:
**create a release on GitHub → Zenodo automatically archives it
and mints a DOI.**

### 3a. Connect Zenodo to GitHub

1. Go to <https://zenodo.org> and click **Log in**.
2. Click **Log in with GitHub** and authorize Zenodo.
3. Once logged in, click your username in the top-right and choose
   **GitHub** from the menu.
4. You'll see a list of your GitHub repositories with toggle switches.
   Find `strelzoff-personal/three-rings-i` and flip the switch
   **ON**.

That's it. From now on, every time you cut a GitHub release on
this repo, Zenodo will automatically archive it and mint a new DOI.

### 3b. (Optional but recommended) Test on the sandbox first

Zenodo has a sandbox at <https://sandbox.zenodo.org> with the same
GitHub-integration flow but throwaway DOIs. If you want to do a
dry run before committing to a real Zenodo DOI:

1. Repeat step 3a on `sandbox.zenodo.org` instead of `zenodo.org`.
2. Cut a test release on GitHub (see step 4 below).
3. Verify the sandbox archive looks right.
4. Delete the sandbox archive.
5. Then turn the GitHub repo's switch ON in the **production**
   Zenodo, and proceed to a real release.

---

## 4. Cut the first release

On GitHub, go to your repo and click **Releases** (right sidebar) →
**Create a new release**.

| field | value |
|---|---|
| Tag | `v0.1.0` |
| Target | `main` |
| Title | `Three Rings I — initial release` |
| Description | (use the template below) |
| Pre-release | unchecked |
| Latest release | checked |

### Suggested release notes

```markdown
Initial public release of the *Three Rings I* paper and its
companion Lean 4 library.

## Contents

- **Lean library** (`PrivacyMahler/`): ~110 theorems across 26
  files, 0 sorry, 3 axioms (all in `NaturalBoundary.lean`,
  documented inline with literature citations)
- **Paper** (`paper/main.tex`, `paper/main.pdf`): 52 pages, 27 KB
  of LaTeX source
- **Reproducibility script** (`paper/numerics.py`): Python
  stdlib only, reproduces every numerical example in the paper

## Build and verify

See the README for full instructions. Quick check:

```bash
grep -rnE '^axiom ' PrivacyMahler/   # exactly 3 lines
grep -rn  'sorry'   PrivacyMahler/   # 0 (the only match is in
                                     # a doc comment of Basic.lean)
```

## Citation

A Zenodo DOI is minted automatically with this release. The DOI
will appear in the README badge and on the Zenodo record page.
```

Click **Publish release**.

Within ~5 minutes, Zenodo will create an archive and mint a DOI.
You can find it at <https://zenodo.org/account/settings/github>
under your repository entry, or by searching for "Three Rings I"
on Zenodo.

### After the DOI is minted

1. Copy the DOI (it looks like `10.5281/zenodo.NNNNNNN`).
2. Edit `.zenodo.json` in the repo and replace `"PLACEHOLDER"` in
   `related_identifiers` with the actual DOI of the *paper* (you
   don't have one yet, so leave this for later — see §5 below).
3. Add a Zenodo DOI badge to the top of the README:
   ```markdown
   [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.NNNNNNN.svg)](https://doi.org/10.5281/zenodo.NNNNNNN)
   ```
4. Commit and push these edits. They will be picked up the next time
   you cut a release.

---

## 5. Submit to Annals of Formalized Mathematics (AFM)

**Verify before doing anything:** AFM is a relatively new journal
(launched 2023) published by EMS Press, focused on Lean/Coq/Isabelle
formalization papers. The official site is
<https://afm.episciences.org/> or
<https://www.ems-press.org/journals/AFM> (the exact URL has shifted;
search "Annals of Formalized Mathematics" if neither resolves).
Confirm the current submission portal and editor list before
preparing your submission. Treat the steps below as a working
template, not a guaranteed-correct procedure.

### 5a. What AFM needs (typical)

Based on AFM's standard requirements:

1. **A LaTeX paper** describing the formalization, theorem
   inventory, and main results. This is `paper/main.tex` /
   `paper/main.pdf`.
2. **A public, reproducible Lean repository** with a stable
   reference (DOI or commit hash). This is your GitHub repo with
   the Zenodo DOI from step 4.
3. **A clear list of axioms** with citations to where each one
   is established in the literature. We have this in
   `PrivacyMahler/NaturalBoundary.lean` and §12 of the paper.
4. **Build instructions and a verification recipe** so reviewers
   can clone, build, and check the artifact. Both are in the
   README.
5. **Author affiliations and contact details.** These are on the
   paper title page.

### 5b. Submission steps

1. Visit the AFM submission portal (verify URL).
2. Create an account if you don't have one.
3. Create a new submission. Fields you'll typically need:
   - **Title** (use the paper title from `main.tex`)
   - **Authors** (Andrew Strelzoff, CRA / GRVTY; Benjamin
     Strelzoff, U. Michigan)
   - **Abstract** (use the abstract from `main.tex`)
   - **Keywords** (use the ones from `CITATION.cff`)
   - **MSC classification** (suggested: 03B35 Mechanization of
     proofs, 60-04 Software for probability theory, 30B10 Power
     series in one complex variable, 11F03 Modular and automorphic
     functions for Mahler-type material)
4. Upload `paper/main.pdf` as the manuscript.
5. In the **Code availability** field, provide:
   - GitHub URL: `https://github.com/strelzoff-personal/three-rings-i`
   - Zenodo DOI: `https://doi.org/10.5281/zenodo.NNNNNNN` (from
     step 4)
   - Specific git commit/tag: `v0.1.0` (the initial release tag)
6. In the **Author comments to editor** field, mention:
   - This is paper I in a planned series of five (II–V cover
     complex systems, NS regularity, design of experiments, and
     transformers)
   - The library has 0 sorry, 3 axioms, all documented in the
     source with literature citations
   - The reproducibility script `numerics.py` runs in <1s with
     stdlib only
7. Suggest reviewers if AFM asks. Plausible candidates:
   - Heather Macbeth (Fordham, Mathlib analytic functions)
   - Floris van Doorn (Bonn, Mathlib measure theory)
   - Sebastien Gouezel (Rennes, Mathlib complex analysis)
   - Adam Topaz (Alberta, formalized algebra)

### 5c. After submission

AFM's review process for formalization papers typically involves:
- A scientific reviewer who checks the mathematical content of
  the paper
- An artifact reviewer who clones the repo and runs `lake build`
  to verify the formalization

Both will check that the axiom list matches the source. Make sure
the Zenodo-archived version, the GitHub `v0.1.0` tag, and the
paper §12 all agree on three axioms (not six, not zero, exactly
three) before you submit.

---

## 6. After acceptance (or after Zenodo, whichever comes first)

Add the canonical paper reference to:
- The README's "Citation" section
- The CITATION.cff `preferred-citation` block (replace the
  "submitted" placeholder with the journal volume/issue/page)
- The .zenodo.json `related_identifiers` block (replace the
  PLACEHOLDER DOI)
- The paper's own bibliography file `paper/refs.bib` (if AFM
  assigns a DOI)

Then cut a `v0.2.0` release with these metadata updates so Zenodo
mints a new DOI version pointing at the same conceptual record.

---

## 7. Quick troubleshooting

**`git push` fails with `Authentication failed`.** Either you
typed your GitHub account password instead of the PAT (use the
PAT — it starts with `github_pat_`), or the PAT doesn't have
`Contents: Read and write` on this repo (regenerate with the
right permission), or git cached the wrong credential earlier
(force a fresh prompt with `git -c credential.helper= push -u origin main`).

**Zenodo doesn't archive the release.** Check that you turned the
toggle ON for this specific repo in your Zenodo GitHub settings.
Toggling ON happens *before* you cut the release, not after. If
you missed it, re-toggle ON, cut a `v0.1.1` release.

**The README's Citation badge is broken before you have a DOI.**
That's normal. The DOI badge is added *after* the Zenodo archive
mints the DOI. Until then, leave the README's "Citation" section
saying "see the release page for the DOI badge."

**Reviewer can't reproduce the build.** Have them run `elan
self-update` first; some Lean toolchain transitions require a
recent `elan`. If that doesn't fix it, the most likely cause is
an outdated Mathlib cache; `lake exe cache get --force` should
fix it.

---

## 8. What you should NOT do

- **Don't push the working tree** at
  `/home/astrelzoff/projects/2027_2_lean_complex/`. That has the
  old `github_release/` and other clutter. Push only this staged
  directory.
- **Don't commit the `.lake/` directory.** The `.gitignore`
  excludes it, but if you add files manually, double-check.
- **Don't force-push the main branch** once it's on GitHub and
  Zenodo has archived a release. New releases should be new
  commits and new tags.
- **Don't put the AFM submission in a private repo.** AFM needs
  to verify the artifact, and the reviewer needs to clone it.
