# Deciding Whether a Lattice-Convex Set Has Finitely Many Observers

Jae-Hwa Hong · Independent Researcher, Republic of Korea  
[ORCID 0009-0000-2426-2695](https://orcid.org/0009-0000-2426-2695) · entarohong@gmail.com

[Preprint v2 on Zenodo](https://doi.org/10.5281/zenodo.25691833) · [All versions](https://doi.org/10.5281/zenodo.25690916)

This archive accompanies the paper answering [Question 22, p. 1189](https://pure.tue.nl/ws/portalfiles/portal/277790121/s10107_021_01754_8.pdf#page=18) of Averkov, Hojny, and Schymura, *Mathematical Programming* 197 (2023). The number refers to the published article. The input is a finite set of integer vectors in its given ambient lattice. No assumption on the dimension of its affine span is needed.

The algorithm decides whether the observer set is finite. It returns the full set in the finite case and a starting point and nonzero direction for an arithmetic ray in the infinite case. The paper makes no claim about the general computability of rational relaxation complexity in Question 21.

## Check the main result

Use a fresh extraction, a short path on Windows, Git and [Elan](https://github.com/leanprover/elan). Open a terminal in the directory with `lakefile.toml`. With Python 3.10 or later, run

```text
python -B reproduce.py
lake env lean -DwarningAsError=true Examples.lean
```

The first command checks the source inventory, requests the Mathlib cache for the 24 direct imports and their dependencies, and runs `lake build`. Once dependencies have been fetched, `python -B reproduce.py --cached` repeats the checks and build. The second command runs five small examples. Expect `[true, true, true, true, true]`. The examples are separate from the proof.

To build without Python, run `lake exe cache get` and then `lake build`. This can download a larger cache. Both routes require network access for missing dependencies. When using Git, retain the included .gitattributes file so that line endings match the checksums. Keep [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json) in place. They pin Lean 4.35.0, [Mathlib v4.35.0](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and eight other packages.

The default target [ScopeCheck.lean](ScopeCheck.lean) imports [PaperStatements.lean](PaperStatements.lean), which imports [AHS_Q22_Complete.lean](AHS_Q22_Complete.lean). The build checks all three files. The last theorem is `PublishedScope.question22`. In every fixed dimension at least four, a valid input is accepted and the two Boolean answers characterize finiteness and infinitude. The more general results hold in every positive dimension.

On this branch every Lean file uses Lean's module system (`module`, `public import` and `@[expose] public section`), as the Palomar registry requires. The proof libraries are built with warnings treated as errors.

## Palomar registry submission

This branch, `palomar-submission`, prepares the repository for the [Palomar registry](https://palomar-registry.org/). The `main` branch stays the snapshot of Zenodo version 2 ([doi:10.5281/zenodo.25691833](https://doi.org/10.5281/zenodo.25691833)).

- [Challenge.lean](Challenge.lean) is the statement surface. It imports only Mathlib, copies verbatim every definition that the statements use, including the algorithm `run`, `rayDecision` and the procedures they call, and closes each compared theorem with `sorry`.
- [PaperStatements.lean](PaperStatements.lean) is the Solution. [comparator.json](comparator.json) lists ten compared theorems: `PaperCheck.lc_iff`, `paper11`, `paper12`, `paper13`, `question22` and `paper51`, and the four theorems that the definitions of the algorithm use as termination or input-check proofs (`AHSQ22.Effective.Digits.stable`, `convexCheck_iff`, `rayStops` and `stage_stops`). Comparator requires every other definition reached from the statements to be identical in both modules.
- [formalization.yaml](formalization.yaml) records provenance, scope, AI involvement and review status.

Differences from `main`: every Lean file received the module header and `public import` lines, with proof bodies unchanged; [Examples.lean](Examples.lean) also uses `meta import` so that its `#eval` can run; [lakefile.toml](lakefile.toml) adds the libraries `Challenge`, `Examples` and `Q22Sources` (the modules under `lean/`). The records under `verification/`, `SHA256SUMS.txt`, `check_package.py` and `assemble.py` describe the Zenodo snapshot on `main` and are left unchanged, so their digests of the Lean files do not match this branch.

To repeat the mechanical check on Linux with [bubblewrap](https://github.com/containers/bubblewrap) installed, run `lake exe cache get`, `lake build` and then `lake comparator`, adding the toolchain's `nanoda_bin` and `con-ron` as external kernels in a copy of `comparator.json`, as the Palomar template's `scripts/verify-comparator.sh` does.

## Where to read the proof

The [paper](Paper_AHS_Q22_Decidability_Observers_AllDims.tex) includes all four figures. Section 6 explains the executable procedure. For a short account of its termination, see [ALGORITHM.md](ALGORITHM.md).

[PaperStatements.lean](PaperStatements.lean) embeds integer points in real space and uses Mathlib's `convexHull ℝ`. Its first two lemmas identify the lattice-convexity predicate and the entire observer set with those used by the algorithm. The comparison in [ScopeCheck.lean](ScopeCheck.lean) uses union with a singleton. It keeps the ambient dimension fixed throughout.

| Result | Statement in ordinary lattice notation | Main proof |
| --- | --- | --- |
| Theorem 1.1. An infinite observer set contains an arithmetic line | [paper11](PaperStatements.lean#L55) | [ahs_q22_theorem_1_1](AHS_Q22_Complete.lean#L5729) |
| Theorem 1.2. A proposed ray can be tested | [paper12](PaperStatements.lean#L64) | [rayDecision_iff](AHS_Q22_Complete.lean#L7471) |
| Theorem 1.3. Termination and both witnesses | [paper13](PaperStatements.lean#L71) | [stage_stops](AHS_Q22_Complete.lean#L7542) and [ahs_q22_all_dims](AHS_Q22_Complete.lean#L7629) |
| Input validation and decision | [question22](PaperStatements.lean#L94) | [run_spec](AHS_Q22_Complete.lean#L7605) |
| Proposition 5.1. The 15-point example of width two | [paper51](PaperStatements.lean#L223) and [specified_line](PaperStatements.lean#L111) | [width_twoDelta4](AHS_Q22_Complete.lean#L7674) and [example_4d](AHS_Q22_Complete.lean#L7697) |

The geometric proof exhibits a line indexed by all integers. The executable search returns a ray indexed by nonnegative integers. The guarantee for the example is a proof about the output. The examples do not run the full search on the 15-point input.

## Using the algorithm

Import `AHS_Q22_Complete` and call `AHSQ22.Effective.run` on a finite set of integer vectors. A caller supplies no convexity proof. For example, in a separate Lean file in the project directory, use

```lean
import AHS_Q22_Complete
open AHSQ22 AHSQ22.Effective

def pt (z : ℤ) : IntPt 1 := fun _ => z

#eval match run ({pt 0} : Finset (IntPt 1)) with
  | some (.inl O) => decide (O = {pt (-1), pt 1})
  | _ => false
```

| Output | Meaning |
| --- | --- |
| `none` | The input fails the lattice-convexity check. |
| `some (.inl O)` | The observers are exactly the elements of the finite set `O`. |
| `some (.inr (p, v))` | The direction is nonzero and every `p + k v` for a natural number `k` is an observer. |

In [PaperStatements.lean](PaperStatements.lean#L92), `PaperCheck.answer` maps these outputs to `none`, `some true` and `some false`, respectively. The executable search is designed for a proof of decidability. No practical running-time bound is claimed.

## Source layout and mathematical details

The [combined module](AHS_Q22_Complete.lean) and the 19 files under [lean/](lean/) contain identical proof bodies. The first 18 modules prove the geometric results. The last module supplies the executable algorithm, its correctness proof and the width calculation. Import the combined version or the modular version separately because they define the same names. To reproduce the combined source, run `python -B assemble.py lean ../assembled` with a fresh output directory.

The modules with names beginning `Q22F_` handle slices and a minimal rational subspace, `Q22K_` develops flatness, and `Q22H_` connects the geometric certificates to the ray and line statements. The conditional lemma `ahs_q22_theorem_A` is an intermediate result. The full theorem [ahs_q22_theorem_1_1](AHS_Q22_Complete.lean#L5729) needs neither a decomposition nor an input flatness bound. Some proof comments use local numbering. Consult [the declaration map](verification/manuscript.json) for the correspondence to the paper.

At a given index, [rayStop](AHS_Q22_Complete.lean#L7454) tests for a counterexample or a valid denominator. Both tests can fail at that index. The theorem `rayStops` ensures that some index passes. The equivalence [ticket_exact](AHS_Q22_Complete.lean#L7443) connects existence of a positive denominator certificate to observer membership at every index.

## Further checks

```text
python -B check_package.py
python -B verify_ahs_q22_independent.py
python -B check_hulls.py
```

The first command checks the hashes, reconstructs the combined proof and validates saved records. In the full archive it also checks the PDF and outer inventory. Run this command before adding source files to the distribution directory. It does not rerun Lean. The other commands check 11 proposed rays on eight sets by exact rational arithmetic and independently enumerate lattice points in selected hulls using determinants. All three scripts use the Python standard library. Finite samples alone cannot verify an infinite ray.

### Kernel replay and external checking

For an optional extended check, use the six executables `lean`, `leanchecker`, `leanexport`, `nanoda_bin`, `con-leche` and `con-ron` in one binary directory. Their reference hashes appear in [the core receipt](verification/receipt.json). They are not included in this archive. The ordinary Lake build requires no external checker.

Supply a UTF-8 file containing a single line of absolute paths to the compiled Mathlib and dependency libraries. Use a colon as separator on Unix and a semicolon on Windows. Include the library containing the `Mathlib/` directory. To use the environment instead, omit `--lean-path-file` and set `LEAN_PATH`. Replace the example paths below. All three output directories must be new and outside the sources.

```text
python -B verify.py --bin /path/to/bin --lean-path-file /path/to/paths.txt --out /path/to/core
python -B inspect_export.py /path/to/core/AHS_Q22_Complete.export /path/to/core/export-audit.json
python -B check_statements.py --bin /path/to/bin --lean-path-file /path/to/paths.txt --core /path/to/core --out /path/to/statements
python -B check_scope.py --bin /path/to/bin --lean-path-file /path/to/paths.txt --statements /path/to/statements --out /path/to/scope
```

The first command combines all 19 modules, compiles with warnings treated as errors, replays the proof with the Lean kernel and checks the selected declarations and their dependencies with all three external checkers. The second reads the exported declaration names, types, values and axioms. The final two commands repeat these checks for the comparison files. Each stage records a successful result with `verified` set to `true` in its own `receipt.json`.

| Check | Combined proof | Paper statements | Published question |
| --- | ---: | ---: | ---: |
| Selected declarations | 52 | 9 | 2 |
| Lean and kernel replay | Passed | Passed | Passed |
| `nanoda_bin` | Accepted | Accepted | Accepted |
| Declarations accepted by each of `con-leche` and `con-ron` in verified mode | 38,454 | 38,410 | 38,301 |

Each column includes dependencies shared with other columns. The counts must not be added. Each axiom report uses a subset of `propext`, `Classical.choice` and `Quot.sound`. Lean and its replay tool share the Lean kernel. See the [build record](verification/reproduction.json), [paper statement receipt](verification/statements.json), [scope checks](verification/scope.json) and [transcripts](verification/transcripts.json). Binary hashes can vary by platform or build route.

## Typesetting

The manuscript uses pdfLaTeX and TikZ. Run the following command three times in a fresh directory containing the source file. The distributed PDF was built with pdfTeX 1.40.28 (TeX Live 2025/Debian), `SOURCE_DATE_EPOCH=1798329600` and `FORCE_SOURCE_DATE=1`. Passes two and three were byte-identical. The optional EPS converter is unused. All figures are drawn in TikZ.

```text
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error Paper_AHS_Q22_Decidability_Observers_AllDims.tex
```

## Acknowledgments

Anthropic Claude, Google Gemini and OpenAI Codex assisted with the research, software, verification and exposition. The paper describes their roles. The author is responsible for the work. The formal checks cover the stated Lean declarations and their dependencies. They do not review the bibliography or every sentence of the paper.
