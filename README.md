# Averaged extensions of Golomb's triangular recursion

[![DOI](https://zenodo.org/badge/1517627203.svg)](https://doi.org/10.5281/zenodo.25792330)

[![Check proofs](https://github.com/JoYfanCode/golomb-triangular-recursion/actions/workflows/lean.yml/badge.svg)](https://github.com/JoYfanCode/golomb-triangular-recursion/actions/workflows/lean.yml)

**Semen Melnikov** ([@JoYfanCode](https://github.com/JoYfanCode)), project organizer

Research software and four notes, version 1.0.1, 30 December 2026

How does a sequence change if its own recent values tell it how far to look back? Start with $m$ ones. At step $n>m$, use the previous $m$ entries as delays. For the arithmetic mean the rule is

$$
a_n=1+\left\lfloor\frac{1+\delta}{m}\sum_{j=1}^m a_{n-a_{n-j}}\right\rfloor.
$$

Every address must lie between $1$ and $n-1$. At $\delta=0$, after the initial ones, the unaltered sequence has two copies of 2, three copies of 3, and so on. The notes ask how this pattern changes when we adjust the multiplier, replace the mean, or change one term.

## Results and scope

| Read the note | Main result | Lean sources |
| --- | --- | --- |
| [The crossover in averaged triangular recursions](paper/Crossover.pdf) | For small positive $\delta$, we obtain a limiting profile on the scale $n\asymp\delta^{-2}$, a logarithmic correction in a growing window, and a lower bound of order $\delta^{-4}\log(1/\delta)$ on the length of the valid orbit. | [Cross](Cross), [Limit](Limit) |
| [Exact rows beyond the triangular regime](paper/After.pdf) | We describe the individual terms between the first two rounding thresholds for $m\ge 2$. With three inputs, the fraction of strict decreases in this interval tends to $4/27$. | [After](After), [proportion](Limit/Proportion.lean) |
| [Block laws and oscillations in critical triangular recursions](paper/Boundary.pdf) | At the critical multiplier, the lower and upper limits of $a_n/\sqrt{n}$ have product 2 for an internal rule. A fixed rule with 178 inputs separates the odd and even subsequences. Additional monotonicity gives a block test. | [Boundary](Boundary), [separation](Boundary/SignalTail.lean) |
| [Exact frequencies after one error in averaged Golomb recursions](paper/Pulse.pdf) | For $m\ge 2$, a single change of $+1$ or $-1$ in row $H\ge 2m+4$ leaves exactly $k$ copies of every $k\ge H+m$. This threshold is sharp. A one-input example has persistent excess counts. | [UnitCase](UnitCase), [Pulse](Pulse) |

These are specific results related to questions 3, 4 and 5 in [Section 6 of Marco Mantovanelli's paper](https://arxiv.org/abs/2605.11250v2). **Global existence for [OEIS A403125](https://oeis.org/A403125) at the fixed multiplier 1.25 remains unresolved here.** The same applies to general initial conditions and arbitrary repeated perturbations.

### Prior work and review

Mantovanelli's [exact-arithmetic experiments, version 1.1.0](https://doi.org/10.5281/zenodo.24544092), already include formulas and tests for several related cases. See the discussions of the one-input chain, order statistics and monotone rules in the notes. The one-input perturbation results should also be compared with the work of [Sunohara and Tanny](https://doi.org/10.1080/10236198.2018.1471471) and [Sunohara, Tanny and Verberne](https://doi.org/10.1080/10236198.2019.1582648).

The notes have not been peer reviewed. We make no priority claim. Each note identifies the formal results and the additional mathematical arguments in the text. Lean checks the encoded statements. The interpretation of the model, the exposition and possible overlap with earlier work require independent review. Please send corrections and references via [Issues](https://github.com/JoYfanCode/golomb-triangular-recursion/issues).

## Reproduce the proofs

Use Python 3.10 or later and Lean 4.19.0. With [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root. The first check needs only Lean and Python.

```sh
elan toolchain install leanprover/lean4:v4.19.0
python3 verify.py core
```

This checks 66 modules. For all 110 modules, use a separate Mathlib checkout. The following commands use Bash and fetch only the cache needed for the listed imports.

```bash
git clone --branch v4.19.0 --depth 1 https://github.com/leanprover-community/mathlib4.git ../mathlib
mapfile -t imports < <(awk '/^import Mathlib[.]/ {print $2}' Limit/*.lean | sort -u)
(cd ../mathlib && lake exe cache get "${imports[@]}")
python3 verify.py all --mathlib ../mathlib
```

The verifier checks Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`, checks each source against [its digest](evidence/lean-inputs.sha256) after line ending normalization, and compiles in a fresh directory. It rejects warnings, sorry diagnostics and unexpected axioms in the printed reports. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. The [local transcript](evidence/verify-all.txt) combines two overlapping runs covering 96 and 28 modules, with 110 distinct modules in total. [GitHub Actions](.github/workflows/lean.yml) runs the full group in one build.

## Numerical checks and figures

Run the following from the repository root with Python assertions enabled. These finite checks are independent of the formal proofs.

```sh
python3 numeric/crossover.py > cross.csv
diff -u evidence/cross.csv cross.csv
python3 numeric/post.py --full
python3 numeric/signals.py
python3 numeric/unit.py
```

The scripts respectively reproduce the scaling table, check the exact row formulas, compare the oscillation certificate with the Lean source, and check single errors of both signs. The last script should match [this output](evidence/unit-check.txt).

The [paper directory](paper) contains the LaTeX sources and generated figures. Run `python3 paper/generate.py` and `python3 paper/plot.py` to recreate the figure inputs. From that directory, compile each main source twice with pdfLaTeX and TikZ, or use `latexmk -pdf Crossover.tex After.tex Boundary.tex Pulse.tex`.

## Contributions and citation

Semen Melnikov organized the project, directed the investigation, suggested comparing related recursions and requested formal verification and publication. OpenAI Codex agents developed the mathematical arguments, wrote the Lean proofs and numerical code, drafted the research notes and ran the checks. The agents shared intermediate results. Their checks do not constitute independent peer review.

Cite as Semen Melnikov (project organizer), *Averaged extensions of Golomb's triangular recursion*, research software and notes, version 1.0.1, 2026. See [CITATION.cff](CITATION.cff) for citation metadata and [SHA256SUMS](SHA256SUMS) for file digests.

Cite v1.0.1 using [10.5281/zenodo.25792331](https://doi.org/10.5281/zenodo.25792331). The [project DOI](https://doi.org/10.5281/zenodo.25792330) resolves to the latest archived version.

## Licenses

Copyright (c) 2026 Semen Melnikov, where applicable.

- The Lean and Python code, scripts and build configuration are covered by the [MIT License](LICENSE).
- The research notes, figures, documentation and any accompanying LaTeX sources are covered by [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) ([license text](LICENSES/CC-BY-4.0.txt)). Please credit Semen Melnikov as project organizer, link to this repository and the license, and indicate any changes.
- These terms apply to the project's own materials. Third-party works retain their respective licenses.

The software version 1.0.1 adds licenses and updates the citation metadata and checksums. The proofs and PDF files are byte-for-byte identical to those in [version 1.0.0](https://github.com/JoYfanCode/golomb-triangular-recursion/releases/tag/v1.0.0). The four papers retain their original manuscript version 1.0.0.
