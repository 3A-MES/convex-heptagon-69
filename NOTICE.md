# Origin of the files and credits

This work extends the Lean project of **Ali Uyar**, *Seventy-Two Points Force a Convex Heptagon* ([doi:10.5281/zenodo.25128413](https://doi.org/10.5281/zenodo.25128413)), from [aliuyar1234/verified-math-bounds](https://github.com/aliuyar1234/verified-math-bounds), commit `446dcfe64dc98fa6cf2015844a116bbc12b0162e`, folder `183-erdos-szekeres-es7`. His licence is reproduced in [LICENSE-Uyar.txt](LICENSE-Uyar.txt). His Lean project is not copied here. The scripts run inside a checkout of it.

| Files | Origin |
|---|---|
| `r24/r2_rejected.py`, `r24/r2_sources.py` | Copied from Uyar's project without changes |
| `r24/uno_r24.py` | Loads Uyar's generator `contacts` and extends one block of points |
| `r24/genG/GenG.lean` | Translation to Lean of that generator, with the same extension |
| `r24/genM/GenM.lean`, `r24/genM/GenA.lean` | Translations to Lean of Uyar's families `balance` and `arms`, with one variant of our own |
| `r24/genF/`, `r24/genM/GenD.lean` | New families of formulas that follow the same encodings |
| `r24/leanG/ES7/`, `r24/leanK/ES7/`, `r24/leanL/ES7/` | New modules. Several adapt proofs of Uyar, mainly those that link the geometry to the formulas |
| Everything else | New in this work |

Uyar builds on **M. Schroeder**, *Erdős–Szekeres: upper bounds for convex heptagons and octagons* ([doi:10.5281/zenodo.22842891](https://doi.org/10.5281/zenodo.22842891)), and on earlier work of Norin and Yuditsky and of Tóth and Valtr. No file of theirs is included. The paper has the full references.

External programs used and not included: Lean 4 and Mathlib, CaDiCaL and `cake_lpr`.
