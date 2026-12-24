# Sixty-Nine Points Force a Convex Heptagon

Lean 4 proof that every set of 69 points in the plane, no three on a line, contains the vertices of a convex heptagon. With the known lower bound, 33 ≤ ES(7) ≤ 69. This is a partial result on Erdős problem 107. The conjectured value is 33.

**Status: preprint, not peer reviewed.** No human expert has reviewed the statement, the definitions or any other part of this work. Please report errors in the issues of this repository.

- Paper: [paper/es7_69.pdf](paper/es7_69.pdf), archived with this repository at [doi:10.5281/zenodo.25603488](https://doi.org/10.5281/zenodo.25603488)
- How to repeat the proof: [REPRODUCE.md](REPRODUCE.md)
- What the records contain: [RECORDS.md](RECORDS.md)
- Origin of the files and credits: [NOTICE.md](NOTICE.md)

## The theorem

```lean
theorem ES7.erdos_szekeres_seven_69N (S : Finset (ℝ × ℝ))
    (size : 69 ≤ S.card)
    (gp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) :
    ∃ T ⊆ S, T.card = 7 ∧
      ConvexIndependent ℝ (fun x : ↥T => (x : ℝ × ℝ))
```

It is in [r24/leanL/Final69N.lean](r24/leanL/Final69N.lean).

## What you have to trust

- The reduction from the plane to 213 propositional formulas is checked by the Lean kernel and uses only `propext`, `Classical.choice` and `Quot.sound`.
- The 213 refutations use `native_decide`. Each one adds an axiom saying that a checker, proved correct in Lean, returned `true` on a certificate. So the Lean compiler and the machine are trusted too.
- The solver and the scripts that prepare the certificates are not trusted.

The proof was compiled on two machines, a Linux computer and a MacBook Pro, with certificates computed on each. Both used the same sources and the same versions of Lean and CaDiCaL, so the repetition does not exclude an error in what they have in common.

## Folders

| Folder | Content |
|---|---|
| `paper/` | The paper, its source and its figure |
| `r24/genG`, `r24/genM`, `r24/genF` | Generators of the formulas and certificate checkers, in Lean |
| `r24/leanG` | At most 23 rejected points, and the bound 71 |
| `r24/leanK` | At most 45 retained points, and the bound 70 |
| `r24/leanL` | At most 44 retained points, and the bound 69 |
| `r24/k45`, `r24/k46` | Two lists of solver answers used by the scripts that check the records |

The names of the folders come from the working repository, so that the 88 source files are byte for byte those that were compiled ([list of hashes](r24/leanL/fuentes_69.sha256)). Comments and messages are in Spanish. A few comments mention working notes (`SAT.md`, `k45/README.md`, `k45/flex.py`) that are not included. The paper contains the arguments.

## Use of AI systems

The arguments, the programs, the Lean code and the text were produced by AI systems, Claude (Anthropic) and Codex (OpenAI), under the direction of the author, Carlos Rey González, who takes responsibility for the content. The paper gives the details. The affiliation in the paper is for identification only and does not imply endorsement by the company.

## Licence

Code: MIT ([LICENSE](LICENSE)), with parts derived from the work of Ali Uyar, also MIT ([LICENSE-Uyar.txt](LICENSE-Uyar.txt)). Paper: CC BY 4.0.

## Citation

C. Rey González, *Sixty-Nine Points Force a Convex Heptagon*, preprint, version 1, 24 December 2026, [doi:10.5281/zenodo.25603488](https://doi.org/10.5281/zenodo.25603488). See also [CITATION.cff](CITATION.cff).
