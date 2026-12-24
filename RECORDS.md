# Records of the runs

The records are the output of the scripts. Names of machines and local paths have been replaced, and nothing else has been changed. In the file names, `linux` is the Linux computer, `pro` the MacBook Pro, `air` or `macbook-air` a MacBook Air used only for the bound 71 and for solver answers, and `nube` a cloud container.

| Files | Content |
|---|---|
| `certificados_*` | One line per formula: size, SHA-256 of the formula, solver time, SHA-256 of the certificate |
| `casos_*`, `kcert_*`, `lcert_*` | One line per formula inside Lean, with its axioms |
| `salida_*` | Output of the scripts |
| `formulas_71N.txt`, `formulas_69N_pro.txt` | The formula of every native evaluation, as printed by Lean |
| `r24/cert_uno_air.jsonl` | Checks with `cake_lpr` |

These commands check them. They repeat no computation.

```sh
cd r24/leanL
python3 comprobar_registros_69.py linux
python3 comprobar_registros_69.py pro
python3 comprobar_registros_71_70.py pro
python3 manifiesto_69.py --lista formulas_69N_pro.txt --equipo pro
```

The first three must end with `TODO COINCIDE` (everything agrees), and the last one with `LA LISTA DE LEAN ES LA PREVISTA` (the list from Lean is the intended one).

## Gaps

- The output of step 70 on the Linux machine was not kept, and only 4 of its 24 lines are recorded. The records of the MacBook Pro are complete.
- The hashes of the 88 source files were checked on the MacBook Pro, not on the Linux machine.
- The output of step 70 on the MacBook Pro joins two runs. The first one stopped in the audit because a certificate had 39 pieces, and the audit reads at most 32. It was compiled again in 28 pieces.
- The certificate of M23_10 on the MacBook Pro was assembled from 256 subcases by a script that is not included. Lean checks the certificate as any other. On the Linux machine it came from a single run of the solver.
- The certificates are not archived because of their size. Their hashes are in the records.
