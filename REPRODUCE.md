# Repeating the proof

The bounds 71, 70 and 69 are compiled in this order, because each step uses modules and certificates of the previous ones. Every step can be interrupted and started again with the same command.

## Requirements

- Linux (x86-64) or macOS (Apple silicon), Python 3.10 or later and a C compiler.
- Lean 4.35.0 and CaDiCaL 3.1.1.
- About 150 GB of free disk space and 16 GB of memory.
- Solver time on the MacBook Pro was 9.0 hours for step 71, 13.9 hours for 23 of the 24 formulas of step 70 and 8.5 hours for step 69, spread over several cores. On the Linux machine step 69 took 22.0 hours.

Run the commands from the root of this repository. `PROJECT` is the Lean folder of Uyar's project, `CADICAL` the path of the solver, and `CERT71`, `DIR70` and `DIR69` are new folders. Write all of them as absolute paths.

## 1. Uyar's project

```sh
git clone --filter=blob:none --no-checkout https://github.com/aliuyar1234/verified-math-bounds.git uyar
git -C uyar checkout --detach 446dcfe64dc98fa6cf2015844a116bbc12b0162e
cd uyar/183-erdos-szekeres-es7/lean        # this folder is PROJECT
lake exe cache get Mathlib.Analysis.Convex.Independent Mathlib.Basic.Real.Basic \
  Mathlib.Data.Finset.Max Mathlib.Data.Finset.Prod Mathlib.Tactic.Linarith \
  Mathlib.Tactic.LinearCombination Mathlib.Tactic.Ring Mathlib.Data.Finset.Sort \
  Mathlib.Data.Nat.Choose.Basic
curl -fL https://github.com/aliuyar1234/verified-math-bounds/releases/download/es7-72-v2-lean4/es7-72-lean4-plans.tar.gz -o plans.tgz
echo "213f6b8c483ea361461946f63739e9d7583de9d527881086350547db3baa3ffb  plans.tgz" | shasum -a 256 -c -
for x in H12 K10 T24; do tar -xzf plans.tgz ES7/Data/$x.bin ES7/Data/$x.bin.idx ES7/Data/$x.terms; done
grep ' ES7/Data/T24' inputs.sha256 | shasum -a 256 -c -
```

Then, from the root of this repository:

```sh
shasum -a 256 -c r24/leanL/fuentes_69.sha256
python3 r24/leanG/check.py PROJECT
```

## 2. Short test

It takes a few minutes and checks the whole path of three small formulas. Use a folder only for this test.

```sh
python3 r24/leanL/final69.py PROJECT --cadical CADICAL --salida DIRTEST \
    --jobs 2 --lean-jobs 1 --solo S23_3 KR_3_6 R_3_3_1
```

It must print `biblioteca nativa: sí` (native library: yes) and end with `FÓRMULAS EN LEAN: 3 de 3` (3 of 3 formulas in Lean).

## 3. Bound 71

```sh
cc -O2 -o empaquetar_lrat r24/genG/empaquetar_lrat.c
python3 r24/genG/hacer_certificados.py --cadical CADICAL --empaquetar "$PWD/empaquetar_lrat" \
    --salida CERT71 --jobs 4 --previos r24/cert_uno_air.jsonl
python3 r24/leanG/final71.py PROJECT CERT71 --jobs 2 --ligera --repetir
```

`--previos` only sets the order of the cases.

## 4. Bound 70

```sh
python3 r24/leanK/final70.py PROJECT --cadical CADICAL --salida DIR70 --jobs 4 --sin-lean
python3 r24/leanK/final70.py PROJECT --cadical CADICAL --salida DIR70 --jobs 2 --lean-jobs 1 --repetir
```

If a certificate is larger than 16 GB, add `--trozo 700000000` to the second command. The audit does not read lists of more than 32 pieces.

## 5. Bound 69

```sh
python3 r24/leanL/final69.py PROJECT --cadical CADICAL --salida DIR69 --jobs 4 --sin-lean
python3 r24/leanL/final69.py PROJECT --cadical CADICAL --salida DIR69 --jobs 2 --lean-jobs 1 --repetir
```

The last command must print these lines. They say that the bound compiled, that `leanchecker` found no errors and that all 213 native evaluations returned `true` again.

```
COTA 69, VERSIÓN LIGERA: COMPILADA (213 evaluaciones nativas)
LEANCHECKER: SIN ERRORES
ES7.erdos_szekeres_seven_69N: repetidas 213 evaluaciones nativas; todas dan true
```

With 16 GB of memory do not raise `--lean-jobs`.

## 6. Independent check of the formulas for the rejected points

`r24/certificar_uno.py` checks the 151 formulas G(k, h) with `cake_lpr`, without Lean. Its options `--cadical`, `--cake` and `--recortar` take the paths of the solver, of `cake_lpr` and of the compiled `recortar_lrat.c`.
