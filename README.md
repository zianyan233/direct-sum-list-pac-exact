# Minimum PAC list size is multiplicative

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25554466.svg)](https://doi.org/10.5281/zenodo.25554466)

An independent answer to [Hanneke, Moran & Waknine, COLT 2024, Open Question 4](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf#page=3).

For nonempty total concept classes on nonempty instance spaces, if the
minimum PAC list sizes of the two factors are (k_1,k_2), then the
minimum for their Cartesian product is **(k_1k_2)**. The lower bound
multiplies closed coordinate fibers of finite DS witnesses. Both
single-component changes and simultaneous changes are legal, giving
(k_1k_2-1) distinct neighbors in each product direction. The
upper bound uses the product of the two marginal prediction lists.

- [Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)
- [Exact target and literature check](TARGET.md) · [Adversarial audit](REVIEW.md)
- [Lean 4 core](lean/ListProduct.lean) · [Lean build and axioms](lean/build.log)
- [Python verifier](verification/verify.py) · [Exact run](verification/verify.log)

## Reproduce

```sh
PYTHONHASHSEED=0 python3 verification/verify.py  # Python 3.10+
sh lean/check.sh                              # Elan; pinned Lean and Mathlib
latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=paper paper/main.tex
```

The Lean build script waits for the shared math-sprint lock and then
runs the axiom audit. Use the pinned manifest as provided; an update
is not needed. The first run on a clean machine may need to fetch and
build dependencies. Lean checks the combinatorial core, not the
external DS/PAC characterization. Python uses exact integer counts and
rational arithmetic. Neither log is a claim of publication.

See [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE).
