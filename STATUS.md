STATUS: SOLVED

**Lane 20 — COLT 2024, Open Question 4.** For nonempty concept classes
on nonempty instance spaces, the minimum PAC list size of the Cartesian
product is exactly (k_1 k_2). The packet also handles unit minima,
infinite minima, and vacuous empty cases. The proof is an independent
local result, not a claim of peer review or venue acceptance.

- **Exact source and pre-attack search:** [TARGET.md](TARGET.md). No prior
  resolution found in the search through 15 December 2026. No overlap
  found in the supplied 122 repositories or mounted lanes; unavailable
  lanes and the remaining days of December were not independently
  verifiable.
- **Proof:** [PDF](paper/main.pdf) and [LaTeX](paper/main.tex). The new
  lower bound multiplies closed fibers and is also checked by a separate
  expected-error argument for arbitrary joint lists.
- **Adversarial audit:** [REVIEW.md](REVIEW.md). No open mathematical gaps
  identified.
- **Deterministic verification:** [verify.log](verification/verify.log),
  exit 0; 7,665 pairs of finite families, 147,456 exact fiber comparisons,
  2,044 peeling comparisons, and 9 exact Bayes-risk runs.
- **Lean 4 and Mathlib:** [build.log](lean/build.log), exit 0; no
  `sorry` or errors. All ten audited statements depend only on
  `propext`, `Classical.choice`, and `Quot.sound`. The published DS/PAC
  characterization is cited, not formalized or assumed as a Lean axiom.
- **Packaging:** PDF rebuilt from the supplied TeX and all 3 pages
  rendered and inspected. No push, repository creation, or email.
