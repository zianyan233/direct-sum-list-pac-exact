# Adversarial referee audit — COLT 2024 Open Question 4

**Verdict:** No unresolved mathematical gaps found in the stated scope.
This is a separate proof-path and reproducibility audit, not external
peer review or venue acceptance. The alternative lower-bound argument
was derived from the learner's posterior rather than assuming the
published product inequality or merely replaying the Lean proof.

| Challenge | Finding |
|---|---|
| Does the result answer the question as printed? | Yes. COLT §3.2 asks for the *minimum* list size (k) on (mathcal C_1otimesmathcal C_2) given the two marginal minima. The upper bound gives a learner at (k_1k_2); the lower bound excludes every smaller positive list size for those same classes. No assumption of binary labels, finite label spaces, finite concept classes, or independent feature marginals is added. |
| Is the closed-fiber offset in the right direction? | Yes. Not ((k_i-1))-list learnable implies infinite (mathrm{DS}_{k_i-1}) by the sufficiency theorem. This gives (k_i-1) **other** words, hence at least (k_i) words including the center. In the product exactly one pair gives the center. Words changing only one factor are legal neighbors and cannot collide with the both-change words. |
| Are the witnesses valid product traces? | For each pair of factor words, choose a concept realizing each. Their product realizes the zipped word. Distinct zipped words are distinct traces, and the input pairs are distinct because at least one factor tuple is injective. Witnesses are finite even with infinite alphabets. Restriction to fewer coordinates cannot collapse two words in the same fiber of a retained direction. |
| Is the fixed-factor case legitimate? | A minimum of one does not imply arbitrarily large witnesses at DS rank zero. Instead use one fixed point and one fixed concept in that factor. The *other* factor provides distinct product points. Both minima one requires only the upper bound and positivity. If a domain or class is empty, the product problem is vacuous; the paper explicitly gives the value in those cases. |
| Can a clever nonrectangular list beat the lower bound? | No. The independent oracle argument reveals every off-query label on the unseen-query event and then computes the posterior exactly. Conditional on this stronger view the posterior is uniform on at least (k_1k_2) distinct query labels. Any list of (k) pairs captures at most (k) atoms, whatever its shape or whether the rule is randomized. At (d=2n), unseen-query probability is at least (1/2) for every (n). Thus some realizable target gives expected error bounded below uniformly in the sample size. |
| Does the upper bound require a product distribution? | No. An i.i.d. joint sample projects to i.i.d. marginal samples, and each projected distribution is realizable in the source's finite-sample sense. A pointwise miss is a union of two misses; neither taking expectations nor the confidence union bound requires independence. No agnostic excess-risk bound is inferred from this union bound. |
| Does the finite computation claim too much? | No. An early probe falsified the stronger assertion that *global* minimum fiber sizes always multiply exactly for fixed witnesses: the factors' minima can occur at different coordinates. The corrected test computes the exact minimum of the coordinatewise products and checks the required lower bound. A competing-rank example and a non-box six-cycle remain in the regression tests. |
| What does the formalization certify? | Closed-to-open neighbor counting, exact coordinate-fiber multiplication, projection, trace lifting, fixed-factor lifts, and the strict list-size obstruction expressed as unbounded DS dimension, plus pointwise size/coverage for product lists. The external Charikar–Pabbaraju characterization and probabilistic arguments are cited or proved on paper, not declared as axioms or claimed to be formalized. |

**Independent computational check.** The Bayes routine groups all exact
training views by ordered input positions and observed joint labels. It
does not reuse the fiber-counting or peeling routines. The optimal success
count for an arbitrary size-(k) list is the sum of the (k) largest label
counts in each view. It recovers the formula exactly on box witnesses
and satisfies the lower bound on non-box witnesses. See
`verification/verify.log` for observed results and `lean/build.log` for
the kernel build and axiom audit.
