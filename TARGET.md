# Lane 20 — Minimum list size for a Cartesian product

**Source.** Steve Hanneke, Shay Moran, and Tom Waknine, *Open problem: Direct
Sums in Learning Theory*, 37th Annual Conference on Learning Theory (COLT
2024), PMLR **247**, 5325–5329. [Official record](https://proceedings.mlr.press/v247/hanneke24c.html);
[proceedings PDF, Open Question 4, PDF p. 3 (proceedings p. 5327)](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf#page=3);
the stated bounds continue onto PDF p. 4. The equivalent question is Open
Question 5 in [the companion COLT paper, Appendix C.2](https://proceedings.mlr.press/v247/hanneke24b/hanneke24b.pdf#page=27).

**Exact interrogative (verbatim, with mathematical typesetting normalized):**

> What is the minimal integer $k$ such that $\mathcal C_1\otimes\mathcal C_2$ is $k$-list PAC learnable? How does it scale as a function of $k_1$ and $k_2$.

Here $\mathcal C_i$ are total single-label concept classes and $k_i$ is the
smallest positive list size for which $\mathcal C_i$ is PAC learnable. The
product concept $(x_1,x_2)\mapsto(c_1(x_1),c_2(x_2))$ uses the full Cartesian
input and label spaces. The question concerns list size, not sample-compression
size or rates. The intended setting is realizable and distribution-free, with
no independence restriction on the two input components. The proof also
covers the agnostic variant under the Charikar–Pabbaraju characterization.

**Pre-attack literature and deduplication check (2026-12-15, local workspace
date).** The [March 2026 revision of the companion paper, §6.2](https://arxiv.org/html/2403.10889v3#S6.SS2)
still states the question and the old bounds. The [August 2026 rate-separation
preprint](https://arxiv.org/abs/2608.06951) answers a different question
(agnostic direct-sum rate), not this minimum-list-size problem. Searches for
the title and question number and for list learnability with Cartesian
products, multiplicativity, and pseudocubes did not locate a prior resolution.
This is an as-of-date literature check, not a guarantee about unindexed work
or the rest of December.

Checked all 122 entries in `../existing_repos.txt` (SHA-256
`253bda925061329f34528b3acad86a63128623c6f1d5cc00c354375db7138bc6`)
and compared the mounted
Lane 01–19 task specifications and available target files. No match for this
question was found. A GitHub repository search for `direct sum user:zianyan233`
also returned no results. Lanes 09, 10 and 13–16 were not mounted here; overlap
with any unpublished, unindexed work in those lanes cannot be verified
independently from this workspace.
