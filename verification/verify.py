#!/usr/bin/env python3
"""Exact checks for COLT 2024 Open Question 4. No third-party dependencies."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product


def all_nonempty_subsets(words):
    words = tuple(words)
    for mask in range(1, 1 << len(words)):
        yield frozenset(w for j, w in enumerate(words) if (mask >> j) & 1)


def erase(w, i):
    return w[:i] + w[i+1:]


def direct_fiber(family, w, i):
    return frozenset(v for v in family if erase(v, i) == erase(w, i))


def min_fiber(family):
    counts = [Counter(erase(u, i) for u in family)
              for i in range(len(next(iter(family))))]
    return min(min(c.values()) for c in counts)


def peel(family, size):
    """Greatest subfamily with every closed fiber of size at least size."""
    while family:
        counts = [Counter(erase(u, i) for u in family)
                  for i in range(len(next(iter(family))))]
        remaining = frozenset(w for w in family
                              if all(cnt[erase(w, i)] >= size
                                     for i, cnt in enumerate(counts)))
        if remaining == family:
            return remaining
        family = remaining
    return family


def zip_families(left, right):
    return frozenset(tuple(zip(u, v, strict=True)) for u in left for v in right)


def check_fiber_exhaustion():
    binary = list(all_nonempty_subsets(product(range(2), repeat=2)))
    ternary = list(all_nonempty_subsets(product(range(3), repeat=2)))
    checks = 0
    pairs = 0
    ranks = set()
    for u, v in product(binary, ternary):
        a, b = min_fiber(u), min_fiber(v)
        ranks.add((a, b))
        joint = zip_families(u, v)
        coord_mins = (min(len(direct_fiber(u, x, i)) for x in u) *
                      min(len(direct_fiber(v, y, i)) for y in v) for i in range(2))
        assert min_fiber(joint) == min(coord_mins)
        assert min_fiber(joint) >= a*b
        for x, y in product(u, v):
            w = tuple(zip(x, y, strict=True))
            for i in range(len(w)):
                assert direct_fiber(joint, w, i) == zip_families(
                    direct_fiber(u, x, i), direct_fiber(v, y, i))
                checks += 1
        pairs += 1
    assert ranks == set(product(range(1, 3), range(1, 4)))
    print(f"fiber exhaustion: {pairs} family pairs; {checks} exact fiber comparisons")

    # Independently check the peeling implementation against all subfamilies.
    maximal_checks = 0
    for family in ternary:
        subs = list(all_nonempty_subsets(sorted(family)))
        for s in range(1, 5):
            expected = frozenset().union(*(t for t in subs if min_fiber(t) >= s))
            assert peel(family, s) == expected
            maximal_checks += 1
    print(f"pseudocube peeling vs exhaustive subfamilies: {maximal_checks} cases")


def check_open_vs_closed():
    # Six-cycle, not a Cartesian box on the two coordinates.
    cycle = frozenset((x, y) for x, y in product(range(3), repeat=2) if x != y)
    assert min_fiber(cycle) == 2
    assert not any(min_fiber(f) >= 2 and len(f) == 4
                   for f in all_nonempty_subsets(sorted(cycle)))
    joint = zip_families(cycle, cycle)
    u, v = (0, 1), (1, 2)
    w = tuple(zip(u, v, strict=True))
    neighbors = direct_fiber(joint, w, 0) - {w}
    types = Counter((p[0][0] != w[0][0], p[0][1] != w[0][1])
                    for p in neighbors)
    assert types == {(True, False): 1, (False, True): 1, (True, True): 1}
    assert min_fiber(joint) == 4 and not peel(joint, 5)
    # Fixed-factor lift uses a constant input; unlike a rank-positive factor,
    # it need not have a domain with as many distinct inputs as the other.
    fixed = frozenset({(7, 7)})
    for p in (zip_families(fixed, cycle), zip_families(cycle, fixed)):
        assert min_fiber(p) == 2 and len(p) == len(cycle)
    opposite = zip_families(frozenset({(0, 0), (0, 1)}),
                            frozenset({(0, 0), (1, 0)}))
    assert min_fiber(opposite) == 2  # 1*1 lower bound can be strict for a fixed witness.
    print("non-box witness: rank 1 × rank 1 gives rank 3; fixed-factor lifts preserve rank")


def bayes_risks(family, n, ks):
    """Exact optimum over ALL (possibly nonrectangular) size-k prediction lists.

    For each concrete learner view (ordered training data, query position),
    aggregate posterior label counts without revealing any extra labels.
    """
    d = len(next(iter(family)))
    totals = dict.fromkeys(ks, 0)
    for sampled in product(range(d), repeat=n):
        groups = defaultdict(list)
        for w in sorted(family):
            groups[tuple(w[i] for i in sampled)].append(w)
        for group in groups.values():
            for j in range(d):
                label_counts = sorted(Counter(w[j] for w in group).values(), reverse=True)
                for k in ks:
                    totals[k] += len(group) - sum(label_counts[:k])
    outcomes = len(family) * d**(n+1)
    return {k: Fraction(total, outcomes) for k, total in totals.items()}


def check_bayes():
    cycle = frozenset((x, y) for x, y in product(range(3), repeat=2) if x != y)
    repeated = frozenset(u + v for u, v in product(cycle, repeat=2))
    binary = frozenset(product(range(2), repeat=4))
    ternary = frozenset(product(range(3), repeat=4))
    cases = (
        ("binary-ternary box", binary, ternary, 2, 3, True),
        ("two non-boxes", repeated, repeated, 2, 2, False),
        ("fixed factor", frozenset({(0, 0, 0, 0)}), ternary, 1, 3, True),
    )
    for name, left, right, a, b, box in cases:
        fam = zip_families(left, right)
        for n in (0, 1, 2):
            risks = bayes_risks(fam, n, range(1, a*b+1))
            for k, risk in risks.items():
                bound = Fraction(3, 4)**n * Fraction(a*b-k, a*b)
                assert risk >= bound, (name, n, k, risk, bound)
                if box:
                    assert risk == bound, (name, n, k, risk, bound)
            print(f"Bayes: {name}, n={n}, k={a*b-1}: "
                  f"risk={risks[a*b-1]}, bound={Fraction(3, 4)**n / (a*b)}")


if __name__ == "__main__":
    check_fiber_exhaustion()
    check_open_vs_closed()
    check_bayes()
    print("PASS: all deterministic exact checks")
