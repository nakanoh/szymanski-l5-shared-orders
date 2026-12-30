# Shared coordinate orders on the hypercube

For any nonempty indexed family of perfect matchings on the coordinates and any positive menu size k, the least directed congestion is **2^(W − 1)**, where W is the least positive worst cutwidth under layerwise menu selection. The minimum number of parallel classes equals this load. The equality of classes and congestion holds more generally for arbitrary binary affine maps. An explicit involution separates the two quantities outside this class.

This is a partial formalization of the shared-order problem. The [upstream Szymanski conjecture](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/SzymanskiConjecture.lean) allows arbitrary paths. We study routes which update differing coordinates in a prescribed order. No general solution to the upstream conjecture is claimed.

## Model and proof map

In each layer the tag is constant along every route. Layers do not share darts and can reuse colours. Choose a common menu of k coordinate permutations and then select one menu entry per layer. Repetition is permitted. No bound depends on the index type of the family. The family of all perfect matchings is covered by taking the index type to be the matchings themselves. A matching acts by swapping the two coordinates of each pair.

| Module | What the kernel checks |
| --- | --- |
| Affine | The bit at position i flips exactly when its source and destination differ. A dart is identified by i and its tail, with destination bits before i and source bits from i onward. For every positive capacity, each dart has at most that many users if and only if one common colouring with that many colours separates all the users of every dart. This equivalence survives the menu optimization. |
| Width | At a stage i, the pairs strictly spanning i give independent free bits. The larger adjacent cut has exactly one additional crossing. The power-of-two formula is proved with attainment and minimality. The direct threshold count gives the truncated deficit r − W for any family. |
| Separation | An involution on 49 fixed tag bits and 7 data bits has minimum load 2 and minimum class count 3 for every nonempty menu on a single layer. |
| Arithmetic | Natural-number ceiling comparisons, strict comparison with 7r/9 for r at least 147 and an exact integer comparison of the proposed powers after raising to 117. |

For binary affine maps, differences sharing a dart form the nonzero part of a subspace. A largest active subspace supplies the colours. When the last nonzero coordinate of a difference is j, the first active stage after j contains every such conflicting difference. Its nonzero elements forbid fewer colours than are available for column j. This constructs a linear colouring by induction. The proof needs no invertibility. A nonempty all-identity family has load one by convention. Empty families have a vacuous threshold. Width is normalized to at least one.

The separation witness swaps the five pairs (0,107), (1,103), (30,39), (25,23), (24,43) on seven bits, numbered from least significant. A table of fixed tag bits selects a relabelling. Every relative data order occurs, so one copy realizes the odd cycle 0,1,30,25,24,0. A triangle-free necessary condition bounds the number of users of each dart. The entire construction is one permutation. A menu choice applies to the whole permutation. Inserting stationary coordinates into the order does not affect the relative data ranks. The formal model uses those ranks directly.

## Scope and dependencies

**SELF-CONTAINED / EXPLICIT** for the twelve targets in comparator.json. There are no external theorem parameters. Challenge and Solution restate the same theorems from the shared, fully proved development. The comparator checks statement agreement and kernel acceptance. The separate replay covers each project module.

**UNVERIFIED** against the original archive. The request supplied archive and proof digests. The source bytes were unavailable. The construction and definitions here were developed from the brief. No archive script was run. The tamper count has not been independently checked.

The explicit two-sided W4 bound, the three-order optimum, the five- and six-order deficit lower bounds and the H4 coefficient criterion are unproved here. The threshold count tests existence of a menu directly. The ceiling comparison alone does not establish the ratio of actual optimal loads. Enumeration of (2r−1)!! layers and an embedding into the upstream Walk API are excluded.

## Reproduction

Use the pinned Lean and Mathlib versions on Linux with Bubblewrap, Python 3 and PyYAML. The Ubuntu workflow installs and loads the AppArmor profile.

```bash
sha256sum -c SHA256SUMS
python3 scripts/check.py metadata
lake exe cache get $(python3 scripts/check.py imports)
lake --wfail build
lake env lean Audit.lean
lake env python3 scripts/check.py leanchecker
lake comparator
```

The search record is in evidence. The workflow produces a verification archive with source and logs. The background file is attributed to The Formal Conjectures Authors under Apache-2.0. It is referenced by pinned commit and blob only.

Copyright 2026 Hirofumi Nakano. Apache-2.0.
