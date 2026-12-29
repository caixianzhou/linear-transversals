# Lean supplement to *Linear transversal bounds for zero products in the set algebra*

Enzhe Cai · Independent Researcher

This source tree proves the results of the accompanying article independently of the companion manuscript. It contains the lower example, the matching and transversal induction, the precise real-valued asymptotic statement, the quadratic upper bound, the family attaining it for every exponent and the common-cover corollary. Neither the old polynomial estimate nor the two-quadratic or doubling results are prerequisites.

## Reproduction

Install Elan, Git and Python 3. From the directory containing `lakefile.toml` run

```sh
lake exe cache get
lake env python3 verify.py --replay
```

The first command needs network access on a new installation. The project pins Lean 4.35.0 and mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine dependency revisions are recorded in `lake-manifest.json`. The supplied validation used local checkouts whose HEADs matched those nine revisions, with no tracked changes. The archive includes only the project sources and records. A standard `lake build` can also be used to retain the object files. For lower memory use, pass `--jobs 1` to the Python verifier.

The script compiles the full import graph from source in a temporary directory with warnings treated as errors. It excludes this project's existing build directory from the search path, checks an explicit list of 110 declaration dependency reports, runs [the signature audit](verification/Audit.lean) and replays each local module with Lean's kernel relative to the imported libraries. The [recorded run](verification/run.log) ends with

```text
Project kernel replay passed for all 28 modules.
```

The script rejects proof placeholders, local axiom declarations and native computation shortcuts. Dependency reports are either empty or use only `propext`, `Classical.choice` and `Quot.sound`. The five-vertex enumeration uses kernel evaluation. The separate interface audit is outside the count of 28 library modules.

## Exact interpretation

Every declaration below is in the namespace `Pouzet`. A form on a type α is represented by a function on its finite subsets. `Pure d` permits zero and the paired theorems require two nonzero factors explicitly. `ZeroProd` expands the convolution for each finite set. `Covers f g S` hits every nonzero coefficient of either factor, so `Covers q q S` covers exactly one support. Deleting T is implemented by setting coefficients meeting T to zero while retaining the same ambient type.

`UniformBound` and `QuadBound` quantify over ground sets and characteristic-zero fields in Lean's first type universe. The individual upper bounds are universe-polymorphic and require no finiteness assumption or cardinality lower bound on the ground set. Classical logic supplies decidable equality. Only `UniformBound` has the convention that the ground set contains at least m+n points. The proof of `linearOrder` checks this for the rational example on 2mn points. `tauNat` is defined by minimization after `uniformLinear` supplies existence.

## Theorem map

| Paper | Declaration or proof source |
| --- | --- |
| Product and links | [Basic](Pouzet/Basic.lean), [SAdefs](Pouzet/SAdefs.lean), [SetAlg](Pouzet/SetAlg.lean), [SA.link_mul](Pouzet/LinkProd.lean), [SA.link_pow](Pouzet/Link.lean) |
| Theorem 1.1 | [leastNat, tauSymm, linearOrder, atLeastTwice, linearTheta, degreeOne, factors](Transversal/Numerical.lean) |
| Theorem 1.2 | [quadUpper, exactQuadratic](Transversal/Optimal.lean) and [Scale.blocksSharp, quadSharp](Transversal/Sharp.lean) |
| Corollary 1.3 | [SA.sixBound](Transversal/QuadPair.lean), [linearQuadratic](Transversal/Numerical.lean) |
| Lemma 2.1 | [SA.annihilator_at](Pouzet/Annihilator.lean) |
| Lemma 2.2 | [generic_combination and generic_annihilator](Transversal/Generic.lean), [SA.combineLinks](Transversal/Combine.lean) |
| Proposition 3.1 | [SA.topPower and SA.markOutside](Transversal/TopPower.lean), [SA.packing](Transversal/LinkMatching.lean), [SA.hitCount, SA.insideCount and SA.coverFromMatching](Transversal/MatchUtil.lean) |
| Lemma 4.1 and common cover | [SA.completionLink, SA.completeCover, SA.jointClip, SA.fixedDegree](Transversal/FixedDegree.lean) |
| Lower construction | [Lower.sum_weight, Lower.product_zero, Lower.size_cover, Lower.attain, pouzetLower](Pouzet/Lower.lean) |
| Lemma 5.1 | [SA.linearCoeff](Transversal/Sharp.lean) and [SA.linearNilMatching](Transversal/Outside.lean) |
| Lemma 5.2 | [SA.outsideCount, SA.quadOff](Transversal/Outside.lean) specialize disjoint remainders to singletons |
| Cover outside X | [SA.quadTopCover, SA.quadFirstFive](Transversal/QuadCover.lean) |
| Equality for all r | [Scale.q_nonzero, Scale.q_square_zero](Pouzet/ScaleFive.lean), [Scale.subst_prod](Pouzet/ScaleKernel.lean), [Scale.covers_in, Scale.covers_out](Pouzet/ScaleSupport.lean), [Scale.subst_pow, Scale.blocksTop, Scale.blocksSupport, Scale.blocksEdge](Transversal/Sharp.lean) |
| Lemma 6.1 | [SA.linearTail](Transversal/LinearTail.lean) |

The theorem `linearTheta` uses mathlib's asymptotic equivalence of order (big Theta) over the reals at the filter `atTop` on the natural numbers. `exactQuadratic` is an `IsLeast` assertion for the universal bound under the sole power hypothesis that the (r+1)st power vanishes. `quadSharp` witnesses the stronger exact-index conclusion over the same algebraic closure of the rationals for every r, including zero.

## Scope of the checks

OpenAI's ChatGPT and Codex agents assisted substantially with mathematical development, critical review, formalization, debugging and verification. The code reuses foundational material and the block substitution from the companion project. Statements about historical priority, external results surveyed for context and the correspondence between prose and code require separate assessment. This package makes no claim of independent human peer review.
