# Linear transversal bounds for zero products in the set algebra

Enzhe Cai · Independent Researcher

[English PDF](linear-en.pdf) · [中文 PDF](linear-zh.pdf) · [Lean 4 sources](lean/) · [Download the Lean project](linear-transversals-lean.zip)

## Results

For zero products of nonzero homogeneous forms over characteristic-zero fields, the least common transversal bound satisfies

$$
(m+1)(n+1)-2 \leq \tau(m,n) \leq A_m n.
$$

Thus the growth is linear in the second degree for each fixed positive first degree. The constants depend on the first degree. The joint quadratic question remains open here.

For a quadratic form with $q^{r+1}=0$, the support admits a transversal of size at most $4r$. This uniform bound is attained for every $r$ over the algebraic closure of the rationals. For pairs with a quadratic first factor the paper proves $\tau(2,n)\leq 6n+1$.

## Contents

- [English manuscript](linear-en.pdf) and its [standalone TeX source](linear-en.tex).
- [Chinese translation](linear-zh.pdf) and its [standalone TeX source](linear-zh.tex). The section, theorem, equation, page and reference numbers match the English text.
- [Formal supplement](lean/README.md) with source files, a pinned manifest, a declaration map and a [verification transcript](lean/verification/run.log).
- [AI declaration](AI-Use.txt) in both languages. The declaration appears on page 9 of each manuscript.
- [SHA-256 inventory](SHA256SUMS) for the distributed files.

## Compiling the manuscripts

Both TeX files include the bibliography and require no additional graphics or bibliography files. Use XeLaTeX twice per manuscript, or run the following with Tectonic.

```sh
tectonic linear-en.tex
tectonic linear-zh.tex
```

The Chinese edition uses xeCJK and the Fandol fonts distributed with TeX Live. The optional `add_unicode.py` step is specific to the supplied PDFs. It supplies missing font mappings for search and copy using pypdf and Poppler's Adobe-GB1 data. It is unnecessary for compiling the paper. The rendered pages were compared before and after the mapping pass.

## Verifying the mathematics

See [the proof guide](lean/README.md). From the root of this repository run

```sh
cd lean
lake exe cache get
lake env python3 verify.py --replay
```

The supplied Lean 4.35.0 run checked 110 theorem dependencies and replayed all 28 project modules. A separate signature audit prints the definitions and main statements. The proof quantifies over characteristic-zero fields. Equality in the single-form bound is exhibited over the algebraic closure of the rationals for every nonnegative r. No field-by-field optimality claim is made for fields lacking a primitive cube root of unity.

## Related work and status

The accompanying article discloses overlap with the author's unpublished manuscript *Transversals of zero products in the set algebra*. That paper treats degree doubling, the exact two-quadratic case and an earlier polynomial bound. The present proofs are self-contained.

This is a preprint. No independent human peer review or determination of priority is claimed. The paper and proofs were developed with substantial AI assistance, as described in the [disclosure](AI-Use.txt).
