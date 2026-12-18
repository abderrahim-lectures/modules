# Rings and Categories of Modules — undergraduate rewrite: plan

## Objective
Rewrite Frank W. Anderson and Kent R. Fuller's *Rings and Categories of
Modules* (2nd ed., 1992) for undergraduates in the rigor and style of
Rotman's *An Introduction to Homological Algebra*. LaTeX text, with Lean 4
code for each proof and example in later versions.

## Source
Affiliation: Mohammed V University in Rabat, Morocco
Source PDF: paper/reference-papers/Rings and Categories of Modules (Anderson Fuller 1992).pdf

The real book (2nd ed., Graduate Texts in Mathematics 13, Springer, 1992) is
the reference. Its table of contents opens with §0 Preliminaries and then has
eight chapters. Statements and proofs are checked against the PDF pages.

## Chapter map (Anderson–Fuller, 2nd ed.)
| Ch | Anderson–Fuller title | sections | status |
|----|-----------------------|----------|--------|
| 0 | Preliminaries | §0 | planned |
| 1 | Rings, Modules and Homomorphisms | §1–§4 | planned |
| 2 | Direct Sums and Products | §5–§8 | planned |
| 3 | Finiteness Conditions for Modules | §9–§12 | planned |
| 4 | Classical Ring-Structure Theorems | §13–§15 | planned |
| 5 | Functors Between Module Categories | §16–§20 | planned |
| 6 | Equivalence and Duality for Module Categories | §21–§24 | planned |
| 7 | Injective Modules, Projective Modules, and Their Decompositions | §25–§29 | planned |
| 8 | Classical Artinian Rings | §30–§32 | planned |

## Style guide
- B2 US academic English: short sentences (at most 30 words), common words,
  and modern mathematical terms defined at first use.
- Rotman rigor: a concrete example before each definition, full statements,
  a reason for each proof step, and exercises with selected answers.
- Independent presentation: text, examples and cover art are new for this
  book, with no cover motif or layout shared with the Golan and Mac Lane
  rewrites in this repository.

## Lean binding
- Every definition, theorem, proposition and example carries `\lean{Name}`.
- The declaration with that name lives in `lean/ModulesBook/...`.
- The package `lean/` path-requires the shared `Research` library (one global
  Mathlib and TauCeti). `.lake` is a symlink to the shared cache.
- Check with `bash tools/scripts/book/check-book.sh book/modules` and
  `lake build` in `lean/`.

Lean files: significant names
