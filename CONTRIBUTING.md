# Contributing

Thank you for helping improve the book. Contributions of errata, LaTeX edits
and Lean code are welcome.

## Report an error

Open an issue with:

- the chapter, section and page (the printed page number);
- the exact sentence, formula or proof step;
- what is wrong and the correction;
- for a correction to Anderson and Fuller's original text, the page of the 1992 second edition.

## Correct the LaTeX

1. Fork the repository and create a branch.
2. Edit the chapter files under `chapters/`, the front matter under `frontmatter/`, and the style in `style/bookstyle.sty`.
3. Follow the book's rules:
   - B2 US English: short sentences (at most 30 words), common words, technical terms defined at first use;
   - modern mathematical language: current standard terms, no archaic words;
   - plain prose: state the positive claim directly;
   - keep the structure, statements, examples and notation of Anderson and Fuller;
   - every `\lean{...}` tag must name a declaration in `lean/ModulesBook/`;
   - every `\label` must be unique and every `\ref` must resolve;
   - commutative diagrams use `tikz-cd`; long tables use `longtable`;
   - every `leancode` block has a `\leancaption` above it and a kind comment on its first line.
4. Build and check: `cd book/modules && bash build.sh` (LuaLaTeX, Chrome/Chromium for the covers, `pdfunite`). The PDF is written to `pdf/`.
5. Commit and open a pull request with a short description and the pages affected.

## Correct or extend the Lean companion

1. Edit `lean/ModulesBook/ChapterN/Basic.lean` and import it from `lean/ModulesBook.lean`.
2. Keep each declaration's statement matched to the prose statement at full strength.
3. No `sorry`, no `admit`, no new axioms, and no bare terminal `simp`/`aesop`/`omega`/`decide`/`tauto`.
4. Put each declaration on short lines and comment every declaration and non-obvious proof step in plain English.
5. Keep the matching `\begin{leancode}...\end{leancode}` block in the chapter in sync: the block starts with the imports and opens it needs and compiles on its own.
6. Build: `cd lean && lake build` (Lean 4 v4.36.0 with Mathlib v4.36.0).

## Licensing

By contributing you agree that your text and figure contributions are licensed under CC BY-SA 4.0 and your code contributions under Apache-2.0, the licenses of this repository.
