# Verification

Lean 4.37.1 and Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` are pinned in the Lean project. Run the commands from the [README](../README.md). The default target builds the proofs, the example and `Solution`. The six intentionally unproved statements of `Challenge` are checked separately with `lake env lean Challenge.lean`. No proof imports this module.

On 26 December 2026 UTC the local research build and the independent acceptance file completed with exit status zero. The declarations selected in [comparator.json](../lean/comparator.json) reported only `propext`, `Classical.choice` and `Quot.sound` with `#print axioms`. The local checks also included a concrete nonempty example with absolutely summable Taylor coefficients. For that space a continuous injective family of generators normalized to value one at zero was obtained with norms at least 1000. The second new application takes the initial subspace to be the entire space and produces a strictly descending hyperinvariant chain with zero intersection. The release contains only the modules needed for the variational argument and the example. A successful local build makes no claim about any external registry decision.

The [manuscript](../paper/main.tex) is a single self-contained pdfLaTeX source. Extracting the submission ZIP and recompiling with the same engine and a fixed timestamp produced a byte-identical nine-page PDF. The local command used pdfTeX 1.40.29 with shell escape disabled, `SOURCE_DATE_EPOCH=1798243200` and `FORCE_SOURCE_DATE=1`. The third pass produced no unresolved references.

| File | SHA-256 |
| --- | --- |
| `paper/main.tex` | `7821afcff3e89e490c15cfece7e81dea7aed157520ba7907c0652bb9b6fba8f3` |
| `paper/main.pdf` | `ed244e84a2c6324351f7fd7e3c8812c42f4d2386ade7c11c4aed1cd59d34e77e` |
| `dist/esterle-division-hexagon.zip` | `89e77fe2ff48ce1892b70a2c0fb666418e86139ceee46aa59d7a1d77d9f75a00` |
| `lean/Challenge.lean` | `88a4cea726a9d66f021f881ff6550fcb238024b80fd905b74bf12888470e40a7` |
| `lean/Solution.lean` | `b7039283fb7c7e4e1b89949c532ae33d4d635d8578fdc0fc972291b8ce11282b` |
| `lean/comparator.json` | `a4d8d7abfabd9ad6a7b897b2da9a1147f3bff92955bd678c9e13e67b7a17ddc3` |
