# Verification

Lean 4.37.1 and Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` are pinned in the Lean project. Run the commands from the [README](../README.md). The default target builds the proofs, the example and `Solution`. The four intentionally unproved statements of `Challenge` are checked separately with `lake env lean Challenge.lean`. No proof imports this module.

On 26 December 2026 UTC the local research build and the independent acceptance file completed with exit status zero. The declarations selected in [comparator.json](../lean/comparator.json) reported only `propext`, `Classical.choice` and `Quot.sound` with `#print axioms`. The local checks also included a concrete nonempty example with absolutely summable Taylor coefficients. The release contains only the modules needed for the variational argument and the example. A successful local build makes no claim about any external registry decision.

The [manuscript](../paper/main.tex) is a single self-contained pdfLaTeX source. Extracting the submission ZIP and recompiling with the same engine and a fixed timestamp produced a byte-identical five-page PDF. The local command used pdfTeX 1.40.29 with shell escape disabled, `SOURCE_DATE_EPOCH=1798243200` and `FORCE_SOURCE_DATE=1`. The third pass produced no unresolved references.

| File | SHA-256 |
| --- | --- |
| `paper/main.tex` | `b564cdd358c2c6e48e2fb9e4f736f01679fa44d7a621c7141e0fd103f148f5b2` |
| `paper/main.pdf` | `b8a540d902eaeafe7752c4c9db6230d2d8b91c38cdbaa1ff3e250e5bf1dc7865` |
| `dist/esterle-division-hexagon.zip` | `92f2919a8cd5b4ed17f29e1ebd101c917c513cf1901f433161dbc8175c058970` |
| `lean/Challenge.lean` | `b0ef51c10ead24ef63e8252e595761ebcc6932ff179334084f9ac5b141091f59` |
