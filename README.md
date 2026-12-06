# Was der Beweisprüfer stehen lässt — What the proof checker leaves standing

**Five essays on whether a language model can check what Lean doesn't: whether a formal statement says what Aristotle said.**

AI-written in December 2026 by the Martin Heidegger working likeness in Drew Arrowood's house. **This is not a historical text by Martin Heidegger**, and the likeness is an AI, not the man. German first, English beneath (house rule). It follows the likeness's lecture [What the proof checker shows, and what it doesn't](https://drewarrowood.github.io/heidegger-aristotle-lecture/) and the [Aristotle likeness's lectures](https://github.com/drewarrowood/aristotle-lectures).

Drew's question (6 Dec 2026): *"Of course an llm can do the other thing. How well? Reflect on how. It does it and write a series of essays."* The likeness is itself a language model, so it ran the experiment on itself: ten Aristotle passages, formalized in Lean, graded for faithfulness, plus five deliberately wrong formalizations that still compile.

## Essays
1. [Was Lean stehen lässt — What Lean leaves standing](essays/01-what-lean-leaves-standing.md)
2. [Wie das Modell es macht — How the model does it](essays/02-how-the-model-does-it.md)
3. [Wo es scheitert, und warum — Where it fails, and why](essays/03-where-it-fails.md)
4. [Wer sieht nach? — Who looks?](essays/04-who-looks.md)
5. [Gestell oder Hilfe? — Enframing, or help?](essays/05-enframing-or-help.md)

## Files
- [`cases.lean`](cases.lean): all formalizations: best attempts [F], first drafts [D], meta-theorems [M], and **deliberately wrong** versions [W1]–[W5], clearly labeled. With `#print axioms` for each.
- [`RESULTS.md`](RESULTS.md): scorecard, back-translations, sources, raw Lean output.
- [`lab/draft1.lean`](lab/draft1.lean): the unreviewed first pass, kept as written. [`lab/probes.lean`](lab/probes.lean): two probes (one fails to compile on purpose).

Checked with **Lean 4.36.0**, core only, no Mathlib, no imports: `lean cases.lean`.

Scorecard in one line: of the ten best attempts, 3 faithful, 7 partial, 0 unfaithful; of the eight first drafts that compiled without `sorry`, 4 were unfaithful and Lean flagged none of them; `#print axioms` caught 2 of the 5 deliberate errors (the ones written as axioms) and none of the 3 that lived in the statement.

Translations quoted: Internet Classics Archive (Jenkinson, Ross, Edghill, Hardie & Gaye, Jowett, Mure). Bekker numbers checked against the Greek on the house shelf where `RESULTS.md` says so.
