# Fake Proof Symbol Machine (Lean 4 Deep Embedding)

"Even in your lies, some truth slips through."

[![Lean 4 CI](https://github.com/jurienbay/lies/actions/workflows/ci.yml/badge.svg)](https://github.com/jurienbay/lies/actions/workflows/ci.yml)

A deep embedding of a propositional formal system in **Lean 4** that constructs
arbitrary "fake" derivation trees—including proofs of `⊥` (`False`)—with **zero
warnings**, **zero `sorry`s**, and **zero custom axioms**.

## How It Works

Instead of axiomatizing falsehoods in Lean's meta-logic (`Prop`), this project defines:

1. **`Form`**: An inductive syntax tree for object-level formulas (`⊥`, atoms,
   and `⟹`).

2. **`FakeProof` (`Γ ⊢ᶠ φ`)**: A `Type`-valued derivation relation equipped
   with standard intuitionistic rules (`ax`, `impIntro`, `impElim`) plus an
   unsound `bluff` constructor.

Because `FakeProof` is an ordinary inductive data type, Lean's trusted kernel
only verifies that the derivation tree is well-typed—not that the object logic
is sound.
