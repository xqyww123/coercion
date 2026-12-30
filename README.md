# Coercion inference

This package gives Isabelle2026 a new coercion inference: the step that decides where coercions
such as `real` and `int` go when a term is read. By default, Isabelle2026's own inference reads
every theory, as before. A theory selects the new inference in its header, and for that theory
only:

```
theory T
  imports Complex_Main
  options [coercion_legacy = false]
begin
```

A session selects it for all its theories with `options [coercion_legacy = false]` in its ROOT.

The switch is also an attribute: `context notes [[coercion_legacy = false]] begin … end` selects the
new inference for part of a theory. A top-level `declare [[coercion_legacy = false]]` selects it for
the rest of the theory and for the theories that import it, where it takes precedence over their
header and ROOT options; an importing theory sets it back with `declare [[coercion_legacy = true]]`.

## Why

Isabelle2026's inference (`Tools/subtyping.ML`) decides at the first type clash it meets while it
walks the term. Sometimes this gives a statement other than the one written, with no message:
`∀n::nat. sqrt n ≤ n - 1` reads as `∀x. sqrt (real x) ≤ real x - 1`, a subtraction on the reals.
The new inference reads `∀n. sqrt (real n) ≤ real (n - 1)`. Elsewhere the order of writing decides
whether a term can be read at all: of two texts that differ only in the order of the sides of `=`
or of the branches of `if`, one may read and the other fail.

The new inference follows these rules:

- A term that needs no coercion reads exactly as before.
- A written type holds. A variable has the type it is declared with, or the type written on its
  binder, or, when there is neither, the type written on its first occurrence; `(t :: T)` has
  type `T`.
- The reading does not depend on the order of conjuncts, of the two sides of `=`, of the branches
  of `if`, or of the terms read together, with one exception. As in Isabelle2026, a variable with
  no written type takes the type that its first use gives, in reading order: `x` is a `nat` in
  `x ≤ card A ∧ sqrt x = 2` and a `real` in `sqrt x = 2 ∧ x ≤ card A`.
- Terms read together affect one another only through the variables they share.
- It makes no arbitrary choice. Where its rules give no single answer, it reports an error that
  lists the candidates.
- It inserts coercions between type constructors with arguments, and follows a chain of declared
  coercions between two types that have none of their own, whatever the order of the declarations.

## What changes under either setting

- A coercion declaration that Isabelle2026 rejects because its composition along a chain of
  coercions mixes up their type variables (for example with "Occurs check!") now succeeds. A
  declaration that succeeds in Isabelle2026 composes as before.
- A theory whose imports join coercions into a cycle gets a warning on its header. A later
  declaration that Isabelle2026 aborts there with an ML exception gets an error message instead.
  The new inference does not use the coercions on the cycle.
- A package built on this one may register notations whose meaning waits for the types (the
  interface `Deferred_Node`). Terms with such notations, and the terms read together with them,
  are always read by the new inference, because Isabelle2026's has no reading of the notations.

The package also edits 54 theories and one ML file of the HOL sessions so that the new inference
reads the statements of the distribution as Isabelle2026 does. The edits write out types and name
bound variables as Isabelle2026 prints them; Isabelle2026's inference reads the edited statements
as before. Two places are left: `HOL-ex.Coercion_Examples`, which was written to show
Isabelle2026's inference, and one pattern of `HOL-Probability.Levy`, which the two inferences read
the same up to β-reduction.

## Sources

The Isabelle sources a version of this package was made from, with this feature and the ones it is
built on, are a tag of [isabelle-patched](https://github.com/xqyww123/isabelle-patched) named
`<Isabelle release>/coercion/<m>`, where `<m>` is the last number of the package's version:
version `2026.0.1` was made from `Isabelle2026/coercion/1`.
