# A space with the same dimension as its square

**[Erdős 909](https://www.erdosproblems.com/909) has an affirmative answer.** For every natural number $n$, there is a subset $K$ of $\mathbb R^{n+1}$ with

$$\operatorname{ind} K = \operatorname{ind}(K\times K) = n.$$

Here $\operatorname{ind}$ denotes small inductive dimension. Both spaces are separable and metrizable in their subspace and product topologies.

[Read the argument](Proof.md) or go to [the final theorem](Powers/Main.lean#L105-L114). The construction uses a fixed system of polynomial evaluations on the square. These coordinates are chosen once, before any points are selected.

## What is checked

The statement of `Erdos909.erdos_909` matches the main [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/909.lean). It includes the metrizability and separability requirements for $n\ge 2$. The [underlying construction](Powers/Main.lean#L89) also works for zero and one. The separate question about a particular rational subspace of Hilbert space is outside this theorem.

| Part | Lean result |
| --- | --- |
| At most $n$ rational entries imply dimension at most $n$ | [`Powers.dimLT_of_hits`](Powers/Upper.lean#L46) |
| The polynomial coordinates induce the product topology | [`Powers.coordinates_inducing`](Powers/Coordinates.lean#L73) |
| Each section of the excluded relation and its diagonal is countable | [`Powers.bad_left`, `bad_right`, `bad_diagonal`](Powers/Coordinates.lean#L101) |
| A transfinite choice meets every large closed set | [`Powers.select`](Powers/Selection.lean#L59) |
| A small-dimensional subspace can be avoided by simultaneous cuts | [`Powers.miss`](Powers/Cuts.lean#L106) |
| Their common zero set projects onto the entire real line | [`Powers.slice`](Powers/Main.lean#L22) |

## Reproduce

Use [Lean 4.36.0](lean-toolchain) with the [locked dependencies](lake-manifest.json). Run the following in the project directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The [audit](Audit.lean) prints the dependencies of 17 theorems including the main statement and cubical fixed-point theorem. They use only `propext`, `Classical.choice` and `Quot.sound`. A further kernel replay is available with `lake env leanchecker-paranoid --fresh Powers`.

## Sources and credit

R. D. Anderson and J. E. Keisler proved the mathematical result in [*An example in dimension theory*](https://doi.org/10.1090/S0002-9939-1967-0215288-0), Proc. Amer. Math. Soc. **18** (1967), 709–713, Theorem 1 on p. 712. Apply it in dimension $n+1$ with exponent 2. Their Theorem 2 goes further and handles all powers simultaneously.

Draconitic Labs contributed this Lean development. It uses [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and [harfe’s cubical fixed-point theorem](https://github.com/harfe/fixed-point-theorems-lean4/blob/93a3eed3364281a9dbf9652bb52356a8db65057c/FixedPointTheorems/apply_cubical_sperner.lean#L235). Lake builds the latter against the parent project’s pinned Mathlib version. The upstream project itself targets Lean 4.35.0.

An [earlier Lean proof in plby/lean-proofs](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos909.lean#L309-L332) concludes with the two dimension equalities. This development gives a separate proof with both topological properties explicit in the final statement. No priority over that earlier work is claimed.
