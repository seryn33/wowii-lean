# wowii-lean

Lean 4 formalisations of four statements from *Written on the Wall II* (WOWII, the list of
conjectures produced by Graffiti.pc, maintained by E. DeLaViña), as formalised in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
at commit `e7cc25ef7907e85531f9d50f775cf9f341359c46`.

Author: Samuel De Queiroz (Prompt ID). The proofs and the counterexample search were produced
with substantial assistance from AI models, under the author's supervision.

## Results

| WOWII | Statement (informal) | Result | File | Theorem |
|---|---|---|---|---|
| 392e | For connected $G$ on $n > 2$ vertices, $\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + \lvert A_\delta \rvert$ | **false**: counterexample on 20 vertices | `WowiiLean/WOWII392e.lean` | `disproof` |
| 392e | same | the gap is unbounded: a family on $9r+2$ vertices with gap at least $r-1$ | `WowiiLean/WOWII392eFamily.lean` | `Family392e.family` |
| 177 | For connected $G$ on at least 2 vertices, $L_s(G) + b(G) \ge 2\alpha(G) + \sigma(G)$ | **true** | `WowiiLean/WOWII177.lean` | `proof177` |
| 182 | $L_s(G) + b(G) \ge \Delta(B(G^2)) + \mathrm{diam}(G)$ | **true** | `WowiiLean/WOWII182_183.lean` | `proof182` |
| 183 | $L_s(G) + b(G) \ge \Delta(G^2) + 2\,\mathrm{rad}(G^2)$ | **true** | `WowiiLean/WOWII182_183.lean` | `proof183` |

Notation: $\gamma_2$ is the 2-domination number, $\mu$ the matching number, $N(S)$ the open
neighbourhood of $S$, $A_2$ the set of vertices of degree 2, $A_\delta$ the set of vertices of
minimum degree, $L_s$ the maximum number of leaves of a spanning tree, $b$ the maximum order of an
induced bipartite subgraph, $\alpha$ the independence number, $\sigma$ the second smallest degree,
$G^2$ the square of $G$, and $B(G^2)$ the set of vertices of maximum eccentricity in $G^2$.

Each file imports the corresponding statement from formal-conjectures, so the definitions are
exactly those of the pinned commit. The repository depends on formal-conjectures at that commit.

### The counterexample to 392e

Vertices `0` to `19`, 27 edges:

```
0-1 0-2 0-5 1-3 1-4 2-3 2-4 3-5 4-6 5-7 6-8 7-8 8-18
9-10 9-11 9-14 10-12 10-13 11-12 11-13 12-14 13-15 14-16 15-17 16-17 17-18 18-19
```

It consists of two copies of a 9-vertex block (`0`–`8` and `9`–`17`), a hub `18` joined to
`8` and `17`, and a pendant vertex `19` joined to `18`. It is connected. Its vertices of degree 2
are `6, 7, 15, 16`, whose open neighbourhood is `{4, 5, 8, 13, 14, 17}`, an independent set.
The only vertex of minimum degree is `19`. The Lean proof establishes $\gamma_2 \ge 11$,
$\mu(G) \le 9$ and $\mu(G[N(A_2)]) = 0$, so the right-hand side is at most $10 < 11$.

The formalisation in formal-conjectures uses the open neighbourhood $N(A_2)$, as does the
register's definition 46 ("the set of vertices of G that are adjacent to at least one vertex of S").
The counterexample also works for $N(A_2) \setminus A_2$, but not for the closed neighbourhood
$N[A_2]$.

## Verification

Requires [elan](https://github.com/leanprover/elan). From a fresh clone:

```bash
git clone https://github.com/seryn33/wowii-lean
cd wowii-lean
lake exe cache get   # optional: download prebuilt Mathlib oleans
lake build
```

`lake build` prints the axioms of each theorem. Expected output:

```
'proof177' depends on axioms: [propext, Classical.choice, Quot.sound]
'Family392e.family' depends on axioms: [propext, Classical.choice, Quot.sound]
'proof183' depends on axioms: [propext, Classical.choice, Quot.sound]
'proof182' depends on axioms: [propext, Classical.choice, Quot.sound]
'disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To check that each theorem has exactly the type of the statement in formal-conjectures (or its
negation for 392e), run `lake env lean Audit.lean`. It declares

```lean
theorem audit177.{u} : type_of% @WrittenOnTheWallII.GraphConjecture177.conjecture177.{u} := @proof177.{u}
```

and likewise for 182 and 183, and

```lean
theorem audit392e : ¬ (type_of% @WrittenOnTheWallII.GraphConjecture392e.conjecture392e.{0}) := disproof.{0}
```

so the Lean kernel itself checks that the types agree.

To replay the compiled proofs through the Lean kernel, use `leanchecker`, which is built into the
Lean toolchain from v4.28.0 (it replaces the former lean4checker repository):

```bash
lake env leanchecker WowiiLean.WOWII177
lake env leanchecker WowiiLean.WOWII182_183
lake env leanchecker WowiiLean.WOWII392e
lake env leanchecker WowiiLean.WOWII392eFamily
```

No `sorry`, no `native_decide`, no added axiom.

## Status and prior work

We do not claim priority for any of these results.

Checked on 16 and 17 December 2026 (Paris time):

- **WOWII register** (online register at
  <https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html>, files last
  modified 14 December 2026): all four statements are listed as `open`, with substatus
  `pendingreview`.
  - 177: "Nov 20, 2026. Riku Sakaguchi sent an AI assisted proof that I have not reviewed".
    The register also notes that Waller proved $L_s(G) + b(G) \ge 2\alpha(G) + 1$.
  - 182: "Dec. 4, 2026 Mark Claf submitted a candidate proof which I have not yet reviewed."
  - 183: "On Nov. 26, 2026 Mattia Calzavara submitted an AI assisted proof. I have not yet reviewed it."
  - 392e: "On Nov. 28, 2026 Yuval Dobzinski submitted a counterexample which I have not yet reviewed."
- **Preprint:** Barlas Ardıç, *Leaves, induced bipartite subgraphs and the square of a graph: a proof
  of Graffiti.pc Conjecture 183*, Zenodo, 30 November 2026,
  [doi:10.5281/zenodo.24696228](https://doi.org/10.5281/zenodo.24696228).
- **Unreviewed web page:** "Extremal Combinatorics Lab"
  (<https://extremal-combinatorics-lab-650ebf.gitlab.io/>, dated 1 December 2026) claims informal
  proofs of 177, 182 and 183, and discusses 392e under two readings of $N(A_2)$. We checked its
  four 392e witnesses against the formal-conjectures statement: none of them violates it.
- **formal-conjectures:** at commit `e7cc25ef` (16 December 2026, 15:03 Paris time), the latest commit
  on `main` at the time of checking, the four statements are tagged `research open`. No open or
  closed pull request found by searching the repository settles 177, 182, 183 or 392e. PR #10155
  (closed, not merged) concerns only the minimum-degree-3 variant of 392e.
- **lefttosolve.com:** the four statements are not listed there (checked 16 December 2026, evening).

The contributions of this repository are Lean 4 kernel-checked proofs of the statements as
formalised in formal-conjectures, and an explicit counterexample to the formal statement of 392e.
Whether these are the first formal proofs or the first machine-checked counterexample has not been
established.

## Licence

Apache License 2.0, see `LICENSE` and `NOTICE`. The statements and definitions used here come
from google-deepmind/formal-conjectures (Apache License 2.0), imported as a dependency and not
modified.
