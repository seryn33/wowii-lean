# wowii-lean

Lean 4 proofs of WOWII conjectures 177, 182 and 183, and a Lean 4 disproof of WOWII conjecture 392e.
*Written on the Wall II* (WOWII) is the list of conjectures produced by Graffiti.pc, maintained by
E. DeLaViña. The statements are those of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
at commit `e7cc25ef7907e85531f9d50f775cf9f341359c46`.

Author: Samuel De Queiroz (Prompt ID). The proofs and the counterexample search were produced
with substantial assistance from AI models, under the author's supervision.

## Results

In formal-conjectures, all four statements quantify over a finite vertex type with decidable
equality; `Nontrivial` (at least two vertices) is assumed for 177, 182 and 183.

| WOWII | Statement, with the hypotheses of the Lean statement | Result | File | Theorem |
|---|---|---|---|---|
| 392e | For connected $G$ with more than 2 vertices, $\gamma_2(G) \le \mu(G) + \mu(G[N(A_2)]) + \lvert A_d \rvert$ | **false** for the formal statement: counterexample on 20 vertices | `WowiiLean/WOWII392e.lean` | `disproof` |
| 392e | same | for every $r \ge 2$, a connected graph on $9r+2$ vertices with $\gamma_2 \ge$ (right-hand side) $+\,(r-1)$ | `WowiiLean/WOWII392eFamily.lean` | `Family392e.family` |
| 177 | For connected $G$ on at least 2 vertices, $L_s(G) + b(G) \ge 2\alpha(G) + \sigma(G)$ | **true** | `WowiiLean/WOWII177.lean` | `proof177` |
| 182 | For connected $G$ on at least 2 vertices, $L_s(G) + b(G) \ge \Delta(B(G^2)) + \mathrm{diam}(G)$ | **true** | `WowiiLean/WOWII182_183.lean` | `proof182` |
| 183 | For connected $G$ on at least 2 vertices, $L_s(G) + b(G) \ge \Delta(G^2) + 2\,\mathrm{rad}(G^2)$ | **true** | `WowiiLean/WOWII182_183.lean` | `proof183` |

Notation, following the definitions of formal-conjectures and of the WOWII register:

- $\gamma_2$ (`kDominationNumber 2`): the 2-domination number, the minimum size of a set $D$ such
  that every vertex outside $D$ has at least two neighbours in $D$ (register definition 90).
- $\mu$ (`matchingNumber`): the matching number (register definition 2).
- $N(S)$: the set of vertices adjacent to at least one vertex of $S$ (register definition 46).
- $A_2$: the vertices of degree 2. $A_d$ (written $A_\delta$ in the register): the vertices of minimum degree.
- $L_s$ (`Ls`): the maximum number of leaves of a spanning tree (register definition 1).
- $b$ (`b`): the maximum order of an induced bipartite subgraph (register definition 15).
- $\alpha$ (`indepNum`): the independence number.
- $\sigma$ (`secondSmallestDegree`): the second entry of the degree sequence sorted in nondecreasing
  order, repetitions included.
- $G^2$ (`graphSquare`): the square of $G$. $\Delta$ is the maximum degree.
- $B(G^2)$ (`maxEccentricityVertices`): the vertices of maximum eccentricity in $G^2$.
  $\Delta(B(G^2))$ is the largest degree, measured in $G^2$, of a vertex of $B(G^2)$.

Each file imports the corresponding statement from formal-conjectures, so the definitions are
those of the pinned commit. The repository depends on formal-conjectures at that commit.


The Lean statement of the family theorem is:

```lean
theorem family (r : ℕ) (hr : 2 ≤ r) :
    (G r).Connected ∧ Fintype.card (V r) = 9 * r + 2 ∧
    let H := G r
    let Ad := Finset.univ.filter fun v => H.degree v = H.minDegree
    let A2 := Finset.univ.filter fun v => H.degree v = 2
    let N : Finset (V r) → Finset (V r) := fun S => Finset.univ.filter fun v => ∃ u ∈ S, H.Adj u v
    H.matchingNumber + (H.induce (↑(N A2) : Set (V r))).matchingNumber + Ad.card +
      ((r : ℝ) - 1) ≤ H.kDominationNumber 2
```

### The counterexample to 392e

Vertices `0` to `19`, 27 edges:

```
0-1 0-2 0-5 1-3 1-4 2-3 2-4 3-5 4-6 5-7 6-8 7-8 8-18
9-10 9-11 9-14 10-12 10-13 11-12 11-13 12-14 13-15 14-16 15-17 16-17 17-18 18-19
```

It consists of two copies of a 9-vertex block (`0`–`8` and `9`–`17`), a hub `18` joined to
`8` and `17`, and a pendant vertex `19` joined to `18`. It is connected. Its vertices of degree 2
are `6, 7, 15, 16`, whose neighbourhood $N(A_2)$ is `{4, 5, 8, 13, 14, 17}`, an independent set.
The only vertex of minimum degree is `19`. The Lean proof establishes $\gamma_2 \ge 11$,
$\mu(G) \le 9$ and $\mu(G[N(A_2)]) = 0$, so the right-hand side is at most $10 < 11$.

For information (not formalised): $\gamma_2 = 11$, since $\{1, 2, 5, 6, 8, 10, 11, 14, 15, 17, 19\}$
is 2-dominating, which combined with the Lean bound gives the equality, and $\mu(G) = 9$, since $\{18\text{-}19, 0\text{-}1, 2\text{-}3, 4\text{-}6, 7\text{-}8, 9\text{-}10, 11\text{-}12, 13\text{-}15, 16\text{-}17\}$ is a matching, which combined with the Lean bound gives the equality.

The formalisation in formal-conjectures uses $N(A_2)$ as defined in register definition 46.
Since $N(A_2)$ is disjoint from $A_2$ in this graph, the counterexample also works for
$N(A_2) \setminus A_2$. It does not work for the closed neighbourhood $N[A_2]$: there the induced
subgraph consists of two paths on 5 vertices, $\mu = 4$, and the right-hand side is $14 \ge 11$.
"False" above therefore refers to the formal statement and to these readings; whether Graffiti.pc
intended another reading is a separate question.

## Verification

Requires [elan](https://github.com/leanprover/elan). `lean-toolchain` and `lake-manifest.json`
are committed and pin Lean `v4.34.1` and formal-conjectures `e7cc25ef`. Do not run `lake update`,
which could change the manifest.

```bash
git clone https://github.com/seryn33/wowii-lean
cd wowii-lean
lake exe cache get   # optional: download prebuilt Mathlib oleans
lake build
lake build Audit
lake env lean Audit.lean
```

`Audit.lean` prints the axioms of each theorem. Expected output (in some order):

```
'proof177' depends on axioms: [propext, Classical.choice, Quot.sound]
'proof182' depends on axioms: [propext, Classical.choice, Quot.sound]
'proof183' depends on axioms: [propext, Classical.choice, Quot.sound]
'disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Family392e.family' depends on axioms: [propext, Classical.choice, Quot.sound]
'audit177' depends on axioms: [propext, Classical.choice, Quot.sound]
'audit182' depends on axioms: [propext, Classical.choice, Quot.sound]
'audit183' depends on axioms: [propext, Classical.choice, Quot.sound]
'audit392e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`Audit.lean` also checks that each theorem has the type of the statement in formal-conjectures
(or its negation for 392e). It declares

```lean
theorem audit177.{u} : type_of% @WrittenOnTheWallII.GraphConjecture177.conjecture177.{u} := @proof177.{u}
```

and likewise for 182 and 183, and

```lean
theorem audit392e : ¬ (type_of% @WrittenOnTheWallII.GraphConjecture392e.conjecture392e.{0}) := disproof.{0}
```

The kernel checks that the types agree (definitionally). `audit392e` refutes the statement at
universe 0, which is enough to refute the universe-polymorphic statement, and `audit392e_all` repeats the check for every universe; `disproof` itself is stated
for every universe.

To replay the compiled proofs through the Lean kernel, use `leanchecker`, which is built into the
Lean toolchain from v4.28.0 and replaces the former
[lean4checker](https://github.com/leanprover/lean4checker) repository:

```bash
lake env leanchecker WowiiLean.WOWII177
lake env leanchecker WowiiLean.WOWII182_183
lake env leanchecker WowiiLean.WOWII392e
lake env leanchecker WowiiLean.WOWII392eFamily
lake env leanchecker Audit
```

No `sorry`, no `native_decide`, no added axiom.

## Status and prior work

We do not claim priority for any of these results.

Checked on 16 and 17 December 2026 (Paris time):

- **WOWII register** (online register at
  <https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html>; HTTP header
  `Last-Modified: Mon, 14 Dec 2026 17:45:49 GMT` on `files/comments.json`, fetched 17 December 2026
  at 00:01 Paris time; the sha256 of the files fetched at that time are listed below): all four statements are listed as
  `open`, with substatus `pendingreview`.
  - 177: "Nov 20, 2026.  Riku Sakaguchi sent an AI assisted proof that I have not reviewed, so I list this as pending review."
    The register also notes that Waller proved $L_s(G) + b(G) \ge 2\alpha(G) + 1$.
  - 182: "Dec. 4, 2026 Mark Claf submitted a candidate proof which I have not yet reviewed."
  - 183: "Nov. 28, 2026. On Nov. 26, 2026 Mattia Calzavara submitted an AI assisted proof. I have not yet reviewed it."
  - 392e: "Nov. 29, 2026. On Nov. 28, 2026 Yuval Dobzinski submitted a counterexample which I have not yet reviewed."
- **Preprint:** Barlas Ardıç, *Leaves, induced bipartite subgraphs and the square of a graph: a proof
  of Graffiti.pc Conjecture 183*, Zenodo, 30 November 2026,
  [doi:10.5281/zenodo.24696228](https://doi.org/10.5281/zenodo.24696228).
- **Unreviewed web page:** "Extremal Combinatorics Lab"
  (<https://extremal-combinatorics-lab-650ebf.gitlab.io/>, dated 1 December 2026) claims informal
  proofs of 177, 182 and 183, and discusses 392e under two readings of $N(A_2)$. Checked against the
  formal-conjectures statement, `checks/check_ecl_392e_witnesses.py` (standard library only)
  finds that none of the four 392e witnesses listed in its section 392e-Def66 is a counterexample; its output is in
  `checks/check_ecl_392e_witnesses.out`.
- **formal-conjectures:** the four statements are tagged `research open` at commit `e7cc25ef`
  (16 December 2026, 15:03 Paris time) and are unchanged at `a7990fd9`, the head of `main` on
  17 December 2026 at 00:50 Paris time. No open or closed pull request found by searching the
  repository settles 177, 182, 183 or 392e. [PR #10155](https://github.com/google-deepmind/formal-conjectures/pull/10155)
  (closed, not merged) states that it adds solved minimum-degree-3 variants of 392e and 395a and
  that the main statements stay open.

The contributions of this repository are Lean 4 kernel-checked proofs of the statements as
formalised in formal-conjectures, and an explicit counterexample to the formal statement of 392e.
Whether these are the first formal proofs or the first machine-checked counterexample has not been
established. The counterexample submitted to the register for 392e on 28 November 2026 is not
public, and may or may not coincide with the one given here.

Archive fingerprints (sha256) of the register files fetched on 17 December 2026 at 00:01 Paris time
from <https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/>. The files are
not redistributed here.

```
87e7f8707112a1383a33818fd7ce8da9b021908d5395966c4b9cf5b5fe4b33e2  wowii_comments.json
169361bf51a04d38be50644852ef079b754f2b638c1394b0bd9c81103831c3f1  wowii_conjectures.json
3939e996f49620ca3a59244f503f921a70fcfd297008afbf682c440b85ce2418  wowii_definitions.json
```

## Licence

Apache License 2.0, see `LICENSE` and `NOTICE`. The statements and definitions are imported
unmodified as a dependency on google-deepmind/formal-conjectures (Apache License 2.0). One lemma
(`matching_card_bound`, in `WowiiLean/WOWII392e.lean` and `WowiiLean/WOWII392eFamily.lean`) is
adapted from that project; the modified files carry a notice of the change, see `NOTICE`.
