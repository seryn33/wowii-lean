# wowii-lean

Lean 4 proofs of WOWII conjectures 177, 182 and 183, and a Lean 4 disproof of WOWII conjecture 392e.
Later batches add further WOWII results (Wave 2) and, in FC-3, a radius bound and a finite
reduction for the honeycomb array conjecture of arXiv:0911.2384 (see the sections below).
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

## Wave 2 (FC-2): independent Lean 4 formalizations and partial reductions

This section adds a second batch of Lean 4 files, produced with substantial assistance from AI
models under the author's supervision and checked independently on 17 December 2026. They are
published as complementary work. **None of the eight settled statements below is claimed as a new
result**: each had already been settled publicly before this batch was produced, and the earlier
work is credited in the table. The partial reductions do not settle the conjectures they concern.

All files are in `wave2/` and import the statements of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at the
same commit as Wave 1, `e7cc25ef7907e85531f9d50f775cf9f341359c46`. They are unchanged copies of
the delivered files.

### Verification of Wave 2

- 19 Lean 4 files, recompiled from scratch against formal-conjectures `e7cc25ef` with Lean
  `v4.34.1`.
- `leanchecker -v` exits with code 0 on all 19 files.
- `#print axioms`: 417 theorems and lemmas in total. 416 depend only on the standard axioms
  `propext`, `Classical.choice` and `Quot.sound` (12 of them only on `propext` and
  `Quot.sound`), and 1 depends on no axiom. No `sorry`, no `admit`, no `native_decide`.
- Type check: for each of the 8 settled statements, an `audit` theorem in
  `wave2/AuditWave2WOWII.lean` or `wave2/AuditWave2Arxiv.lean` states that the delivered theorem
  has definitionally the type of the formal-conjectures statement, or of its negation for the
  three disproofs. The three disproofs are checked at every universe level. All 8 audit theorems
  compile and depend only on the standard axioms.
- The three counterexamples (WOWII 392f, 395a, 399c) were recomputed independently in C++ by
  exhaustive enumeration, from graphs rebuilt from the Lean adjacency lists:
  `wave2/checks/check_fc2_counterexamples.cpp`. Output:

```
392f n=31 connected=1 mindeg=1 |Ad|=2 gamma2=17 mu=14 mu(N(A2))=0 |X|=2 rhs=16 -> VIOLATION
395a n=33 connected=1 mindeg=1 mode degree=1 |M|=14 gamma2=24 mu(V-Ad)=9 mu(N(A2))=0 rhs=23 -> VIOLATION
399c n=13 connected=1 WP=7 |M|=1 gamma2=7 rhs=6.6667 -> VIOLATION
```

### Eight settled statements: independent formalizations, not novel discoveries

| Statement | Result formalized here | File | Theorem | Earlier public work |
|---|---|---|---|---|
| WOWII 137 | proof | `wave2/WOWII_137_proof.lean` | `FC137.proof137` | WOWII register: proof submitted 24 November 2026, pending review; [PR #10389](https://github.com/google-deepmind/formal-conjectures/pull/10389) and [PR #10675](https://github.com/google-deepmind/formal-conjectures/pull/10675) |
| WOWII 157 | proof | `wave2/WOWII_157_proof.lean` | `FC157.proof157` | WOWII register: proof submitted 25 November 2026, pending review; [PR #10484](https://github.com/google-deepmind/formal-conjectures/pull/10484) |
| WOWII 169 | proof | `wave2/WOWII_169_proof.lean` | `FC169.proof169` | WOWII register: proof submitted 25 November 2026, pending review; [PR #10489](https://github.com/google-deepmind/formal-conjectures/pull/10489) |
| WOWII 392f | disproof: counterexample on 31 vertices, $\gamma_2 = 17 > 16$ | `wave2/WOWII_392f_disproof.lean` | `Family392f.disproof`, `Family392f.family` | [PR #10388](https://github.com/google-deepmind/formal-conjectures/pull/10388) (12 December 2026), same 31-vertex counterexample from the same $9m+4$ family |
| WOWII 395a | disproof: counterexample on 33 vertices, $\gamma_2 = 24 > 23$ | `wave2/WOWII_395a_disproof.lean` | `Counter395a.disproof` | WOWII register: counterexample submitted 28 November 2026; [PR #10613](https://github.com/google-deepmind/formal-conjectures/pull/10613) (15 December 2026), same 33-vertex graph |
| WOWII 399c | disproof: counterexample on 13 vertices, $\gamma_2 = 7 > 20/3$ | `wave2/WOWII_399c_disproof.lean` | `Counter399c.disproof` | [issue #10208](https://github.com/google-deepmind/formal-conjectures/issues/10208) (11 December 2026) and [PR #10437](https://github.com/google-deepmind/formal-conjectures/pull/10437) (13 December 2026), with an 11-vertex counterexample (PALOMAR-2026-12-13-000030) |
| arXiv:2603.16004, `reverse_strategy_wins` | proof, explicit threshold $n_0 = 2k + 16^k + 1$ | `wave2/Arxiv_2603_16004_reverse_proof.lean` | `FC2Permutation.proof_reverse_strategy_wins` | Jon McBee, Zenodo, 28 November 2026, [doi:10.5281/zenodo.24662322](https://doi.org/10.5281/zenodo.24662322), Lean 4 proof with the sharper quartic threshold $k + (k^2 - 1)^2 + 1$, submitted as [lefttosolve2/open-math-agents PR #33812](https://github.com/lefttosolve2/open-math-agents/pull/33812) |
| arXiv:2603.16004, `second_player_wins` | proof, explicit threshold $n_0 = 2k + 16^k + 1$ | `wave2/Arxiv_2603_16004_second_proof.lean` | `FC2PermutationSecond.proof_second_player_wins` | same as above |

### Partial reductions: verified, but the conjectures remain open

These files prove special cases, sufficient criteria or reductions. None of them proves or
disproves the corresponding conjecture.

| WOWII | What is proved | Files | Main theorems |
|---|---|---|---|
| 180 | the conjecture for connected graphs in which some vertex maximizing the largest even distance is at distance at most 3 from every vertex (`shallow`), plus sufficient certificate, expansion and replacement criteria | `wave2/WOWII_180_reduction.lean`, `wave2/WOWII_180_expansion.lean`, `wave2/WOWII_180_replace.lean`, `wave2/WOWII_180_square.lean`, `wave2/WOWII_180_terminal.lean`, `wave2/WOWII_180_weak.lean` | `FC2Growth.shallow`, `FC2Growth.sufficient`, `FC2Growth.certificate`, `FC2Hall.expansion180`, `FC2Replace.replace180`, `FC2Square.square180`, `FC2Terminal.terminal180`, `FC2Weak.weak180` |
| 384b | a finite reduction: any counterexample contains, as an induced subgraph, a connected counterexample on 3 to 45 vertices; hence the statement for all connected graphs on more than 2 vertices follows from the statement for connected graphs on 3 to 45 vertices (`finiteClaim`) | `wave2/WOWII_384b_reduction.lean`, `wave2/WOWII_384b_partial_cut.lean` | `FC384b.order_reduction`, `FC384b.of_finite`, `Paint384b.partial_cut` |
| 298 | the conjectured bound when the minimum degree is at least 3 (`minDegree298`), and when a set $P$ satisfying the stated domination and counting conditions exists (`partial298`) | `wave2/WOWII_298_reduction.lean` | `FC298.minDegree298`, `FC298.partial298` |
| 389a | conditional bounds: the conjectured inequality holds under explicit numerical conditions on $n$, the degree multiplicity $M$ and the degree sequence | `wave2/WOWII_389a_reduction.lean` | `FC389a.rankCase`, `FC389a.ceilCase`, `FC389a.divisibleCase`, `FC389a.floorCase` |
| 190 | bounds on the diameter and the order of graphs satisfying $(L_s + 1)/2 \le \sigma$, for instance diameter at most 11 and order at most 79 when $\sigma = 3$ | `wave2/WOWII_190_reduction.lean` | `FC190.diam_limit`, `FC190.order_limit`, `FC190.sigmaThree`, `FC190.sigmaFour` |

### Building Wave 2

Wave 2 is the library `Wave2` in `lakefile.toml`, whose roots are the 19 delivered files and the
two audit files. It is not a default target, so `lake build` still builds Wave 1 only.

```bash
lake build Wave2
lake env lean wave2/AuditWave2WOWII.lean
lake env lean wave2/AuditWave2Arxiv.lean
```

To replay a compiled Wave 2 file through the kernel, for example:

```bash
lake env leanchecker WOWII_392f_disproof
```

The C++ check of the counterexamples:

```bash
c++ -O2 -std=c++17 -o check_fc2 wave2/checks/check_fc2_counterexamples.cpp && ./check_fc2
```

## FC-3: honeycomb arrays, the radius bound $r \le 41$ and a finite reduction

This section adds a third batch, produced with substantial assistance from AI models under the
author's supervision and checked independently on 17 December 2026. It concerns
`Arxiv.«0911.2384».honeycomb_array_conjecture` in formal-conjectures (same pinned commit
`e7cc25ef`, file `FormalConjectures/Arxiv/0911.2384/HoneycombArrays.lean`, tagged
`research open`), which formalises Conjecture 1 of S. R. Blackburn, A. Panoui, M. B. Paterson and
D. R. Stinson, [Honeycomb arrays](https://arxiv.org/abs/0911.2384) (arXiv:0911.2384, 2009;
Electron. J. Combin. 17 (2010) R172, [doi:10.37236/444](https://doi.org/10.37236/444)):
*there are exactly twelve honeycomb arrays up to symmetry.* **The conjecture remains open; nothing
here settles it.**

In formal-conjectures a honeycomb array of radius $r$ is a set $A$ of $2r+1$ integer triples with
$x+y+z=0$, each coordinate taking every value in $[-r, r]$, and all differences of ordered pairs of
distinct points distinct (`IsHoneycomb r A`); `orbit A` is the set of images of $A$ under the twelve
symmetries (coordinate permutations, with or without a global sign change).

### What is proved in Lean

| Result | Lean theorem (file `fc3/Honeycomb_reduction.lean`, namespace `FC3Honey`) |
|---|---|
| every honeycomb array has radius $r \le 41$, i.e. at most 83 dots (intermediate steps: $r \le 145$, then $r \le 43$) | `tight_bound` (`coarse_bound`, `radius_bound`, `reject42` to `reject145`) |
| there are finitely many orbits | `finite_family` |
| the twelve known arrays are honeycomb arrays in twelve distinct orbits, so there are at least twelve orbits | `lower_bound` |
| every array of radius $0$ to $3$ lies in the orbit of a known array (none of radius 2) | `early_classification` |
| the conjecture is **equivalent** to a finite check: for $4 \le r \le 41$, every honeycomb array in the explicit row-by-row enumeration `parts r (rows r)` lies in one of the twelve known orbits | `reduction` |

`fc3/AuditFC3Honey.lean` restates these results with the definitions of formal-conjectures only;
in `audit_reduction` the left-hand side is `type_of% @honeycomb_array_conjecture` itself.

Method: an additive-energy argument with the translates of a smaller hexagon gives $r \le 145$;
the radii 42 to 145 are then excluded one by one by integer certificates (dual weights on rows,
then a discrete bound for integer multiplicities) checked by the kernel with `decide +kernel`.
The long hexadecimal literals in the file are these certificates; a numeric literal cannot be
split across lines, so 109 lines exceed 100 characters.

### What is not proved in Lean

- **Radius 41.** An integer certificate excluding $r = 41$ was found and checked outside Lean
  (exact integer arithmetic in Python). It is not formalised, so the Lean bound is $r \le 41$, not
  $r \le 40$.
- **Radii 4 to 41.** The finite check left by `reduction` is not done. An exhaustive C++
  enumeration (outside Lean) found only the twelve known orbits for $r \le 13$; this agrees with the
  2009 paper, which already states that the list of honeycomb arrays of radius 13 or less is
  complete. That classification up to radius 13 is therefore **not new**, and the Lean
  classification covers only $r \le 3$.

### Prior work and novelty

- The bound quoted in the 2009 paper is $r \le 643$, from S. R. Blackburn, T. Etzion,
  K. M. Martin and M. B. Paterson, *Two-dimensional patterns with distinct differences:
  constructions, bounds and maximal anticodes* ([arXiv:0811.3832](https://arxiv.org/abs/0811.3832),
  Corollary 12: no honeycomb array with $m \ge 1289$ dots). K. Drakakis, *Open problems in Costas
  arrays* ([arXiv:1102.5727](https://arxiv.org/abs/1102.5727), 2011, section 8.2, Problem 24)
  quotes the same bound and asks to enumerate all honeycomb arrays.
- A search on 17 December 2026 (arXiv, Crossref, OpenAlex and Semantic Scholar citations of the
  2009 paper, GitHub, OEIS, MathOverflow, formal-conjectures issues and pull requests) found no
  published bound better than $r \le 643$ and no Lean formalisation of these results.
- The PhD thesis of A. Panoui, *Wide-Sense Fingerprinting Codes and Honeycomb Arrays* (Royal
  Holloway, University of London, 2012) could not be read (the full text requires a login), so it
  may contain stronger results. **We do not claim priority** for any of the results above.

### Verification of FC-3

- Lean `v4.34.1`, formal-conjectures `e7cc25ef`, built from a fresh clone.
- `lake build FC3`: exit code 0, no warning; `Honeycomb_reduction` takes about 280 s
  (about 290 s with `LEAN_NUM_THREADS=1`).
- `lake env leanchecker -v Honeycomb_reduction` and `lake env leanchecker -v AuditFC3Honey`:
  exit code 0.
- `#print axioms` (in `AuditFC3Honey.lean`) of `coarse_bound`, `radius_bound`, `tight_bound`,
  `finite_family`, `lower_bound`, `early_classification`, `reduction` and the five `audit_`
  theorems: only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no `admit`,
  no `native_decide`, no added axiom.
- Options: some declarations raise `maxHeartbeats` (to 1200000, 1500000 or 3000000) and two
  regions set `maxRecDepth 8192`.
- Both files are Lean modules (`module`, `public import`).

### Building FC-3

FC-3 is the library `FC3` in `lakefile.toml` (`srcDir = "fc3"`). It is not a default target.

```bash
lake build FC3
lake env leanchecker -v Honeycomb_reduction
lake env leanchecker -v AuditFC3Honey
```

`lake build FC3` prints the axioms of every main theorem while building `AuditFC3Honey`.

## Licence

Apache License 2.0, see `LICENSE` and `NOTICE`. The statements and definitions are imported
unmodified as a dependency on google-deepmind/formal-conjectures (Apache License 2.0). One lemma
(`matching_card_bound`, in `WowiiLean/WOWII392e.lean` and `WowiiLean/WOWII392eFamily.lean`) is
adapted from that project; the modified files carry a notice of the change, see `NOTICE`.
