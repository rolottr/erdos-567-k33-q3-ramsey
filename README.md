# Erdős problem 567 · The cube and K₃,₃

**Partial results in Lean 4 · v0.1.0**

Nicolas Fernando Martini · <nmartini.dev@gmail.com>

Parts **(i) Q₃** and **(ii) K₃,₃** of [Erdős problem 567](https://www.erdosproblems.com/567) remain open as of 30 December 2026. For each fixed graph $F$, the question asks whether a constant $c_F>0$ exists such that

$$R(F,H) \le c_F |E(H)|$$

for every finite simple graph $H$ without isolated vertices. Copies need only preserve edges. The constant may depend on $F$ and must work for all such $H$, including the empty graph.

**Brian Yu disproved part (iii) for H₅**, the graph obtained by subdividing one edge of K₄. His [paper and external Lean proof](https://github.com/spiderduckpig/erdos-567) give a superquadratic lower bound against cliques. That result is separate from the proofs here. We do not import or replay it.

## What the reductions give

Names below are relative to `Ramsey567`. The [catalogue](#theorem-catalogue) gives the full signatures and the axioms reported by Lean.

* **Both graphs.** [`Peel.K33_links` and `Peel.cube_links`](reductions/Reduction567.lean#L6964) show that it suffices to embed the target into the complement of a restricted host. Write $m=|E(H)|$. For fixed parameters the target must satisfy $A m \le d_H(v)^3$ for K₃,₃ or $A m^2 \le d_H(v)^5$ for Q₃ at every vertex. The host must also pass the degree, independence and retained-neighborhood conditions in [`LinkTest`](reductions/Reduction567.lean#L6924). A proof that every host passing these tests allows the embedding would settle the corresponding question affirmatively.
* **Mixed paths.** [`Blocks.mixed_budget`](blocks/Blocks.lean#L82) bounds the edge count of a K₃,₃-free graph using ordered two-edge paths whose edges have different block labels. [`Blocks.restricted`](blocks/Blocks.lean#L264) reduces part (ii) to hosts where every eligible block labeling produces more than $L N^2$ such paths, for any fixed natural number $L$ and host order $N$.
* **Block supports.** [`Support.support_pack`](blocks/Blocks.lean#L611) gives a linear embedding bound under a uniform linear block system with block size $b\ge 5$ and $N^{3/8}\le b\le N^{3/4}$. It assumes the blocks span cliques in an ambient graph in which copies of K₃,₃ are confined to individual blocks. The red graph must be K₃,₃-free and covered by the blocks.
* **Clique witnesses.** [`Blocks.shapeB`](blocks/Blocks.lean#L299) would disprove part (ii) given, for every positive integer $c$, a K₃,₃-free graph of order $N\ge c t^2$ with independence number less than $t$, for some $t\ge 2$. Constructing that family remains open. [`Fiber.symplectic`](blocks/Fiber.lean) explains a limitation of one approach. Under the stated Tits labeling, edge and injectivity hypotheses over a binary field of order $q=2^{2h+1}$, the graph has an independent set $S$ with $8|S|^2=q^3$.

## Reproduce the checks

On Linux with Bash, Git, Python 3.10+, GNU coreutils and [Elan](https://github.com/leanprover/elan), run from this directory

~~~sh
./verify.sh
~~~

Elan and Lake need network access on the first run. The script checks `SHA256SUMS`, scans the local Lean sources for proof gaps and unsafe shortcuts, fetches any missing Mathlib cache, builds both libraries, checks package revisions and replays all four modules with `leanchecker`. It then checks the target types, regenerates the signature and axiom reports in memory, compares them with this README and runs the five finite suites. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The reductions build emits deprecation and linter warnings on its pinned toolchain.

| Project | Lean | Mathlib commit | Modules |
| --- | --- | --- | --- |
| [Reductions](reductions/) | 4.36.0 | [fc4f59e5](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | Reduction567 |
| [Blocks](blocks/) | 4.34.1 | [d13f23b7](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612) | Core567, Blocks, Fiber |

The projects pin different versions and share some declarations under the same names. Build them in separate Lake environments. For example, run `(cd reductions && lake build)` to check only the first library.

### Statement correspondence

The opening definitions in each project are extracts with narrower imports from Google DeepMind's Formal Conjectures, pinned at [01fdb69a](https://github.com/google-deepmind/formal-conjectures/blob/01fdb69ae97b3672491f085c4d5196f2cfd5047f/FormalConjectures/ErdosProblems/567.lean) and [f8e3d459](https://github.com/google-deepmind/formal-conjectures/blob/f8e3d4595c56064d4e66dba2b7cffcbd6ae5ddee/FormalConjectures/ErdosProblems/567.lean), respectively. The [reference extracts](checks/upstream.json) contain the declarations and SHA-256 digests of the full upstream files. The two pins agree on all three files. The relevant types in namespace `Erdos567` are

~~~lean
theorem erdos_567.parts.i : IsRamseySizeLinear Q3
theorem erdos_567.parts.ii : IsRamseySizeLinear K33
~~~

The verifier compares definition text verbatim and checks by reflexivity that each local goal expands to the quantified Ramsey bound. The reductions project checks both goals and the blocks project checks part (ii). The open theorem bodies are never imported. These comparisons establish statement correspondence only. To recheck the full upstream files over the network after building, run `python3 checks/upstream.py --fetch`.

### Finite checks

Run `./checks/finite.sh` independently with Python's standard library. The suites check 14 explicit Ramsey witnesses, algebraic graph constructions, small block systems, quadrangle supports and Tits fibers. Each suite tests deliberately corrupted inputs and positive controls and compares the recomputed constants with committed data. A message beginning with `VIOLATION` during a negative control is expected. Each witness on $N$ vertices certifies a lower bound of $N+1$ for its specific graph pair. Finite tests alone give no asymptotic conclusion.

### Prior work and licensing

On 30 December 2026 [Erdős Ledger](https://erdosledger.com/problems/567) and [Erdős Problems AI](https://erdosproblems.ai/problems/567) listed the overall problem as open. [Erdős Problem a Day](https://erdosproblemaday.com/problem/567) records partial results, including the matching-target case. The [statement audits](https://github.com/BoltonBailey/formal-conjectures-ai-review/tree/main/audits/FormalConjectures/ErdosProblems/567) concern fidelity of the formalization. For the separate resolution of part (iii), see [Brian Yu's preprint](https://github.com/spiderduckpig/erdos-567).

Released under [Apache-2.0](LICENSE). The extracted definitions and reference text are copyright 2025–2026 The Formal Conjectures Authors, distributed under Apache-2.0. See [CITATION.cff](CITATION.cff) for attribution.

## Theorem catalogue

Each entry includes Lean's `#check` output with binder types and the axiom set obtained by `#print axioms`. The 288 declarations include private helpers and repeated foundational lemmas in the two independent projects. They are counted by module. Expand a name to inspect its hypotheses, conclusion and source.

<!-- Lean catalogue -->

### [Reduction567](reductions/Reduction567.lean) · 248 declarations

<details>
<summary><code>Ramsey567.extend</code> · private</summary>

[Source](reductions/Reduction567.lean#L69)

~~~lean
Ramsey567.extend {V : Type} {G : SimpleGraph V} {a : ℕ} {s u : Finset V} {x : V} (hx : x ∈ s)
  (hu : ∀ y ∈ u, y ∈ s ∧ G.Adj x y) (p : Ramsey567.Patch G u a) : Ramsey567.Patch G s (a + 1)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.patch_or</code> · private</summary>

[Source](reductions/Reduction567.lean#L79)

~~~lean
Ramsey567.patch_or {V : Type} (G : SimpleGraph V) (a b : ℕ) (s : Finset V) (hs : 2 ^ (a + b) ≤ s.card) :
  Ramsey567.Patch G s a ∨ Ramsey567.Patch Gᶜ s b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.patch_copy</code> · private</summary>

[Source](reductions/Reduction567.lean#L107)

~~~lean
Ramsey567.patch_copy {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype W] {s : Finset V}
  (p : Ramsey567.Patch G s (Fintype.card W)) : H.IsContained G
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.threshold</code> · public</summary>

[Source](reductions/Reduction567.lean#L117)

~~~lean
Ramsey567.threshold {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) {n : ℕ} :
  G.graphRamsey H ≤ n ↔ ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.linear_iff</code> · public</summary>

[Source](reductions/Reduction567.lean#L132)

~~~lean
Ramsey567.linear_iff {V : Type} [Fintype V] (G : SimpleGraph V) :
  G.IsRamseySizeLinear ↔
    ∃ k,
      0 < k ∧
        ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [inst : DecidableRel H.Adj],
          (∀ (v : Fin n), 0 < H.degree v) →
            ∀ (C : SimpleGraph (Fin (k * H.edgeSet.ncard))), ¬G.IsContained C → H.IsContained Cᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.fits_independent</code> · public</summary>

[Source](reductions/Reduction567.lean#L161)

~~~lean
Ramsey567.fits_independent {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty V] {s : Finset W}
  {t : Finset V} (ht : Gᶜ.IsClique ↑t) (h : s.card ≤ t.card) : Ramsey567.Fits H G s
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.fits_top</code> · public</summary>

[Source](reductions/Reduction567.lean#L179)

~~~lean
Ramsey567.fits_top {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype W] [Fintype V] [DecidableRel H.Adj]
  [DecidableRel G.Adj] : Ramsey567.Fits H G Finset.univ ↔ H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.fits_insert</code> · public</summary>

[Source](reductions/Reduction567.lean#L187)

~~~lean
Ramsey567.fits_insert {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype W] [Fintype V] [DecidableRel H.Adj]
  [DecidableRel G.Adj] [DecidableEq W] {s : Finset W} {x : W} (hx : x ∉ s) (h : Ramsey567.Fits H G s) {d : ℕ}
  (hd : ∀ (v : V), G.degree v ≤ d) (room : s.card + (H.neighborFinset x ∩ s).card * d < Fintype.card V) :
  Ramsey567.Fits H G (insert x s)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.degree_mass</code> · public</summary>

[Source](reductions/Reduction567.lean#L234)

~~~lean
Ramsey567.degree_mass {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
  ∑ v, H.degree v = 2 * H.edgeSet.ncard
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.order_le</code> · public</summary>

[Source](reductions/Reduction567.lean#L238)

~~~lean
Ramsey567.order_le {W : Type} {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj] (h : ∀ (v : W), 0 < H.degree v) :
  Fintype.card W ≤ 2 * H.edgeSet.ncard
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.critical</code> · public</summary>

[Source](reductions/Reduction567.lean#L244)

~~~lean
Ramsey567.critical {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype W] [Fintype V] [DecidableRel H.Adj]
  [DecidableRel G.Adj] [Nonempty V] [DecidableEq W] (fail : ¬H.IsContained Gᶜ) {d : ℕ}
  (hd : ∀ (v : V), G.degree v ≤ d) :
  ∃ s,
    ¬Ramsey567.Fits H G s ∧
      s.Nonempty ∧
        (∀ x ∈ s, Fintype.card V < s.card + (H.neighborFinset x ∩ s).card * d) ∧
          s.card * (Fintype.card V + 1 - s.card) ≤ 2 * H.edgeSet.ncard * d
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.pack</code> · public</summary>

[Source](reductions/Reduction567.lean#L285)

~~~lean
Ramsey567.pack {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype W] [Fintype V] [DecidableRel H.Adj]
  [DecidableRel G.Adj] [Nonempty V] (h : ∀ (v : W), 0 < H.degree v) {d : ℕ} (hd : ∀ (v : V), G.degree v ≤ d)
  {t : Finset V} (ht : Gᶜ.IsClique ↑t)
  (room : 2 * H.edgeSet.ncard * d < (t.card + 1) * (Fintype.card V + 1 - 2 * H.edgeSet.ncard)) : H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.half</code> · public</summary>

[Source](reductions/Reduction567.lean#L306)

~~~lean
Ramsey567.half {V : Type} {G : SimpleGraph V} [Fintype V] [Nonempty V] (s : Finset V)
  (hu : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, G.Adj x y → G.Adj x z → y = z) : ∃ t, Gᶜ.IsClique ↑t ∧ s.card ≤ 2 * t.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.identity</code> · public</summary>

[Source](reductions/Reduction567.lean#L343)

~~~lean
Ramsey567.identity {E : Type} [Field E] (σ : E ≃+* E) (hσ : ∀ (x : E), σ (σ x) = x) (x y : E) :
  (1 + Ramsey567.nm σ x) * (1 + Ramsey567.nm σ y) - Ramsey567.nm σ (x + y) = Ramsey567.nm σ (1 - x * σ y)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.sheet</code> · public</summary>

[Source](reductions/Reduction567.lean#L353)

~~~lean
Ramsey567.sheet {V : Type} {G : SimpleGraph V} {E : Type} [Field E] (σ : E ≃+* E) [Fintype V] (p a : V → E)
  (inj : Function.Injective fun v => (p v, a v)) (adj : ∀ (x y : V), G.Adj x y → Ramsey567.nm σ (p x + p y) = a x * a y)
  [Nonempty V] (hσ : ∀ (x : E), σ (σ x) = x) (s : Finset V) (hs : ∀ x ∈ s, a x = 1 + Ramsey567.nm σ (p x)) :
  ∃ t, Gᶜ.IsClique ↑t ∧ s.card ≤ 2 * t.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.norm_degree</code> · public</summary>

[Source](reductions/Reduction567.lean#L375)

~~~lean
Ramsey567.norm_degree {V : Type} {G : SimpleGraph V} {E : Type} [Field E] (σ : E ≃+* E) [Fintype V] (p a : V → E)
  (inj : Function.Injective fun v => (p v, a v)) (adj : ∀ (x y : V), G.Adj x y → Ramsey567.nm σ (p x + p y) = a x * a y)
  [Fintype E] [DecidableRel G.Adj] (ha : ∀ (x : V), a x ≠ 0) (x : V) : G.degree x ≤ Fintype.card E
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.norm_pack</code> · public</summary>

[Source](reductions/Reduction567.lean#L387)

~~~lean
Ramsey567.norm_pack {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {E : Type} [Field E] (σ : E ≃+* E) [Fintype V]
  (p a : V → E) (inj : Function.Injective fun v => (p v, a v))
  (adj : ∀ (x y : V), G.Adj x y → Ramsey567.nm σ (p x + p y) = a x * a y) [Fintype E] [Nonempty V] [DecidableRel G.Adj]
  [Fintype W] [DecidableRel H.Adj] (hσ : ∀ (x : E), σ (σ x) = x) (ha : ∀ (x : V), a x ≠ 0) (s : Finset V)
  (hs : ∀ x ∈ s, a x = 1 + Ramsey567.nm σ (p x)) (large : Fintype.card E ≤ 2 * s.card) (h : ∀ (v : W), 0 < H.degree v)
  (size : 10 * H.edgeSet.ncard ≤ Fintype.card V) : H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.k33_iff</code> · public</summary>

[Source](reductions/Reduction567.lean#L409)

~~~lean
Ramsey567.k33_iff {V : Type} {G : SimpleGraph V} :
  Erdos567.K33.IsContained G ↔ ∃ a b, Function.Injective a ∧ Function.Injective b ∧ ∀ (i j : Fin 3), G.Adj (a i) (b j)
~~~

Axioms <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.bits_bij</code> · private</summary>

[Source](reductions/Reduction567.lean#L436)

~~~lean
Ramsey567.bits_bij : Function.Bijective Ramsey567.bits
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.opposite</code> · private</summary>

[Source](reductions/Reduction567.lean#L440)

~~~lean
Ramsey567.opposite (i j : Fin 4) : Erdos567.Q3.Adj (Ramsey567.bits (Sum.inl i)) (Ramsey567.bits (Sum.inr j)) ↔ i ≠ j
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.cube_iff</code> · public</summary>

[Source](reductions/Reduction567.lean#L445)

~~~lean
Ramsey567.cube_iff {V : Type} {G : SimpleGraph V} :
  Erdos567.Q3.IsContained G ↔ ∃ f, Function.Injective f ∧ ∀ (i j : Fin 4), i ≠ j → G.Adj (f (Sum.inl i)) (f (Sum.inr j))
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.edge_target</code> · public</summary>

[Source](reductions/Reduction567.lean#L472)

~~~lean
Ramsey567.edge_target : ∃ H x, ∀ (v : Fin 2), 0 < H.degree v
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.star_lower</code> · private</summary>

[Source](reductions/Reduction567.lean#L493)

~~~lean
Ramsey567.star_lower {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r k : ℕ} {x : V}
  (hx : r * k ≤ G.degree x) : k ^ r ≤ (Finset.filter (Ramsey567.Star G x) Finset.univ).card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.star_upper</code> · private</summary>

[Source](reductions/Reduction567.lean#L512)

~~~lean
Ramsey567.star_upper {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hf : Ramsey567.Thin G r)
  (a : Fin r → V) (hr : 0 < r) : {x | Ramsey567.Star G x a}.card < r
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.trim</code> · public</summary>

[Source](reductions/Reduction567.lean#L523)

~~~lean
Ramsey567.trim {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r k : ℕ} (hf : Ramsey567.Thin G r)
  (hr : 0 < r) (scale : 2 * r * Fintype.card V ^ r ≤ Fintype.card V * k ^ r) (hk : 0 < k) :
  ∃ s, Fintype.card V ≤ 2 * s.card ∧ ∀ v ∈ s, G.degree v < r * k
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.comap_mono</code> · public</summary>

[Source](reductions/Reduction567.lean#L560)

~~~lean
Ramsey567.comap_mono {V W : Type} (G : SimpleGraph V) {f : W → V} (hi : Function.Injective f) :
  (SimpleGraph.comap f G).IsContained G ∧ (SimpleGraph.comap f G)ᶜ.IsContained Gᶜ
~~~

Axioms <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.thin33</code> · public</summary>

[Source](reductions/Reduction567.lean#L564)

~~~lean
Ramsey567.thin33 {V : Type} {G : SimpleGraph V} (h : ¬Erdos567.K33.IsContained G) : Ramsey567.Thin G 3
~~~

Axioms <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.thinCube</code> · public</summary>

[Source](reductions/Reduction567.lean#L567)

~~~lean
Ramsey567.thinCube {V : Type} {G : SimpleGraph V} (h : ¬Erdos567.Q3.IsContained G) : Ramsey567.Thin G 4
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.edges_mono</code> · private</summary>

[Source](reductions/Reduction567.lean#L579)

~~~lean
Ramsey567.edges_mono {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W] [DecidableRel G.Adj]
  [DecidableRel H.Adj] (h : H.IsContained G) : H.edgeSet.ncard ≤ G.edgeSet.ncard
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.restrict_target</code> · private</summary>

[Source](reductions/Reduction567.lean#L585)

~~~lean
Ramsey567.restrict_target {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W] [Nonempty V]
  [DecidableRel H.Adj] [DecidableEq W] {s : Finset W} (bad : ¬Ramsey567.Fits H G s) :
  ∃ K x,
    K.edgeSet.ncard ≤ H.edgeSet.ncard ∧
      ¬K.IsContained Gᶜ ∧ ∀ (i : Fin s.card), ∃ x_1 ∈ s, (H.neighborFinset x_1 ∩ s).card ≤ K.degree i
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.test_of_linear</code> · public</summary>

[Source](reductions/Reduction567.lean#L633)

~~~lean
Ramsey567.test_of_linear {U : Type} {F : SimpleGraph U} [Fintype U] {r A s : ℕ} (h : F.IsRamseySizeLinear) :
  Ramsey567.DenseTest F r A s
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.choose_scale</code> · private</summary>

[Source](reductions/Reduction567.lean#L648)

~~~lean
Ramsey567.choose_scale {r N : ℕ} (hr : 0 < r) (hn : 0 < N) :
  ∃ k, 0 < k ∧ 2 * r * N ^ r ≤ N * k ^ r ∧ N * k ^ r ≤ 2 ^ r * (2 * r * N ^ r)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.force_degree</code> · private</summary>

[Source](reductions/Reduction567.lean#L675)

~~~lean
Ramsey567.force_degree {r k N m A d : ℕ} (hr : 0 < r) (hn : 0 < N) (hu : N * k ^ r ≤ 2 ^ r * (2 * r * N ^ r))
  (hm : Ramsey567.factor r * A * m ≤ N) (h : N < 4 * r * k * d) : 0 < d ∧ A * m ≤ d ^ r
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.dense_reduction</code> · public</summary>

[Source](reductions/Reduction567.lean#L696)

~~~lean
Ramsey567.dense_reduction {U : Type} [Fintype U] (F : SimpleGraph U) (r A : ℕ) (hr : 0 < r)
  (hf : ∀ {V : Type} {G : SimpleGraph V}, ¬F.IsContained G → Ramsey567.Thin G r) :
  F.IsRamseySizeLinear ↔ Ramsey567.DenseTest F r A
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.K33_reduction</code> · public</summary>

[Source](reductions/Reduction567.lean#L752)

~~~lean
Ramsey567.K33_reduction (A : ℕ) : Erdos567.K33.IsRamseySizeLinear ↔ Ramsey567.DenseTest Erdos567.K33 3 A
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Q3_reduction</code> · public</summary>

[Source](reductions/Reduction567.lean#L755)

~~~lean
Ramsey567.Q3_reduction (A : ℕ) : Erdos567.Q3.IsRamseySizeLinear ↔ Ramsey567.DenseTest Erdos567.Q3 4 A
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.mem</code> · public</summary>

[Source](reductions/Reduction567.lean#L770)

~~~lean
Ramsey567.Rect.mem {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} {b : Finset V} :
  y ∈ Ramsey567.Rect.nbr G b x ↔ y ∈ b ∧ G.Adj x y
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.flip</code> · public</summary>

[Source](reductions/Reduction567.lean#L773)

~~~lean
Ramsey567.Rect.flip {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Finset V) :
  Ramsey567.Rect.count G a b = Ramsey567.Rect.count G b a
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.add</code> · public</summary>

[Source](reductions/Reduction567.lean#L778)

~~~lean
Ramsey567.Rect.add {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} {a : Finset V}
  (h : x ∉ a) (b : Finset V) :
  Ramsey567.Rect.count G (insert x a) b = Ramsey567.Rect.deg G b x + Ramsey567.Rect.count G a b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.remove</code> · public</summary>

[Source](reductions/Reduction567.lean#L781)

~~~lean
Ramsey567.Rect.remove {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} {a : Finset V}
  (h : x ∈ a) (b : Finset V) :
  Ramsey567.Rect.count G a b = Ramsey567.Rect.deg G b x + Ramsey567.Rect.count G (a.erase x) b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.cut</code> · public</summary>

[Source](reductions/Reduction567.lean#L785)

~~~lean
Ramsey567.Rect.cut {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
  ∃ a b, Disjoint a b ∧ a ∪ b = s ∧ Ramsey567.Rect.count G s s ≤ 4 * Ramsey567.Rect.count G a b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.prune</code> · public</summary>

[Source](reductions/Reduction567.lean#L807)

~~~lean
Ramsey567.Rect.prune {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {a b : Finset V} {p q : ℕ}
  (h : p * a.card + q * b.card < Ramsey567.Rect.count G a b) :
  ∃ s ⊆ a,
    ∃ t ⊆ b,
      s.Nonempty ∧
        t.Nonempty ∧
          (∀ x ∈ s, p < Ramsey567.Rect.deg G t x) ∧
            (∀ y ∈ t, q < Ramsey567.Rect.deg G s y) ∧
              Ramsey567.Rect.count G a b ≤ Ramsey567.Rect.count G s t + (p * a.card + q * b.card)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.avoid_two</code> · public</summary>

[Source](reductions/Reduction567.lean#L868)

~~~lean
Ramsey567.Rect.avoid_two {V : Type} [DecidableEq V] {s : Finset V} (hs : 2 < s.card) (x y : V) : ∃ z ∈ s, x ≠ z ∧ y ≠ z
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.fan_bound</code> · public</summary>

[Source](reductions/Reduction567.lean#L875)

~~~lean
Ramsey567.Rect.fan_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V}
  (h : Ramsey567.Rect.NoFan G a b) : Ramsey567.Rect.count G a b ≤ a.card + 2 * b.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.degree_lower</code> · public</summary>

[Source](reductions/Reduction567.lean#L914)

~~~lean
Ramsey567.Rect.degree_lower {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V} {p : ℕ}
  (h : ∀ x ∈ a, p < Ramsey567.Rect.deg G b x) : a.card * (p + 1) ≤ Ramsey567.Rect.count G a b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.hex_layers</code> · public</summary>

[Source](reductions/Reduction567.lean#L920)

~~~lean
Ramsey567.Rect.hex_layers {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V}
  (h : Ramsey567.Rect.NoHex G a b) {r : V} (hr : r ∈ a) {p q : ℕ} (hp : ∀ x ∈ a, p < Ramsey567.Rect.deg G b x)
  (hq : ∀ u ∈ b, q < Ramsey567.Rect.deg G a u) (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) : p * p * q ≤ 16 * b.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.hex_cubic</code> · public</summary>

[Source](reductions/Reduction567.lean#L1004)

~~~lean
Ramsey567.Rect.hex_cubic {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V}
  (h : Ramsey567.Rect.NoHex G a b) :
  Ramsey567.Rect.count G a b ≤ 16 * (a.card + b.card) ∨ Ramsey567.Rect.count G a b ^ 3 ≤ 8192 * (a.card * b.card) ^ 2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.hex_bound</code> · public</summary>

[Source](reductions/Reduction567.lean#L1045)

~~~lean
Ramsey567.Rect.hex_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V}
  (h : Ramsey567.Rect.NoHex G a b) (k : ℕ) :
  k ^ 2 * Ramsey567.Rect.count G a b ≤ 16 * k ^ 2 * (a.card + b.card) + 32 * (k ^ 6 + a.card * b.card)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.four_inj</code> · private</summary>

[Source](reductions/Reduction567.lean#L1077)

~~~lean
Ramsey567.Rect.four_inj {V : Type} [DecidableEq V] {x y z w : V} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w) (h4 : y ≠ z)
  (h5 : y ≠ w) (h6 : z ≠ w) : Function.Injective (Ramsey567.Rect.four x y z w)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.local_hex</code> · public</summary>

[Source](reductions/Reduction567.lean#L1083)

~~~lean
Ramsey567.Rect.local_hex {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V}
  (free : ¬Erdos567.Q3.IsContained G) (dis : Disjoint a b) {p q : V} (hp : p ∈ a) (hq : q ∈ b) :
  Ramsey567.Rect.NoHex G ((Ramsey567.Rect.nbr G a q).erase p) ((Ramsey567.Rect.nbr G b p).erase q)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.one_loss</code> · public</summary>

[Source](reductions/Reduction567.lean#L1111)

~~~lean
Ramsey567.Rect.one_loss {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (x : V) (a b : Finset V) :
  Ramsey567.Rect.count G a b ≤ Ramsey567.Rect.count G (a.erase x) b + b.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.local_bound</code> · public</summary>

[Source](reductions/Reduction567.lean#L1119)

~~~lean
Ramsey567.Rect.local_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V}
  (free : ¬Erdos567.Q3.IsContained G) (dis : Disjoint a b) {x y : V} (hx : x ∈ a) (hy : y ∈ b) (k : ℕ) :
  k ^ 2 * Ramsey567.Rect.count G (Ramsey567.Rect.nbr G b x) (Ramsey567.Rect.nbr G a y) ≤
    17 * k ^ 2 * (Ramsey567.Rect.deg G b x + Ramsey567.Rect.deg G a y) +
      32 * (k ^ 6 + Ramsey567.Rect.deg G b x * Ramsey567.Rect.deg G a y)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.swap4</code> · private</summary>

[Source](reductions/Reduction567.lean#L1153)

~~~lean
Ramsey567.Rect.swap4 {V : Type} [DecidableEq V] (a b : Finset V) (f : V → V → V → V → ℕ) :
  ∑ x ∈ a, ∑ y ∈ b, ∑ u ∈ b, ∑ v ∈ a, f x y u v = ∑ u ∈ b, ∑ v ∈ a, ∑ x ∈ a, ∑ y ∈ b, f x y u v
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.walks_eq</code> · public</summary>

[Source](reductions/Reduction567.lean#L1164)

~~~lean
Ramsey567.Rect.walks_eq {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Finset V) :
  Ramsey567.Rect.walks G a b =
    ∑ u ∈ b, ∑ v ∈ Ramsey567.Rect.nbr G a u, Ramsey567.Rect.deg G a u * Ramsey567.Rect.deg G b v
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.walks_lower</code> · public</summary>

[Source](reductions/Reduction567.lean#L1200)

~~~lean
Ramsey567.Rect.walks_lower {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V} {d : ℕ}
  (ha : ∀ x ∈ a, d < Ramsey567.Rect.deg G b x) (hb : ∀ y ∈ b, d < Ramsey567.Rect.deg G a y) :
  Ramsey567.Rect.count G a b * d ^ 2 ≤ Ramsey567.Rect.walks G a b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.walks_upper</code> · public</summary>

[Source](reductions/Reduction567.lean#L1213)

~~~lean
Ramsey567.Rect.walks_upper {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V}
  (free : ¬Erdos567.Q3.IsContained G) (dis : Disjoint a b) (k : ℕ) :
  k ^ 2 * Ramsey567.Rect.walks G a b ≤
    17 * k ^ 2 * ((a.card + b.card) * Ramsey567.Rect.count G a b) +
      32 * (a.card * b.card * k ^ 6 + Ramsey567.Rect.count G a b ^ 2)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.walk_arith</code> · private</summary>

[Source](reductions/Reduction567.lean#L1242)

~~~lean
Ramsey567.Rect.walk_arith {n k d e x y w : ℕ} (hk : 0 < k) (hn : n ≤ k ^ 5) (hx : x ≤ n) (hy : y ≤ n) (he : 0 < e)
  (h1 : n * d ≤ e) (h2 : e ≤ 8 * n * d) (hd : 1024 * k ^ 3 ≤ d) (low : e * d ^ 2 ≤ w)
  (up : k ^ 2 * w ≤ 17 * k ^ 2 * ((x + y) * e) + 32 * (x * y * k ^ 6 + e ^ 2)) : False
~~~

Axioms <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.cube_rect</code> · public</summary>

[Source](reductions/Reduction567.lean#L1278)

~~~lean
Ramsey567.Rect.cube_rect {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V}
  (free : ¬Erdos567.Q3.IsContained G) (dis : Disjoint a b) {n k : ℕ} (ha : a.card ≤ n) (hb : b.card ≤ n) (hn : 0 < n)
  (hk : 0 < k) (hkn : n ≤ k ^ 5) : Ramsey567.Rect.count G a b ≤ 4096 * n * k ^ 3
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.cube_trim</code> · public</summary>

[Source](reductions/Reduction567.lean#L1316)

~~~lean
Ramsey567.Rect.cube_trim {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (free : ¬Erdos567.Q3.IsContained G) {k : ℕ} (hk : 0 < k) (hn : 0 < Fintype.card V) (hkn : Fintype.card V ≤ k ^ 5) :
  ∃ s, Fintype.card V ≤ 2 * s.card ∧ ∀ x ∈ s, G.degree x < 32768 * k ^ 3
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.cube_scale</code> · private</summary>

[Source](reductions/Reduction567.lean#L1353)

~~~lean
Ramsey567.cube_scale {N : ℕ} (hn : 0 < N) : ∃ k, 0 < k ∧ N ≤ k ^ 5 ∧ k ^ 5 ≤ 32 * N
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.cube_force</code> · private</summary>

[Source](reductions/Reduction567.lean#L1370)

~~~lean
Ramsey567.cube_force {k N m A d : ℕ} (hn : 0 < N) (hu : k ^ 5 ≤ 32 * N) (hm : Ramsey567.cubeFactor * A * m ≤ N)
  (h : N < 4 * 32768 * k ^ 3 * d) : 0 < d ∧ A * m ^ 2 ≤ d ^ 5
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.cube_dense</code> · public</summary>

[Source](reductions/Reduction567.lean#L1395)

~~~lean
Ramsey567.cube_dense (A : ℕ) : Erdos567.Q3.IsRamseySizeLinear ↔ Ramsey567.DenseTest Erdos567.Q3 5 A 2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Cone.bilinear_free</code> · public</summary>

[Source](reductions/Reduction567.lean#L1462)

~~~lean
Ramsey567.Cone.bilinear_free {V E K : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  {G : SimpleGraph V} (p : V → E) (cap : Ramsey567.Cone.SectionCap K p) (dim : Module.finrank K E ≤ 4)
  (B : LinearMap.BilinForm K E) (nd : B.Nondegenerate) (h : ∀ (x y : V), G.Adj x y → (B (p x)) (p y) = 1) :
  ¬Erdos567.K33.IsContained G
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Cone.quadratic_cap</code> · public</summary>

[Source](reductions/Reduction567.lean#L1502)

~~~lean
Ramsey567.Cone.quadratic_cap {V E K : Type} [Field K] [AddCommGroup E] [Module K E] (p : V → E)
  (inj : Function.Injective p) (Q : LinearMap.BilinForm K E) (sing : ∀ (x : V), (Q (p x)) (p x) = 0)
  (sep : ∀ (x y : V), (Q (p x)) (p y) + (Q (p y)) (p x) = 0 → ∃ c, p y = c • p x) : Ramsey567.Cone.SectionCap K p
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.hit_all</code> · public</summary>

[Source](reductions/Reduction567.lean#L1551)

~~~lean
Ramsey567.hit_all {V : Type} [Fintype V] {G : SimpleGraph V} {k m b : ℕ}
  (dense : ∀ (f : Fin k → V), Function.Injective f → (Ramsey567.safe G f).card ≤ b)
  (room : Fintype.card V ^ k * b ^ m < (k * k) ^ m) :
  ∃ w, ∀ (f : Fin k → V), Function.Injective f → ∃ i, G.Adj (f (w i).1) (f (w i).2)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.sparse_target</code> · public</summary>

[Source](reductions/Reduction567.lean#L1582)

~~~lean
Ramsey567.sparse_target {V : Type} [Fintype V] {G : SimpleGraph V} {k m b : ℕ} (hk : 2 ≤ k)
  (dense : ∀ (f : Fin k → V), Function.Injective f → (Ramsey567.safe G f).card ≤ b)
  (room : Fintype.card V ^ k * b ^ m < (k * k) ^ m) :
  ∃ H x, (∀ (v : Fin k), 0 < H.degree v) ∧ H.edgeSet.ncard ≤ m + k ∧ ¬H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.density_disproof</code> · public</summary>

[Source](reductions/Reduction567.lean#L1623)

~~~lean
Ramsey567.density_disproof {U : Type} [Fintype U] (F : SimpleGraph U)
  (h :
    ∀ (c : ℕ),
      0 < c →
        ∃ N k m b G,
          ¬F.IsContained G ∧
            2 ≤ k ∧
              c * (m + k) ≤ N ∧
                (∀ (f : Fin k → Fin N), Function.Injective f → (Ramsey567.safe G f).card ≤ b) ∧
                  N ^ k * b ^ m < (k * k) ^ m) :
  ¬F.IsRamseySizeLinear
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Cone.deg4</code> · private</summary>

[Source](reductions/Reduction567.lean#L1648)

~~~lean
Ramsey567.Cone.deg4 {K : Type} [Field K] (a b c d e : K) : (Ramsey567.Cone.quartic a b c d e).natDegree ≤ 4
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Cone.few_roots</code> · private</summary>

[Source](reductions/Reduction567.lean#L1653)

~~~lean
Ramsey567.Cone.few_roots {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Polynomial K} (hp : p.natDegree ≤ 4)
  (hn : p ≠ 0) : {t | Polynomial.eval t p = 0}.card ≤ 4
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Cone.eval_along</code> · private</summary>

[Source](reductions/Reduction567.lean#L1665)

~~~lean
Ramsey567.Cone.eval_along {K E : Type} [Field K] [AddCommGroup E] [Module K E] (P : LinearMap.BilinForm K E) (x y z : E)
  (t : K) : Polynomial.eval t (Ramsey567.Cone.along P x y z) = (P (x + t • y + t ^ 2 • z)) (x + t • y + t ^ 2 • z)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Cone.all_zero</code> · private</summary>

[Source](reductions/Reduction567.lean#L1672)

~~~lean
Ramsey567.Cone.all_zero {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype K] (hq : 4 < Fintype.card K)
  (P : LinearMap.BilinForm K E) (x y z : E) (hz : ∀ (t : K), (P (x + t • y + t ^ 2 • z)) (x + t • y + t ^ 2 • z) = 0) :
  (P x) x = 0 ∧ (P x) y + (P y) x = 0 ∧ (P y) y + (P x) z + (P z) x = 0 ∧ (P y) z + (P z) y = 0 ∧ (P z) z = 0
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Cone.determine</code> · public</summary>

[Source](reductions/Reduction567.lean#L1700)

~~~lean
Ramsey567.Cone.determine {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype K] (hq : 4 < Fintype.card K)
  (u v a b : E) (d : K) (aniso : ∀ (x y : K), x ^ 2 - d * y ^ 2 = 0 → x = 0 ∧ y = 0) (P : LinearMap.BilinForm K E)
  (hz : ∀ (x y : K), (P (Ramsey567.Cone.chart u v a b d x y)) (Ramsey567.Cone.chart u v a b d x y) = 0) (r s x y : K) :
  have w := r • u + (x • a + y • b) + s • v;
  (P w) w = ((P u) v + (P v) u) * (r * s - (x ^ 2 - d * y ^ 2))
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Cone.exceptional</code> · public</summary>

[Source](reductions/Reduction567.lean#L1739)

~~~lean
Ramsey567.Cone.exceptional {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype K] (u v a b : E) (d : K)
  (P : LinearMap.BilinForm K E) {r s : K}
  (h : (P (Ramsey567.Cone.chart u v a b d r s)) (Ramsey567.Cone.chart u v a b d r s) ≠ 0) :
  {p | (P (Ramsey567.Cone.chart u v a b d p.1 p.2)) (Ramsey567.Cone.chart u v a b d p.1 p.2) = 0}.card ≤
    8 * Fintype.card K
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Cone.rank_one</code> · public</summary>

[Source](reductions/Reduction567.lean#L1794)

~~~lean
Ramsey567.Cone.rank_one {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  (hd : 2 < Module.finrank K E) (T R : E →ₗ[K] E) (L : E →ₗ[K] K) (hr : ∀ (x : E), L x = 0 → R x = T x)
  (ht : ∀ (x : E), x ≠ 0 → ∀ (c : K), T (T x) ≠ c • x) (c : K) : ¬∀ (x : E), R (R x) = c • x
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Cone.polar_rigid</code> · public</summary>

[Source](reductions/Reduction567.lean#L1809)

~~~lean
Ramsey567.Cone.polar_rigid {K E : Type} [Field K] [AddCommGroup E] [Module K E] (Q : LinearMap.BilinForm K E)
  (R : E →ₗ[K] E) (c : K) (sym : ∀ (x y : E), (Q x) y = (Q y) x) (sep : ∀ (x : E), (∀ (y : E), (Q x) y = 0) → x = 0)
  (adj : ∀ (x y : E), (Q (R x)) y = (Q x) (R y)) (odd : 2 ≠ 0) (eq : ∀ (x : E), (Q (R x)) (R x) = c * (Q x) x) (x : E) :
  R (R x) = c • x
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Cone.twisted_exceptional</code> · public</summary>

[Source](reductions/Reduction567.lean#L1833)

~~~lean
Ramsey567.Cone.twisted_exceptional {K E : Type} [Field K] [Fintype K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] (hd : 2 < Module.finrank K E) (hq : 4 < Fintype.card K) (odd : 2 ≠ 0) (u v a b : E) (d : K)
  (aniso : ∀ (x y : K), x ^ 2 - d * y ^ 2 = 0 → x = 0 ∧ y = 0) (Q P : LinearMap.BilinForm K E) (T R : E →ₗ[K] E)
  (L : E →ₗ[K] K) (basis : ∀ (z : E), ∃ r s x y, z = r • u + (x • a + y • b) + s • v)
  (form :
    ∀ (r s x y : K),
      have w := r • u + (x • a + y • b) + s • v;
      (Q w) w = r * s - (x ^ 2 - d * y ^ 2))
  (sym : ∀ (x y : E), (Q x) y = (Q y) x) (sep : ∀ (x : E), (∀ (y : E), (Q x) y = 0) → x = 0)
  (adj : ∀ (x y : E), (Q (R x)) y = (Q x) (R y)) (pull : ∀ (x : E), (P x) x = (Q (R x)) (R x))
  (hr : ∀ (x : E), L x = 0 → R x = T x) (ht : ∀ (x : E), x ≠ 0 → ∀ (c : K), T (T x) ≠ c • x) :
  {p | (P (Ramsey567.Cone.chart u v a b d p.1 p.2)) (Ramsey567.Cone.chart u v a b d p.1 p.2) = 0}.card ≤
    8 * Fintype.card K
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Strip.paired_window</code> · public</summary>

[Source](reductions/Reduction567.lean#L1873)

~~~lean
Ramsey567.Strip.paired_window (q : ℕ) (hq : 200 ≤ q) (l : ℕ) (hl : l = q / 10) (A : Finset ℕ) (ha : A ⊆ Finset.range q)
  (hm : q / 2 ≤ A.card + 3) (p : ℕ → ℕ) (hp : Finset.image p (Finset.range q) = Finset.range q)
  (step : ∀ s ∈ Finset.Ico l (5 * l), p (s + 2 * l) = p s + 4 * l ∨ p (s + 2 * l) + q = p s + 4 * l) :
  q / 20 ≤ {s ∈ A | s ∈ Finset.Ico l (5 * l) ∨ p s ∈ Finset.Ico l (5 * l)}.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Strip.row_ok</code> · public</summary>

[Source](reductions/Reduction567.lean#L1942)

~~~lean
Ramsey567.Strip.row_ok {q s : ℕ} {p : ℕ → ℕ} {A : Finset ℕ} (h : s ∈ Ramsey567.Strip.eligible q p A) :
  Ramsey567.Strip.row q p s ∈ Finset.Ico (q / 10) (5 * (q / 10))
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Strip.rank_pack</code> · public</summary>

[Source](reductions/Reduction567.lean#L1968)

~~~lean
Ramsey567.Strip.rank_pack {V : Type} {G : SimpleGraph V} {q r : ℕ} (P : Ramsey567.Strip.Plane G q r) (hq : 200 ≤ q)
  {n : ℕ} (H : SimpleGraph (Fin n)) (hn : n ≤ r * (q / 20))
  (small : ∀ (i j : Fin n), H.Adj i j → 160 * (↑i / (q / 20) + 1) * (↑j / (q / 20) + 1) < q) : H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.pop_mono</code> · public</summary>

[Source](reductions/Reduction567.lean#L2027)

~~~lean
Ramsey567.Scales.pop_mono {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {i j : ℕ} (h : i ≤ j) :
  Ramsey567.Scales.pop H j ≤ Ramsey567.Scales.pop H i
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.geo</code> · private</summary>

[Source](reductions/Reduction567.lean#L2030)

~~~lean
Ramsey567.Scales.geo (t : ℕ) : ∑ j ∈ Finset.range t, 2 ^ j + 1 = 2 ^ t
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.budget</code> · public</summary>

[Source](reductions/Reduction567.lean#L2036)

~~~lean
Ramsey567.Scales.budget {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] (h : ∀ (x : W), 0 < H.degree x)
  (t : ℕ) : ∑ j ∈ Finset.range t, Ramsey567.Scales.pop H j * 2 ^ (j + 1) ≤ 8 * H.edgeSet.ncard
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.few</code> · public</summary>

[Source](reductions/Reduction567.lean#L2076)

~~~lean
Ramsey567.Scales.few {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {P n : ℕ} {S : ℕ → Finset V}
  (hs : Ramsey567.Scales.Sparse G n P S) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ n) (d : ℕ) :
  P * (Ramsey567.Scales.bad G (S i) (S j) d j).card ≤ i * (j * d)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.plenty</code> · public</summary>

[Source](reductions/Reduction567.lean#L2100)

~~~lean
Ramsey567.Scales.plenty {W V : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
  [DecidableRel G.Adj] {P : ℕ} {S : ℕ → Finset V} (hs : Ramsey567.Scales.Sparse G (Fintype.card W) P S) (hp : 0 < P)
  (h : ∀ (x : W), 0 < H.degree x) (hm : 8 * H.edgeSet.ncard ≤ P) (x : W) :
  ∃ U, 3 * Ramsey567.Scales.pop H (Ramsey567.Scales.level H x) ≤ U.card ∧ ∀ v ∈ U, Ramsey567.Scales.allowed H G S x v
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.multiscale_pack</code> · public</summary>

[Source](reductions/Reduction567.lean#L2142)

~~~lean
Ramsey567.Scales.multiscale_pack {W V : Type} [Fintype W] [Fintype V] [Nonempty V] {H : SimpleGraph W}
  [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] {P : ℕ} {S : ℕ → Finset V}
  (hs : Ramsey567.Scales.Sparse G (Fintype.card W) P S) (hp : 0 < P) (h : ∀ (x : W), 0 < H.degree x)
  (hm : 8 * H.edgeSet.ncard ≤ P) : H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.first_two</code> · private</summary>

[Source](reductions/Reduction567.lean#L2240)

~~~lean
Ramsey567.Scales.first_two (a d n : ℕ) : a ^ (n + 1) + (n + 1) * d * a ^ n ≤ (a + d) ^ (n + 1)
~~~

Axioms <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.amplify</code> · private</summary>

[Source](reductions/Reduction567.lean#L2252)

~~~lean
Ramsey567.Scales.amplify (a d k u : ℕ) (hk : 0 < k) (h : a + d ≤ k * d) : 2 ^ u * a ^ (k * u) ≤ (a + d) ^ (k * u)
~~~

Axioms <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.probes</code> · public</summary>

[Source](reductions/Reduction567.lean#L2265)

~~~lean
Ramsey567.Scales.probes {α R : Type} [Fintype α] [Nonempty α] [Fintype R] (red : R → Finset α) {k u : ℕ} (hk : 0 < k)
  (hr : Fintype.card R < 2 ^ u) : ∃ w, ∀ (r : R), (∀ (i : Fin (k * u)), w i ∉ red r) → k * (red r).card < Fintype.card α
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.rectangles</code> · public</summary>

[Source](reductions/Reduction567.lean#L2309)

~~~lean
Ramsey567.Scales.rectangles {U V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset U)
  (ha : A.Nonempty) (hb : B.Nonempty) {k u : ℕ} (hk : 0 < k) (hu : Fintype.card V ^ (A.card + B.card) < 2 ^ u) :
  ∃ X,
    X.card ≤ k * u ∧
      ∀ (f : U → V),
        Function.Injective f →
          (∀ p ∈ X, ¬G.Adj (f p.1) (f p.2)) →
            k * Ramsey567.Scales.cross G (Finset.image f A) (Finset.image f B) < A.card * B.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.dyadic_pair</code> · public</summary>

[Source](reductions/Reduction567.lean#L2350)

~~~lean
Ramsey567.Scales.dyadic_pair {U V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {T D i j : ℕ}
  (hN : Fintype.card V < 2 ^ D) (hi : i ≤ T) (hj : j ≤ T) (A B : Finset U) (ha : A.card = 4 * 2 ^ i)
  (hb : B.card = 4 * 2 ^ j) :
  ∃ X,
    X.card ≤ 1024 * 2 ^ T * D ∧
      ∀ (f : U → V),
        Function.Injective f →
          (∀ p ∈ X, ¬G.Adj (f p.1) (f p.2)) →
            i ≤ j → 8 * 2 ^ T * Ramsey567.Scales.cross G (Finset.image f A) (Finset.image f B) ≤ 2 ^ i * 2 ^ j * 2 ^ j
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.roundup</code> · private</summary>

[Source](reductions/Reduction567.lean#L2382)

~~~lean
Ramsey567.Scales.roundup (i : ℕ) (hi : 0 < i) : 2 ^ Nat.clog 2 i ≤ 2 * i
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.interpolate</code> · public</summary>

[Source](reductions/Reduction567.lean#L2393)

~~~lean
Ramsey567.Scales.interpolate {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {T : ℕ}
  (A : Fin (T + 1) → Finset V) (ha : ∀ (i : Fin (T + 1)), (A i).card = 4 * 2 ^ ↑i)
  (hh : ∀ (i j : Fin (T + 1)), ↑i ≤ ↑j → 8 * 2 ^ T * Ramsey567.Scales.cross G (A i) (A j) ≤ 2 ^ ↑i * 2 ^ ↑j * 2 ^ ↑j) :
  ∃ S, Ramsey567.Scales.Sparse G (2 ^ T) (2 ^ T) S
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.test_graph</code> · public</summary>

[Source](reductions/Reduction567.lean#L2422)

~~~lean
Ramsey567.Scales.test_graph {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (T D : ℕ)
  (hN : Fintype.card V < 2 ^ D) :
  ∃ H x,
    (∀ (v : Fin (4 * 2 ^ T)), 0 < H.degree v) ∧
      H.edgeSet.ncard ≤ (T + 1) ^ 2 * (1024 * 2 ^ T * D) + 4 * 2 ^ T ∧
        (H.IsContained Gᶜ → ∃ S, Ramsey567.Scales.Sparse G (2 ^ T) (2 ^ T) S)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.positive</code> · public</summary>

[Source](reductions/Reduction567.lean#L2496)

~~~lean
Ramsey567.Scales.positive {U : Type} [Fintype U] (F : SimpleGraph U) (c : ℕ) (hc : 0 < c)
  (h :
    ∀ (m : ℕ),
      0 < m →
        ∀ (G : SimpleGraph (Fin (c * m))) [inst : DecidableRel G.Adj],
          ¬F.IsContained G → ∃ S, Ramsey567.Scales.Sparse G (2 * m) (8 * m) S) :
  F.IsRamseySizeLinear
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.negative</code> · public</summary>

[Source](reductions/Reduction567.lean#L2518)

~~~lean
Ramsey567.Scales.negative {U : Type} [Fintype U] (F : SimpleGraph U)
  (h :
    ∀ (c : ℕ),
      0 < c →
        ∃ N T D G x,
          ¬F.IsContained G ∧
            N < 2 ^ D ∧
              c * ((T + 1) ^ 2 * (1024 * 2 ^ T * D) + 4 * 2 ^ T) ≤ N ∧
                ¬∃ S, Ramsey567.Scales.Sparse G (2 ^ T) (2 ^ T) S) :
  ¬F.IsRamseySizeLinear
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.mem_fixed</code> · public</summary>

[Source](reductions/Reduction567.lean#L2542)

~~~lean
Ramsey567.Sheets.mem_fixed {E : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E) (x : E) :
  x ∈ Ramsey567.Sheets.fixed σ ↔ σ x = x
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.fixed_pos</code> · public</summary>

[Source](reductions/Reduction567.lean#L2544)

~~~lean
Ramsey567.Sheets.fixed_pos {E : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E) :
  0 < (Ramsey567.Sheets.fixed σ).card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.norm_mul</code> · public</summary>

[Source](reductions/Reduction567.lean#L2546)

~~~lean
Ramsey567.Sheets.norm_mul {E : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E) (x y : E) :
  Ramsey567.nm σ (x * y) = Ramsey567.nm σ x * Ramsey567.nm σ y
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.norm_ne</code> · public</summary>

[Source](reductions/Reduction567.lean#L2551)

~~~lean
Ramsey567.Sheets.norm_ne {E : Type} [Field E] (σ : E ≃+* E) {x : E} (h : x ≠ 0) : Ramsey567.nm σ x ≠ 0
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.norm_fixed</code> · public</summary>

[Source](reductions/Reduction567.lean#L2553)

~~~lean
Ramsey567.Sheets.norm_fixed {E : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E) (hσ : ∀ (x : E), σ (σ x) = x)
  (x : E) : Ramsey567.nm σ x ∈ Ramsey567.Sheets.fixed σ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.unit_circle</code> · public</summary>

[Source](reductions/Reduction567.lean#L2557)

~~~lean
Ramsey567.Sheets.unit_circle {E : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E)
  (hσ : ∀ (x : E), σ (σ x) = x) {z : E} (hz : σ z ≠ z) :
  ∃ B, B.card = (Ramsey567.Sheets.fixed σ).card + 1 ∧ ∀ b ∈ B, Ramsey567.nm σ b = 1
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.two_roots</code> · private</summary>

[Source](reductions/Reduction567.lean#L2589)

~~~lean
Ramsey567.Sheets.two_roots {E : Type} [Field E] [Fintype E] [DecidableEq E] (A B : Finset E) (n s : E) (f : E → E)
  (fa : ∀ r ∈ A, r ≠ 0 ∧ f r = r + n / r) (fb : ∀ r ∈ B, r ≠ 0 ∧ f r = r + n / r) (both : ∀ r ∈ A, r ∈ B → n = r * r) :
  {r ∈ A | f r = s}.card + {r ∈ B | f r = s}.card ≤ 2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.cover</code> · public</summary>

[Source](reductions/Reduction567.lean#L2639)

~~~lean
Ramsey567.Sheets.cover {E : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E) (hσ : ∀ (x : E), σ (σ x) = x)
  (B : Finset E) (hb : B.card = (Ramsey567.Sheets.fixed σ).card + 1) (hu : ∀ b ∈ B, Ramsey567.nm σ b = 1) (x a : E)
  (ha : a ∈ Ramsey567.Sheets.fixed σ) (hn : a ≠ 0) :
  (∃ c ∈ (Ramsey567.Sheets.fixed σ).erase 0, c * a = 1 + Ramsey567.nm σ (c * x)) ∨ ∃ b ∈ B, a = b * x + σ (b * x)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.trace_identity</code> · public</summary>

[Source](reductions/Reduction567.lean#L2716)

~~~lean
Ramsey567.Sheets.trace_identity {E : Type} [Field E] (σ : E ≃+* E) (hσ : ∀ (x : E), σ (σ x) = x) (x y : E) :
  Ramsey567.nm σ (x + y) - (x + σ x) * (y + σ y) = Ramsey567.nm σ (x - σ y)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.trace_sheet</code> · public</summary>

[Source](reductions/Reduction567.lean#L2726)

~~~lean
Ramsey567.Sheets.trace_sheet {E V : Type} [Field E] (σ : E ≃+* E) [Fintype V] [Nonempty V] {G : SimpleGraph V}
  (p a : V → E) (inj : Function.Injective fun v => (p v, a v))
  (adj : ∀ (x y : V), G.Adj x y → Ramsey567.nm σ (p x + p y) = a x * a y) (hσ : ∀ (x : E), σ (σ x) = x) (s : Finset V)
  (hs : ∀ x ∈ s, a x = p x + σ (p x)) : ∃ t, Gᶜ.IsClique ↑t ∧ s.card ≤ 2 * t.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.hereditary</code> · public</summary>

[Source](reductions/Reduction567.lean#L2745)

~~~lean
Ramsey567.Sheets.hereditary {E V : Type} [Field E] (σ : E ≃+* E) [Fintype V] [Nonempty V] {G : SimpleGraph V}
  (p a : V → E) (inj : Function.Injective fun v => (p v, a v))
  (adj : ∀ (x y : V), G.Adj x y → Ramsey567.nm σ (p x + p y) = a x * a y) [Fintype E] [DecidableEq E]
  (hσ : ∀ (x : E), σ (σ x) = x) {z : E} (hz : σ z ≠ z) (ha : ∀ (v : V), a v ∈ Ramsey567.Sheets.fixed σ)
  (hn : ∀ (v : V), a v ≠ 0) : ∃ t, Gᶜ.IsClique ↑t ∧ Fintype.card V ≤ 4 * (Ramsey567.Sheets.fixed σ).card * t.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.circle_bound</code> · public</summary>

[Source](reductions/Reduction567.lean#L2812)

~~~lean
Ramsey567.Sheets.circle_bound {E : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E)
  (hσ : ∀ (x : E), σ (σ x) = x) {z : E} (hz : σ z ≠ z) (S : Finset E) (n : E) (hn : n ≠ 0)
  (hs : ∀ x ∈ S, Ramsey567.nm σ x = n) : S.card ≤ (Ramsey567.Sheets.fixed σ).card + 1
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.universe_size</code> · public</summary>

[Source](reductions/Reduction567.lean#L2860)

~~~lean
Ramsey567.Sheets.universe_size {E : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E) (q : ℕ)
  (hq : (Ramsey567.Sheets.fixed σ).card = q) (he : Fintype.card E = q ^ 2) :
  (Ramsey567.Sheets.ambient σ).card + q ^ 2 = q ^ 3
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.block_info</code> · public</summary>

[Source](reductions/Reduction567.lean#L2869)

~~~lean
Ramsey567.Sheets.block_info {E : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E) {x a : E} {w : E × E}
  (hw : w ∈ Ramsey567.Sheets.block σ x a) : w.2 ≠ 0 ∧ Ramsey567.nm σ (x + w.1) = a * w.2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.block_size</code> · public</summary>

[Source](reductions/Reduction567.lean#L2873)

~~~lean
Ramsey567.Sheets.block_size {E : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E) (hσ : ∀ (x : E), σ (σ x) = x)
  (x a : E) (ha : a ∈ Ramsey567.Sheets.fixed σ) (hn : a ≠ 0) : (Ramsey567.Sheets.block σ x a).card + 1 = Fintype.card E
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.block_inter</code> · public</summary>

[Source](reductions/Reduction567.lean#L2901)

~~~lean
Ramsey567.Sheets.block_inter {E : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E)
  (hσ : ∀ (x : E), σ (σ x) = x) {z : E} (hz : σ z ≠ z) (x a y b : E) (ha : a ≠ 0) (hb : b ≠ 0) (hne : (x, a) ≠ (y, b)) :
  (Ramsey567.Sheets.block σ x a ∩ Ramsey567.Sheets.block σ y b).card ≤ (Ramsey567.Sheets.fixed σ).card + 1
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Incidence.swap</code> · public</summary>

[Source](reductions/Reduction567.lean#L2948)

~~~lean
Ramsey567.Incidence.swap {V Y : Type} [Fintype V] [DecidableEq Y] (B : V → Finset Y) (A : Finset Y) (w : Y → ℕ) :
  ∑ y ∈ A, Ramsey567.Incidence.load B y * w y = ∑ v, ∑ y ∈ A ∩ B v, w y
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Incidence.mass</code> · public</summary>

[Source](reductions/Reduction567.lean#L2956)

~~~lean
Ramsey567.Incidence.mass {V Y : Type} [Fintype V] [DecidableEq Y] (B : V → Finset Y) (A : Finset Y) {d : ℕ}
  (inside : ∀ (i : V), B i ⊆ A) (size : ∀ (i : V), (B i).card + 1 = d) :
  ∑ y ∈ A, Ramsey567.Incidence.load B y + Fintype.card V = Fintype.card V * d
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Incidence.moment</code> · public</summary>

[Source](reductions/Reduction567.lean#L2967)

~~~lean
Ramsey567.Incidence.moment {V Y : Type} [Fintype V] [DecidableEq Y] (B : V → Finset Y) (A : Finset Y) {q : ℕ}
  (inside : ∀ (i : V), B i ⊆ A) (size : ∀ (i : V), (B i).card + 1 = q ^ 2)
  (pair : ∀ (i j : V), i ≠ j → (B i ∩ B j).card ≤ q + 1) :
  ∑ y ∈ A, Ramsey567.Incidence.load B y ^ 2 ≤ Fintype.card V * q ^ 2 + Fintype.card V ^ 2 * (q + 1)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Incidence.products</code> · private</summary>

[Source](reductions/Reduction567.lean#L2994)

~~~lean
Ramsey567.Incidence.products (x y : ℕ) : 2 * x * y ≤ x ^ 2 + y ^ 2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Incidence.algebra</code> · private</summary>

[Source](reductions/Reduction567.lean#L3001)

~~~lean
Ramsey567.Incidence.algebra {q n a m d e : ℕ} (hq : 0 < q) (ha : a + q ^ 2 = q ^ 3) (hd : d + n = n * q ^ 2)
  (hm : m ≤ n * q ^ 2 + n ^ 2 * (q + 1)) (hn : q ^ 2 ≤ n)
  (he : 2 * q * n * d + 2 * q ^ 3 * e ≤ q ^ 2 * m + a * n ^ 2 + n * (2 * n * q ^ 2 + q ^ 4)) : q * e ≤ 3 * n ^ 2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Incidence.sample</code> · public</summary>

[Source](reductions/Reduction567.lean#L3022)

~~~lean
Ramsey567.Incidence.sample {V Y : Type} [Fintype V] [DecidableEq Y] (G : SimpleGraph V) [DecidableRel G.Adj]
  (B : V → Finset Y) (A : Finset Y) (p : V → Y) {q : ℕ} (hq : 0 < q) (ha : A.card + q ^ 2 = q ^ 3)
  (inj : Function.Injective p) (sub : ∀ (i : V), p i ∈ A) (adj : ∀ (i j : V), G.Adj i j → p j ∈ B i)
  (inside : ∀ (i : V), B i ⊆ A) (size : ∀ (i : V), (B i).card + 1 = q ^ 2)
  (pair : ∀ (i j : V), i ≠ j → (B i ∩ B j).card ≤ q + 1) (hn : q ^ 2 ≤ Fintype.card V) :
  q * ∑ i, G.degree i ≤ 3 * Fintype.card V ^ 2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Incidence.trim_mass</code> · public</summary>

[Source](reductions/Reduction567.lean#L3068)

~~~lean
Ramsey567.Incidence.trim_mass {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
  (hn : 0 < Fintype.card V) (hb : 0 < b) (bound : a * ∑ x, G.degree x ≤ b * Fintype.card V ^ 2) :
  ∃ S, Fintype.card V ≤ 2 * S.card ∧ ∀ x ∈ S, a * G.degree x ≤ 2 * b * Fintype.card V
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Incidence.ratio_pack</code> · public</summary>

[Source](reductions/Reduction567.lean#L3093)

~~~lean
Ramsey567.Incidence.ratio_pack {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
  {H : SimpleGraph W} [DecidableRel H.Adj] {a b : ℕ} (hn : 0 < Fintype.card V) (ha : 0 < a) (hb : 0 < b)
  (bound : a * ∑ x, G.degree x ≤ b * Fintype.card V ^ 2)
  (ind :
    ∀ (S : Finset V),
      Fintype.card V ≤ 2 * S.card → ∃ t, (SimpleGraph.comap (fun x => ↑x) G)ᶜ.IsClique ↑t ∧ S.card ≤ a * t.card)
  (h : ∀ (v : W), 0 < H.degree v) (hm : (16 * b + 4) * H.edgeSet.ncard ≤ Fintype.card V) : H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Sheets.sample_pack</code> · public</summary>

[Source](reductions/Reduction567.lean#L3136)

~~~lean
Ramsey567.Sheets.sample_pack {E V W : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E) [Fintype V] [Fintype W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] (hσ : ∀ (x : E), σ (σ x) = x)
  {z : E} (hz : σ z ≠ z) (q : ℕ) (hq : (Ramsey567.Sheets.fixed σ).card = q) (he : Fintype.card E = q ^ 2) (p a : V → E)
  (inj : Function.Injective fun v => (p v, a v)) (adj : ∀ (x y : V), G.Adj x y → Ramsey567.nm σ (p x + p y) = a x * a y)
  (ha : ∀ (v : V), a v ∈ Ramsey567.Sheets.fixed σ) (hn : ∀ (v : V), a v ≠ 0) (size : q ^ 2 ≤ Fintype.card V)
  (h : ∀ (v : W), 0 < H.degree v) (hm : 196 * H.edgeSet.ncard ≤ Fintype.card V) : H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.trim_bucket</code> · private</summary>

[Source](reductions/Reduction567.lean#L3186)

~~~lean
Ramsey567.Scales.trim_bucket {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {c N d k : ℕ} (hn : 0 < N)
  (size : Fintype.card V ≤ N) (h : Ramsey567.Scales.Ratio G c) (tiny : ∀ (t : Finset V), Gᶜ.IsClique ↑t → t.card < k) :
  ∃ S, Fintype.card V ≤ S.card + 4 * c * (k * d) ∧ ∀ x ∈ S, G.degree x * (4 * d) < N
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.shrink</code> · private</summary>

[Source](reductions/Reduction567.lean#L3209)

~~~lean
Ramsey567.Scales.shrink {W V : Type} [Fintype W] [Fintype V] {H : SimpleGraph W} [DecidableRel H.Adj]
  {G : SimpleGraph V} [DecidableRel G.Adj] {N j : ℕ} (hn : 0 < N) (size : N ≤ 2 * Fintype.card V)
  (hm : 8 * H.edgeSet.ncard ≤ N) (h : ∀ (x : W), 0 < H.degree x) (fail : ¬H.IsContained Gᶜ)
  (hd : ∀ (v : V), G.degree v * (4 * 2 ^ j) < N) (t : Finset V) : Gᶜ.IsClique ↑t → t.card < Ramsey567.Scales.pop H j
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.ratio_at_scale</code> · public</summary>

[Source](reductions/Reduction567.lean#L3238)

~~~lean
Ramsey567.Scales.ratio_at_scale {U W V : Type} [Fintype W] [Fintype V] {F : SimpleGraph U} {H : SimpleGraph W}
  [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] {c N : ℕ} (hn : 0 < N)
  (test :
    ∀ (X : Type) [inst : Fintype X] (B : SimpleGraph X) [inst_1 : DecidableRel B.Adj],
      Fintype.card X ≤ N → N ≤ 2 * Fintype.card X → ¬F.IsContained B → ¬H.IsContained Bᶜ → Ramsey567.Scales.Ratio B c)
  (size : Fintype.card V = N) (free : ¬F.IsContained G) (h : ∀ (x : W), 0 < H.degree x)
  (hm : (64 * c + 8) * H.edgeSet.ncard ≤ N) : H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.ratio_linear</code> · public</summary>

[Source](reductions/Reduction567.lean#L3296)

~~~lean
Ramsey567.Scales.ratio_linear {U : Type} {F : SimpleGraph U} [Fintype U] (c : ℕ)
  (test :
    ∀ (X : Type) [inst : Fintype X] (B : SimpleGraph X) [inst_1 : DecidableRel B.Adj],
      ¬F.IsContained B → Ramsey567.Scales.Ratio B c) :
  F.IsRamseySizeLinear
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.independence_average</code> · public</summary>

[Source](reductions/Reduction567.lean#L3317)

~~~lean
Ramsey567.Scales.independence_average {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
  ∃ t, Gᶜ.IsClique ↑t ∧ Fintype.card V ^ 2 ≤ (2 * Fintype.card V + 4 * ∑ x, G.degree x) * t.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.ratio_from_edges</code> · public</summary>

[Source](reductions/Reduction567.lean#L3373)

~~~lean
Ramsey567.Scales.ratio_from_edges {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ}
  (h : (∑ x, G.degree x) ^ 2 ≤ b * Fintype.card V ^ 3) : Ramsey567.Scales.Ratio G (4 * b + 2)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.extremal_linear</code> · public</summary>

[Source](reductions/Reduction567.lean#L3400)

~~~lean
Ramsey567.Scales.extremal_linear {U : Type} [Fintype U] {F : SimpleGraph U} (b : ℕ)
  (test :
    ∀ (X : Type) [inst : Fintype X] (B : SimpleGraph X) [inst_1 : DecidableRel B.Adj],
      ¬F.IsContained B → (∑ v, B.degree v) ^ 2 ≤ b * Fintype.card X ^ 3) :
  F.IsRamseySizeLinear
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.hard_iff</code> · public</summary>

[Source](reductions/Reduction567.lean#L3421)

~~~lean
Ramsey567.Scales.hard_iff {U : Type} [Fintype U] {F : SimpleGraph U} (r A s b : ℕ) :
  Ramsey567.DenseTest F r A s ↔ Ramsey567.Scales.HardTest F r A s b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.K33_hard</code> · public</summary>

[Source](reductions/Reduction567.lean#L3451)

~~~lean
Ramsey567.Scales.K33_hard (A b : ℕ) : Erdos567.K33.IsRamseySizeLinear ↔ Ramsey567.Scales.HardTest Erdos567.K33 3 A 1 b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.cube_hard</code> · public</summary>

[Source](reductions/Reduction567.lean#L3454)

~~~lean
Ramsey567.Scales.cube_hard (A b : ℕ) : Erdos567.Q3.IsRamseySizeLinear ↔ Ramsey567.Scales.HardTest Erdos567.Q3 5 A 2 b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.ratio_from_minimum</code> · public</summary>

[Source](reductions/Reduction567.lean#L3464)

~~~lean
Ramsey567.Scales.ratio_from_minimum {U V : Type} [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
  [DecidableRel G.Adj] (c : ℕ)
  (test :
    ∀ (X : Type) [inst : Fintype X] [Nonempty X] (B : SimpleGraph X) [inst_2 : DecidableRel B.Adj],
      ¬F.IsContained B → ∃ t, Bᶜ.IsClique ↑t ∧ ∃ x, B.degree x ≤ c * t.card)
  (free : ¬F.IsContained G) : Ramsey567.Scales.Ratio G (2 * c)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.minimum_linear</code> · public</summary>

[Source](reductions/Reduction567.lean#L3509)

~~~lean
Ramsey567.Scales.minimum_linear {U : Type} {F : SimpleGraph U} [Fintype U] (c : ℕ)
  (test :
    ∀ (X : Type) [inst : Fintype X] [Nonempty X] (B : SimpleGraph X) [inst_2 : DecidableRel B.Adj],
      ¬F.IsContained B → ∃ t, Bᶜ.IsClique ↑t ∧ ∃ x, B.degree x ≤ c * t.card) :
  F.IsRamseySizeLinear
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.subset_dense</code> · public</summary>

[Source](reductions/Reduction567.lean#L3523)

~~~lean
Ramsey567.Scales.subset_dense {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (S : Finset V)
  (tiny : ∀ (t : Finset V), Gᶜ.IsClique ↑t → (4 * b + 2) * t.card < S.card) : b * S.card < Ramsey567.Scales.cross G S S
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.core_graph</code> · private</summary>

[Source](reductions/Reduction567.lean#L3553)

~~~lean
Ramsey567.Scales.core_graph {U V : Type} [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} (free : ¬F.IsContained G) (large : ¬Ramsey567.Scales.Ratio G (4 * (4 * c + 2) + 2)) :
  ∃ X x,
    ∃ (_ : Nonempty X),
      ∃ B x_2,
        ¬F.IsContained B ∧
          ∀ (x_3 : X),
            c * Fintype.card X < B.degree x_3 ^ 2 ∧
              ∀ (t : Finset X), Bᶜ.IsClique ↑t → (4 * c + 2) * t.card < B.degree x_3
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.obstruction</code> · public</summary>

[Source](reductions/Reduction567.lean#L3620)

~~~lean
Ramsey567.Scales.obstruction {U : Type} {F : SimpleGraph U} [Fintype U] (h : ¬F.IsRamseySizeLinear) (c : ℕ) :
  ∃ X x,
    ∃ (_ : Nonempty X),
      ∃ B x_2,
        ¬F.IsContained B ∧
          ∀ (x_3 : X),
            c * Fintype.card X < B.degree x_3 ^ 2 ∧
              (∀ (t : Finset X), Bᶜ.IsClique ↑t → (4 * c + 2) * t.card < B.degree x_3) ∧
                ∀ (S : Finset X), B.degree x_3 ≤ S.card → c * S.card < Ramsey567.Scales.cross B S S
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Additive.paraboloid</code> · public</summary>

[Source](reductions/Reduction567.lean#L3648)

~~~lean
Ramsey567.Additive.paraboloid {K E V : Type} [Field K] [AddCommGroup E] [Module K E] (p : V → E)
  (Q : LinearMap.BilinForm K E) (L : E →ₗ[K] K) (onQ : ∀ (x : V), (Q (p x)) (p x) = L (p x))
  (chord : ∀ (x y : V), p x ≠ p y → (Q (p y - p x)) (p y - p x) ≠ 0) : Ramsey567.Additive.Cap K p
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Additive.free</code> · public</summary>

[Source](reductions/Reduction567.lean#L3688)

~~~lean
Ramsey567.Additive.free {K E V : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  {G : SimpleGraph V} (p : V → E) (a : V → K) (inj : Function.Injective fun x => (p x, a x))
  (cap : Ramsey567.Additive.Cap K p) (dim : Module.finrank K E ≤ 3) (B : LinearMap.BilinForm K E) (nd : B.Nondegenerate)
  (edge : ∀ (x y : V), G.Adj x y → (B (p x)) (p y) = a x + a y) : ¬Erdos567.K33.IsContained G
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Additive.constant_sheet</code> · public</summary>

[Source](reductions/Reduction567.lean#L3745)

~~~lean
Ramsey567.Additive.constant_sheet {E V : Type} [Field E] [Fintype V] [Nonempty V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (σ : E ≃+* E) (hσ : ∀ (x : E), σ (σ x) = x) (u p a : V → E)
  (inj : Function.Injective fun x => (p x, a x))
  (edge :
    ∀ (x y : V), G.Adj x y → u x * σ (p y) + σ (u x) * p y + Ramsey567.nm σ (u x) * Ramsey567.nm σ (p y) = a x + a y)
  (S : Finset V) (w : E) (hw : w + w = -1) (hs : ∀ x ∈ S, a x = w) : ∃ t, Gᶜ.IsClique ↑t ∧ S.card ≤ 2 * t.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Additive.similarity_pack</code> · public</summary>

[Source](reductions/Reduction567.lean#L3775)

~~~lean
Ramsey567.Additive.similarity_pack {E V W : Type} [Field E] [Fintype V] [Nonempty V] {G : SimpleGraph V}
  [DecidableRel G.Adj] [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] (σ : E ≃+* E) (hσ : ∀ (x : E), σ (σ x) = x)
  (u p a : V → E) (inj : Function.Injective fun x => (p x, a x))
  (edge :
    ∀ (x y : V), G.Adj x y → u x * σ (p y) + σ (u x) * p y + Ramsey567.nm σ (u x) * Ramsey567.nm σ (p y) = a x + a y)
  (S : Finset V) (w : E) (hw : w + w = -1) (hs : ∀ x ∈ S, a x = w) (d : ∀ (v : V), G.degree v ≤ S.card)
  (pos : ∀ (x : W), 0 < H.degree x) (cheap : 6 * H.edgeSet.ncard ≤ Fintype.card V) : H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Containers.branch</code> · private</summary>

[Source](reductions/Reduction567.lean#L3804)

~~~lean
Ramsey567.Containers.branch (n r : ℕ) : n ^ (r + 1) + n ^ r ≤ (n + 1) ^ (r + 1)
~~~

Axioms <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Containers.cover</code> · public</summary>

[Source](reductions/Reduction567.lean#L3812)

~~~lean
Ramsey567.Containers.cover {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ} (hd : 0 < d)
  (dense : Ramsey567.Containers.Shrinks G k d) (s : Finset V) (r : ℕ) (bound : s.card * (d - 1) ^ r ≤ k * d ^ r) :
  ∃ C, C.card ≤ (s.card + 1) ^ r ∧ (∀ U ∈ C, U.card ≤ k + r) ∧ ∀ I ⊆ s, Gᶜ.IsClique ↑I → ∃ U ∈ C, I ⊆ U
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Containers.tail_terms</code> · private</summary>

[Source](reductions/Reduction567.lean#L3893)

~~~lean
Ramsey567.Containers.tail_terms (m r : ℕ) : (m + 1) ^ (r + 1) ≤ m ^ (r + 1) + (r + 1) * (m + 1) ^ r
~~~

Axioms <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Containers.block_bound</code> · private</summary>

[Source](reductions/Reduction567.lean#L3907)

~~~lean
Ramsey567.Containers.block_bound (b : ℕ) : (2 * b + 1) ^ b ≤ 2 * (2 * b) ^ b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Containers.moment_bound</code> · private</summary>

[Source](reductions/Reduction567.lean#L3918)

~~~lean
Ramsey567.Containers.moment_bound {s n b w : ℕ} (hb : 0 < b) (hs : s ≤ b * w) (hn : s ≤ n) :
  (2 * b + 1) ^ s * (2 * b) ^ (n - s) ≤ 2 ^ w * (2 * b) ^ n
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Containers.color_moment</code> · public</summary>

[Source](reductions/Reduction567.lean#L3933)

~~~lean
Ramsey567.Containers.color_moment {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) {m : ℕ} (i : Fin m) :
  ∑ f, 2 ^ {x ∈ S | f x = i}.card = (m + 1) ^ S.card * m ^ (Fintype.card V - S.card)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Containers.thin_class</code> · public</summary>

[Source](reductions/Reduction567.lean#L3956)

~~~lean
Ramsey567.Containers.thin_class {V : Type} [Fintype V] [DecidableEq V] (C : Finset (Finset V)) {b w t : ℕ} (hb : 0 < b)
  (size : ∀ S ∈ C, S.card ≤ b * w) (room : C.card * (2 * b) * 2 ^ w < 2 ^ t) :
  ∃ U, Fintype.card V ≤ 2 * b * U.card ∧ ∀ S ∈ C, (S ∩ U).card < t
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Containers.sample</code> · public</summary>

[Source](reductions/Reduction567.lean#L4008)

~~~lean
Ramsey567.Containers.sample {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k d r b w t : ℕ}
  (hd : 0 < d) (hb : 0 < b) (dense : Ramsey567.Containers.Shrinks G k d)
  (steps : Fintype.card V * (d - 1) ^ r ≤ k * d ^ r) (size : k + r ≤ b * w)
  (room : (Fintype.card V + 1) ^ r * (2 * b) * 2 ^ w < 2 ^ t) :
  ∃ S, Fintype.card V ≤ 2 * b * S.card ∧ ∀ I ⊆ S, Gᶜ.IsClique ↑I → I.card < t
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Containers.clique_witness</code> · public</summary>

[Source](reductions/Reduction567.lean#L4022)

~~~lean
Ramsey567.Containers.clique_witness {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
  [DecidableRel G.Adj] {k d r b w t : ℕ} (free : ¬F.IsContained G) (hd : 0 < d) (hb : 0 < b)
  (dense : Ramsey567.Containers.Shrinks G k d) (steps : Fintype.card V * (d - 1) ^ r ≤ k * d ^ r) (size : k + r ≤ b * w)
  (room : (Fintype.card V + 1) ^ r * (2 * b) * 2 ^ w < 2 ^ t) : Fintype.card V < 2 * b * F.graphRamsey ⊤
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Containers.density_clique</code> · public</summary>

[Source](reductions/Reduction567.lean#L4055)

~~~lean
Ramsey567.Containers.density_clique {U : Type} [Fintype U] (F : SimpleGraph U)
  (h :
    ∀ (c : ℕ),
      0 < c →
        ∃ N k d r b w t G x,
          ¬F.IsContained G ∧
            0 < d ∧
              0 < b ∧
                2 ≤ t ∧
                  Ramsey567.Containers.Shrinks G k d ∧
                    N * (d - 1) ^ r ≤ k * d ^ r ∧
                      k + r ≤ b * w ∧ (N + 1) ^ r * (2 * b) * 2 ^ w < 2 ^ t ∧ 2 * b * (c * t ^ 2) ≤ N) :
  ¬F.IsRamseySizeLinear
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Containers.delete_max</code> · private</summary>

[Source](reductions/Reduction567.lean#L4094)

~~~lean
Ramsey567.Containers.delete_max {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
  (hp : 2 ≤ S.card) (d : ℕ) (small : d * Ramsey567.Scales.cross G S S < S.card ^ 2) :
  ∃ x ∈ S, d * Ramsey567.Scales.cross G (S.erase x) (S.erase x) < (S.erase x).card ^ 2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Containers.shrink_from_size</code> · public</summary>

[Source](reductions/Reduction567.lean#L4127)

~~~lean
Ramsey567.Containers.shrink_from_size {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ}
  (hk : 0 < k) (dense : ∀ (S : Finset V), S.card = k → k ^ 2 ≤ d * Ramsey567.Scales.cross G S S) :
  Ramsey567.Containers.Shrinks G k d
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Containers.compare_cliques</code> · public</summary>

[Source](reductions/Reduction567.lean#L4162)

~~~lean
Ramsey567.Containers.compare_cliques {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
  [DecidableRel G.Adj] {k d L : ℕ} (free : ¬F.IsContained G) (hk : 0 < k) (kn : k ≤ Fintype.card V) (hd : 0 < d)
  (hl : 0 < L) (length : Fintype.card V < 2 ^ L)
  (dense : ∀ (S : Finset V), S.card = k → k ^ 2 ≤ d * Ramsey567.Scales.cross G S S) :
  ∃ t, 2 ≤ t ∧ Fintype.card V * t ^ 2 < 216 * k * d * L ^ 2 * F.graphRamsey ⊤
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Additive.tangent_bound</code> · public</summary>

[Source](reductions/Reduction567.lean#L4269)

~~~lean
Ramsey567.Additive.tangent_bound {K E : Type} [Field K] [Fintype K] [AddCommGroup E] [Module K E]
  (hq : 4 < Fintype.card K) (u v a b : E) (d : K) (aniso : ∀ (x y : K), x ^ 2 - d * y ^ 2 = 0 → x = 0 ∧ y = 0)
  (f g h l : E →ₗ[K] K)
  (twist :
    h v = 0 ∧ (f v ≠ 0 ∨ g v ≠ 0) ∨
      h v ≠ 0 ∧
        ∀ (c : K),
          ∃ x y,
            have w := x • a + y • b;
            have z := w - (h w / h v) • v;
            d * f z ^ 2 - g z ^ 2 ≠ c * (x ^ 2 - d * y ^ 2)) :
  {p |
        have w := Ramsey567.Cone.chart u v a b d p.1 p.2;
        d * f w ^ 2 - g w ^ 2 + 4 * d * h w * l w = 0}.card ≤
    8 * Fintype.card K
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Strip.concentrate</code> · private</summary>

[Source](reductions/Reduction567.lean#L4316)

~~~lean
Ramsey567.Strip.concentrate {V W : Type} [Fintype W] [Nonempty W] [DecidableEq W] (S : Finset V) (F : V → Finset W)
  (m : ℕ) (many : ∀ v ∈ S, m ≤ (F v).card) : ∃ a, S.card * m ≤ Fintype.card W * {v ∈ S | a ∈ F v}.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Strip.square_fiber</code> · private</summary>

[Source](reductions/Reduction567.lean#L4333)

~~~lean
Ramsey567.Strip.square_fiber {K : Type} [Field K] [Fintype K] [DecidableEq K] (d : K) (hd : d ≠ 0) (c : K) :
  {a | a ^ 2 * d = c}.card ≤ 2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Strip.square_window</code> · public</summary>

[Source](reductions/Reduction567.lean#L4347)

~~~lean
Ramsey567.Strip.square_window {K V : Type} [Field K] [Fintype K] [DecidableEq K] (G : SimpleGraph V) (S : Finset V)
  (t d : V → K) (inc : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → d x + d y = (t x - t y) ^ 2) (nz : ∀ x ∈ S, d x ≠ 0)
  (A B C : Finset K) (safe : ∀ s ∈ A, ∀ u ∈ A, ∀ r ∈ B, ∀ v ∈ B, r + v ≠ (s - u) ^ 2)
  (safe' : ∀ s ∈ A, ∀ u ∈ A, ∀ r ∈ C, ∀ v ∈ C, r + v ≠ (s - u) ^ 2) {m : ℕ}
  (size : Fintype.card K + m ≤ 2 * (B ∪ C).card) :
  ∃ I ⊆ S, Gᶜ.IsClique ↑I ∧ S.card * m * A.card ≤ 2 * Fintype.card K ^ 2 * I.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.reservoir</code> · public</summary>

[Source](reductions/Reduction567.lean#L4429)

~~~lean
Ramsey567.Scales.reservoir {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
  (low : ∀ (R : Finset V), Fintype.card V < 2 * R.card → ∃ x ∈ R, Ramsey567.Rect.deg G R x ≤ d) :
  ∃ L, Fintype.card V ≤ 2 * L.card ∧ Ramsey567.Rect.count G Finset.univ L ≤ 2 * d * L.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.reserve_miss</code> · public</summary>

[Source](reductions/Reduction567.lean#L4465)

~~~lean
Ramsey567.Scales.reserve_miss {W V : Type} [Fintype W] [Fintype V] {H : SimpleGraph W} [DecidableRel H.Adj]
  {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V] [Nonempty V] {j : ℕ} (L S : Finset V)
  (room : 4 * Fintype.card W ≤ (L ∩ S).card) (pos : 0 < L.card) (big : L.card ≤ 2 * (L ∩ S).card)
  (h : ∀ (x : W), 0 < H.degree x) (fail : ¬H.IsContained Gᶜ)
  (hd : ∀ v ∈ S, (Ramsey567.Scales.nbr G L v).card * (4 * 2 ^ j) < L.card) :
  ¬Ramsey567.Fits H (SimpleGraph.comap (fun x => ↑x) G) {x | j ≤ Ramsey567.Scales.level H x}
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.trim_reservoir</code> · private</summary>

[Source](reductions/Reduction567.lean#L4565)

~~~lean
Ramsey567.Scales.trim_reservoir {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {j b k : ℕ}
  (size : 0 < Fintype.card V)
  (test :
    ∀ (R : Finset V), Fintype.card V < 2 * R.card → Ramsey567.Scales.Escape (SimpleGraph.comap (fun x => ↑x) G) b k)
  (small : ∀ (t : Finset V), Gᶜ.IsClique ↑t → t.card < k) :
  ∃ S L,
    Fintype.card V ≤ S.card + 8 * (20 * b) * (k * 2 ^ j) ∧
      Fintype.card V ≤ 2 * L.card ∧ ∀ x ∈ S, (Ramsey567.Scales.nbr G L x).card * (4 * 2 ^ j) < L.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.miss_subgraph</code> · public</summary>

[Source](reductions/Reduction567.lean#L4633)

~~~lean
Ramsey567.Scales.miss_subgraph {W V : Type} [Fintype W] [Fintype V] {H : SimpleGraph W} [DecidableRel H.Adj]
  {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset W} (bad : ¬Ramsey567.Fits H G s) (R : Finset V) :
  ¬Ramsey567.Fits H (SimpleGraph.comap (fun x => ↑x) G) s
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.order_at_scale</code> · public</summary>

[Source](reductions/Reduction567.lean#L4640)

~~~lean
Ramsey567.Scales.order_at_scale {U W V : Type} [Fintype W] [Fintype V] {F : SimpleGraph U} {H : SimpleGraph W}
  [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] {b D N : ℕ} (hn : 0 < N)
  (test :
    ∀ (X : Type) [inst : Fintype X] (B : SimpleGraph X) [inst_1 : DecidableRel B.Adj],
      Fintype.card X ≤ N →
        N ≤ 4 * Fintype.card X →
          ¬F.IsContained B →
            (∀ (v : X), B.degree v ≤ D) → ∀ (U : Finset W), ¬Ramsey567.Fits H B U → Ramsey567.Scales.Escape B b U.card)
  (size : Fintype.card V = N) (free : ¬F.IsContained G) (bound : ∀ (v : V), G.degree v ≤ D)
  (h : ∀ (x : W), 0 < H.degree x) (hm : (512 * (20 * b) + 32) * H.edgeSet.ncard ≤ N) : H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.to_restricted</code> · private</summary>

[Source](reductions/Reduction567.lean#L4736)

~~~lean
Ramsey567.Scales.to_restricted {U : Type} {F : SimpleGraph U} [Fintype U] {r A s b C : ℕ} (h : F.IsRamseySizeLinear) :
  Ramsey567.Scales.Restricted F r A s b C
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.target_power</code> · private</summary>

[Source](reductions/Reduction567.lean#L4741)

~~~lean
Ramsey567.Scales.target_power {r s b D m M n d A : ℕ} (hs : 0 < s) (hr : s ≤ r) (hn : 2 * n ≤ M) (hp : 0 < M)
  (ub : D ^ r ≤ b * M ^ (r - s)) (hm : 2 ^ r * b * A * m ≤ M) (lo : M < n + D * d) : 0 < d ∧ A * m ^ s ≤ d ^ r
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.screened</code> · public</summary>

[Source](reductions/Reduction567.lean#L4766)

~~~lean
Ramsey567.Scales.screened {U W V : Type} [Fintype W] [Fintype V] {F : SimpleGraph U} {H : SimpleGraph W}
  [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype U] {r A s b C : ℕ} (hs : 0 < s) (hr : s ≤ r)
  {c : ℕ}
  (test :
    ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [inst : DecidableRel K.Adj],
      (∀ (v : Fin n), 0 < K.degree v) →
        (∀ (v : Fin n), A * K.edgeSet.ncard ^ s ≤ K.degree v ^ r) →
          ∀ (X : Type) [inst_1 : Fintype X] (B : SimpleGraph X) [inst_2 : DecidableRel B.Adj],
            c * K.edgeSet.ncard ≤ Fintype.card X →
              ¬F.IsContained B →
                Ramsey567.Scales.Regime B b n →
                  ∀ (d : ℕ),
                    (∀ (x : X), B.degree x ≤ d) →
                      d ^ r ≤ C * Fintype.card X ^ (r - s) →
                        (∀ (i : Fin n), Fintype.card X < n + d * K.degree i) → K.IsContained Bᶜ)
  {D : ℕ} (hn : 0 < Fintype.card V) (free : ¬F.IsContained G) (bound : ∀ (x : V), G.degree x ≤ D)
  (upper : ∀ (n : ℕ), Fintype.card V ≤ 4 * n → D ^ r ≤ C * n ^ (r - s)) (h : ∀ (x : W), 0 < H.degree x)
  (hm : (512 * (20 * (4 * b + 2)) + 32 + 4 * c + 4 * (2 ^ r * C * A)) * H.edgeSet.ncard ≤ Fintype.card V) :
  H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.upper33</code> · public</summary>

[Source](reductions/Reduction567.lean#L4844)

~~~lean
Ramsey567.Scales.upper33 : Ramsey567.Scales.UpperTrim Erdos567.K33 3 1 Ramsey567.Scales.k33C
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.upperCube</code> · public</summary>

[Source](reductions/Reduction567.lean#L4860)

~~~lean
Ramsey567.Scales.upperCube : Ramsey567.Scales.UpperTrim Erdos567.Q3 5 2 Ramsey567.Scales.cubeC
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.screened_iff</code> · public</summary>

[Source](reductions/Reduction567.lean#L4873)

~~~lean
Ramsey567.Scales.screened_iff {U : Type} [Fintype U] {F : SimpleGraph U} {r s C : ℕ} (hs : 0 < s) (hr : s ≤ r)
  (trim : Ramsey567.Scales.UpperTrim F r s C) (A b : ℕ) : F.IsRamseySizeLinear ↔ Ramsey567.Scales.Restricted F r A s b C
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.K33_restricted</code> · public</summary>

[Source](reductions/Reduction567.lean#L4911)

~~~lean
Ramsey567.Scales.K33_restricted (A b : ℕ) :
  Erdos567.K33.IsRamseySizeLinear ↔ Ramsey567.Scales.Restricted Erdos567.K33 3 A 1 b Ramsey567.Scales.k33C
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Scales.cube_restricted</code> · public</summary>

[Source](reductions/Reduction567.lean#L4915)

~~~lean
Ramsey567.Scales.cube_restricted (A b : ℕ) :
  Erdos567.Q3.IsRamseySizeLinear ↔ Ramsey567.Scales.Restricted Erdos567.Q3 5 A 2 b Ramsey567.Scales.cubeC
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.stencil</code> · private</summary>

[Source](reductions/Reduction567.lean#L4927)

~~~lean
Ramsey567.SumHost.stencil {A : Type} [AddCommGroup A] {S : Finset A} {a b e u : A} (ha : a ∈ S) (hb : b ∈ S)
  (he : e ∈ S) (ha' : u - a ∈ S) (hb' : u - b ∈ S) (he' : u - e ∈ S) (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e)
  (ab' : a + b ≠ u) (ae' : a + e ≠ u) (be' : b + e ≠ u) :
  ∃ z c,
    c = a + b + e - u ∧
      Function.Injective z ∧
        (∀ (i : Fin 4), z i = c ∨ z i = a ∨ z i = b ∨ z i = e) ∧ ∀ (i j : Fin 4), i ≠ j → z i + z j - c ∈ S
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.realize</code> · public</summary>

[Source](reductions/Reduction567.lean#L4966)

~~~lean
Ramsey567.SumHost.realize {A : Type} [AddCommGroup A] {G : SimpleGraph A} {S : Finset A}
  (edge : ∀ (x y : A), x ≠ y → x + y ∈ S → G.Adj x y) (z : Fin 4 → A) (c t : A) (inj : Function.Injective z)
  (labels : ∀ (i j : Fin 4), i ≠ j → z i + z j - c ∈ S) (sep : ∀ (i j : Fin 4), t + t ≠ z j - z i + c) :
  Erdos567.Q3.IsContained G
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.escape_four</code> · private</summary>

[Source](reductions/Reduction567.lean#L5002)

~~~lean
Ramsey567.SumHost.escape_four {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {T : Finset A} (h : 4 < T.card)
  (p q r s : A) : ∃ x ∈ T, x ≠ p ∧ x ≠ q ∧ x ≠ r ∧ x ≠ s
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.escape_sum</code> · private</summary>

[Source](reductions/Reduction567.lean#L5010)

~~~lean
Ramsey567.SumHost.escape_sum {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {x y u : A} (h : x ≠ u - y) :
  y + x ≠ u
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.single_fiber</code> · public</summary>

[Source](reductions/Reduction567.lean#L5016)

~~~lean
Ramsey567.SumHost.single_fiber {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {G : SimpleGraph A}
  {S : Finset A} (edge : ∀ (x y : A), x ≠ y → x + y ∈ S → G.Adj x y) (free : ¬Erdos567.Q3.IsContained G) (u : A) :
  {a ∈ S | a + a = u}.card ≤ 4
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.sum_bound</code> · public</summary>

[Source](reductions/Reduction567.lean#L5087)

~~~lean
Ramsey567.SumHost.sum_bound {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {G : SimpleGraph A} {S : Finset A}
  (edge : ∀ (x y : A), x ≠ y → x + y ∈ S → G.Adj x y) (free : ¬Erdos567.Q3.IsContained G)
  (room : 16 < (Finset.image (fun a => a + a) Finset.univ).card) (u : A) : {a ∈ S | u - a ∈ S}.card ≤ 4
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.square_bound</code> · public</summary>

[Source](reductions/Reduction567.lean#L5106)

~~~lean
Ramsey567.SumHost.square_bound {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {G : SimpleGraph A}
  {S : Finset A} (edge : ∀ (x y : A), x ≠ y → x + y ∈ S → G.Adj x y) (free : ¬Erdos567.Q3.IsContained G) :
  S.card ^ 2 ≤ 4 * Fintype.card A ∨ S.card ≤ 64
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.sum_pack</code> · public</summary>

[Source](reductions/Reduction567.lean#L5139)

~~~lean
Ramsey567.SumHost.sum_pack {A W : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {G G' : SimpleGraph A}
  {S : Finset A} [DecidableRel G'.Adj] [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (edge : ∀ (x y : A), x ≠ y → x + y ∈ S → G.Adj x y) (free : ¬Erdos567.Q3.IsContained G)
  (sub : ∀ (x y : A), G'.Adj x y → x + y ∈ S) (pos : ∀ (x : W), 0 < H.degree x)
  (cheap : 130 * H.edgeSet.ncard ≤ Fintype.card A) : H.IsContained G'ᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.coset_quad</code> · private</summary>

[Source](reductions/Reduction567.lean#L5193)

~~~lean
Ramsey567.SumHost.coset_quad {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {G : SimpleGraph A} {S : Finset A}
  {a b e f u : A} (ha : a ∈ S) (hb : b ∈ S) (he : e ∈ S) (hf : f ∈ S) (az : a ≠ 0) (bz : b ≠ 0) (ez : e ≠ 0)
  (fz : f ≠ 0) (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e) (da : a + a = u) (db : b + b = u) (de : e + e = u)
  (sum : a + b = e + f) (edge : ∀ (x y : A), x ≠ y → x + y ∈ S → G.Adj x y) : Erdos567.K33.IsContained G
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.coset_bound</code> · public</summary>

[Source](reductions/Reduction567.lean#L5231)

~~~lean
Ramsey567.SumHost.coset_bound {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {G : SimpleGraph A} {S : Finset A}
  (edge : ∀ (x y : A), x ≠ y → x + y ∈ S → G.Adj x y) (free : ¬Erdos567.K33.IsContained G) (u r : A) (hr : r ≠ u) :
  have T := {a ∈ S | a + a = u};
  {a ∈ T | r - a ∈ T}.card ≤ 4
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.coset_square</code> · public</summary>

[Source](reductions/Reduction567.lean#L5254)

~~~lean
Ramsey567.SumHost.coset_square {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {G : SimpleGraph A}
  {S : Finset A} (edge : ∀ (x y : A), x ≠ y → x + y ∈ S → G.Adj x y) (free : ¬Erdos567.K33.IsContained G) (u : A) :
  {a ∈ S | a + a = u}.card ^ 2 ≤ 5 * {a | a + a = u}.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.radius</code> · private</summary>

[Source](reductions/Reduction567.lean#L5297)

~~~lean
Ramsey567.SumHost.radius {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] (I : Finset A) (f : A → ℕ) :
  (∑ u ∈ I, f u) ^ 2 ≤ I.card * ∑ u ∈ I, f u ^ 2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.doubles</code> · public</summary>

[Source](reductions/Reduction567.lean#L5317)

~~~lean
Ramsey567.SumHost.doubles {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {G : SimpleGraph A} {S : Finset A}
  (edge : ∀ (x y : A), x ≠ y → x + y ∈ S → G.Adj x y) (free : ¬Erdos567.K33.IsContained G) :
  S.card ^ 2 ≤ 5 * (Finset.image (fun a => a + a) S).card * Fintype.card A
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.three_line</code> · public</summary>

[Source](reductions/Reduction567.lean#L5350)

~~~lean
Ramsey567.SumHost.three_line {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {G : SimpleGraph A} {S : Finset A}
  (edge : ∀ (x y : A), x ≠ y → x + y ∈ S → G.Adj x y) (room : 3 < (Finset.image (fun a => a + a) Finset.univ).card)
  {a b : A} (ha : a ∈ S) (hb : b ∈ S) (he : a + a - b ∈ S) (ne : a ≠ b) (eq : a + a + a = b + b + b) :
  Erdos567.K33.IsContained G
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.triple_sheet</code> · public</summary>

[Source](reductions/Reduction567.lean#L5409)

~~~lean
Ramsey567.SumHost.triple_sheet {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {G G' : SimpleGraph A}
  {S : Finset A} (edge : ∀ (x y : A), x ≠ y → x + y ∈ S → G.Adj x y)
  (room : 3 < (Finset.image (fun a => a + a) Finset.univ).card) (free : ¬Erdos567.K33.IsContained G)
  (sub : ∀ (x y : A), G'.Adj x y → x + y ∈ S) (t : A) (T : Finset A) (inside : T ⊆ S)
  (ht : ∀ x ∈ T, x + x + x = t + t) : ∃ I, G'ᶜ.IsClique ↑I ∧ I.card = T.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.label_pack</code> · private</summary>

[Source](reductions/Reduction567.lean#L5435)

~~~lean
Ramsey567.SumHost.label_pack {A W : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {G' : SimpleGraph A}
  {S : Finset A} [DecidableRel G'.Adj] [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {c : ℕ}
  (sub : ∀ (x y : A), G'.Adj x y → x + y ∈ S) (pos : ∀ (x : W), 0 < H.degree x)
  (cheap : (2 * c + 2) * H.edgeSet.ncard ≤ Fintype.card A) {I : Finset A} (hi : G'ᶜ.IsClique ↑I)
  (le : S.card ≤ c * I.card) : H.IsContained G'ᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.doubles_pack</code> · public</summary>

[Source](reductions/Reduction567.lean#L5456)

~~~lean
Ramsey567.SumHost.doubles_pack {A W : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {G G' : SimpleGraph A}
  {S : Finset A} [DecidableRel G'.Adj] [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (edge : ∀ (x y : A), x ≠ y → x + y ∈ S → G.Adj x y) (free : ¬Erdos567.K33.IsContained G)
  (sub : ∀ (x y : A), G'.Adj x y → x + y ∈ S) {k : ℕ} (hk : (Finset.image (fun a => a + a) S).card ≤ k)
  (pos : ∀ (x : W), 0 < H.degree x) (cheap : (40 * k + 6) * H.edgeSet.ncard ≤ Fintype.card A) : H.IsContained G'ᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.SumHost.triples_pack</code> · public</summary>

[Source](reductions/Reduction567.lean#L5492)

~~~lean
Ramsey567.SumHost.triples_pack {A W : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {G G' : SimpleGraph A}
  {S : Finset A} [DecidableRel G'.Adj] [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (edge : ∀ (x y : A), x ≠ y → x + y ∈ S → G.Adj x y) (free : ¬Erdos567.K33.IsContained G)
  (sub : ∀ (x y : A), G'.Adj x y → x + y ∈ S) (room : 3 < (Finset.image (fun a => a + a) Finset.univ).card)
  (halves : ∀ x ∈ S, ∃ t, x + x + x = t + t) {k : ℕ} (hk : (Finset.image (fun a => a + a + a) S).card ≤ k)
  (pos : ∀ (x : W), 0 < H.degree x) (cheap : (2 * k + 2) * H.edgeSet.ncard ≤ Fintype.card A) : H.IsContained G'ᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.uncovered</code> · private</summary>

[Source](reductions/Reduction567.lean#L5525)

~~~lean
Ramsey567.Derivative.uncovered (f : Fin 4 → Fin 4) : ∃ i j, i ≠ j ∧ f i ≠ j ∧ f j ≠ i
~~~

Axioms <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.punctures</code> · public</summary>

[Source](reductions/Reduction567.lean#L5545)

~~~lean
Ramsey567.Derivative.punctures {K V : Type} [Field K] [AddCommGroup V] [Module K V] {h : Fin 4 → V}
  (D : Ramsey567.Derivative.Directions K h) (c : Fin 4 → V)
  (dis : ∀ (x : V) (i j : Fin 4), i ≠ j → ∀ (a b : K), a ≠ 0 → b ≠ 0 → x + a • h i = c i → x + b • h j = c j → False) :
  ∃ i j, i ≠ j ∧ c i = c j
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.collide</code> · private</summary>

[Source](reductions/Reduction567.lean#L5591)

~~~lean
Ramsey567.Derivative.collide {K V : Type} [Field K] [AddCommGroup V] [Module K V] {f : V → K}
  {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K} {B : V →ₗ[K] V →ₗ[K] K} (law : Ramsey567.Derivative.Law f T B) (x s h w : V) (a : K)
  (m : x + x + a • h = w) (center : ((T s) h) (w + s) + (B s) h = 0) :
  f (x + a • h + s) - f (x + a • h) = f (x + s) - f x
~~~

Axioms <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.center</code> · public</summary>

[Source](reductions/Reduction567.lean#L5597)

~~~lean
Ramsey567.Derivative.center {K V : Type} [Field K] [AddCommGroup V] [Module K V] {f : V → K}
  {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K} {B : V →ₗ[K] V →ₗ[K] K} {h : Fin 4 → V} (D : Ramsey567.Derivative.Directions K h)
  (odd : 2 ≠ 0) (law : Ramsey567.Derivative.Law f T B) (u v : V) (good : Ramsey567.Derivative.Good f u v)
  (sol : ∀ (i : Fin 4) (r s : K), ∃ x, ((T u) (h i)) x = r ∧ ((T v) (h i)) x = s) :
  ∃ w, ∀ (z : V), ((T u) z) (w + u) + (B u) z = 0 ∧ ((T v) z) (w + v) + (B v) z = 0
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.incompatible</code> · public</summary>

[Source](reductions/Reduction567.lean#L5636)

~~~lean
Ramsey567.Derivative.incompatible {K V : Type} [Field K] [AddCommGroup V] [Module K V] {f : V → K}
  {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K} {B : V →ₗ[K] V →ₗ[K] K} {h : Fin 4 → V} (D : Ramsey567.Derivative.Directions K h)
  (odd : 2 ≠ 0) (law : Ramsey567.Derivative.Law f T B) (u v : V) (good : Ramsey567.Derivative.Good f u v)
  (again : Ramsey567.Derivative.Good f (u + u) v)
  (sol : ∀ (i : Fin 4) (r s : K), ∃ x, ((T u) (h i)) x = r ∧ ((T v) (h i)) x = s)
  (sep : ∀ (x : V), (∀ (z : V), ((T v) z) x = 0) → x = 0) (large : ∃ z, ((T u) z) u ≠ 0) : False
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.good_of_free</code> · public</summary>

[Source](reductions/Reduction567.lean#L5668)

~~~lean
Ramsey567.Derivative.good_of_free {K V : Type} [Field K] [AddCommGroup V] [Module K V] {f : V → K} [Fintype V]
  [Fintype K] [DecidableEq V] [DecidableEq K] {G : SimpleGraph (V × K)}
  (room : 9 < (Finset.image (fun a => a + a) Finset.univ).card)
  (edge : ∀ (x y : V × K), x ≠ y → f (x.1 + y.1) = x.2 + y.2 → G.Adj x y) (free : ¬Erdos567.K33.IsContained G) {u v : V}
  (hu : u ≠ 0) (hv : v ≠ 0) (ne : u ≠ v) : Ramsey567.Derivative.Good f u v
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.sym_span</code> · private</summary>

[Source](reductions/Reduction567.lean#L5720)

~~~lean
Ramsey567.Derivative.sym_span {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
  [DecidableEq V] {v w : V} (s : Ramsey567.Derivative.Spans K v w) : Ramsey567.Derivative.Spans K w v
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.zero_line</code> · private</summary>

[Source](reductions/Reduction567.lean#L5725)

~~~lean
Ramsey567.Derivative.zero_line {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
  [DecidableEq V] (v : V) : 0 ∈ Ramsey567.Derivative.line K v
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.avoid_line</code> · private</summary>

[Source](reductions/Reduction567.lean#L5728)

~~~lean
Ramsey567.Derivative.avoid_line {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
  [DecidableEq V] {v w : V} (hw : w ∉ Ramsey567.Derivative.line K v) {a b : K} (hb : b ≠ 0) : a • v ≠ b • w
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.gen</code> · private</summary>

[Source](reductions/Reduction567.lean#L5735)

~~~lean
Ramsey567.Derivative.gen {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V] [DecidableEq V]
  (card : Fintype.card V = Fintype.card K ^ 2) {v w : V} (hv : v ≠ 0) (hw : w ∉ Ramsey567.Derivative.line K v) :
  Ramsey567.Derivative.Spans K v w
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.outside</code> · private</summary>

[Source](reductions/Reduction567.lean#L5757)

~~~lean
Ramsey567.Derivative.outside {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
  [DecidableEq V] (card : Fintype.card V = Fintype.card K ^ 2) (q : 5 ≤ Fintype.card K) (S : Finset V)
  (size : S.card ≤ 5) : ∃ x, x ≠ 0 ∧ ∀ v ∈ S, x ∉ Ramsey567.Derivative.line K v
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.vanish</code> · private</summary>

[Source](reductions/Reduction567.lean#L5797)

~~~lean
Ramsey567.Derivative.vanish {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V] [DecidableEq V]
  {x y : V} (span : Ramsey567.Derivative.Spans K x y) (l : V →ₗ[K] K) (hx : l x = 0) (hy : l y = 0) (z : V) : l z = 0
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.radical</code> · private</summary>

[Source](reductions/Reduction567.lean#L5802)

~~~lean
Ramsey567.Derivative.radical {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
  [DecidableEq V] {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K} (sym : Ramsey567.Derivative.Symmetric T)
  (active : Ramsey567.Derivative.Active T) {u v z : V} (span : Ramsey567.Derivative.Spans K u v) (nz : z ≠ 0)
  (hu : ∀ (t : V), ((T u) z) t = 0) (hv : ∀ (t : V), ((T v) z) t = 0) : False
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.two_lines</code> · public</summary>

[Source](reductions/Reduction567.lean#L5813)

~~~lean
Ramsey567.Derivative.two_lines {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
  [DecidableEq V] {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K} (card : Fintype.card V = Fintype.card K ^ 2)
  (sym : Ramsey567.Derivative.Symmetric T) (active : Ramsey567.Derivative.Active T) :
  ∃ a b,
    ∀ (w : V), Ramsey567.Derivative.Singular T w → w ∈ Ramsey567.Derivative.line K a ∨ w ∈ Ramsey567.Derivative.line K b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.four_good</code> · public</summary>

[Source](reductions/Reduction567.lean#L5861)

~~~lean
Ramsey567.Derivative.four_good {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
  [DecidableEq V] {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K} (card : Fintype.card V = Fintype.card K ^ 2) (q : 5 ≤ Fintype.card K)
  (sym : Ramsey567.Derivative.Symmetric T) (active : Ramsey567.Derivative.Active T) :
  ∃ h, Ramsey567.Derivative.Directions K h ∧ ∀ (i : Fin 4), ¬Ramsey567.Derivative.Singular T (h i)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.double_ne</code> · private</summary>

[Source](reductions/Reduction567.lean#L5906)

~~~lean
Ramsey567.Derivative.double_ne {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
  [DecidableEq V] {x : V} (odd : 2 ≠ 0) (nz : x ≠ 0) : x + x ≠ 0
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.active_of_good</code> · private</summary>

[Source](reductions/Reduction567.lean#L5910)

~~~lean
Ramsey567.Derivative.active_of_good {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
  [DecidableEq V] {f : V → K} {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K} {B : V →ₗ[K] V →ₗ[K] K}
  (card : Fintype.card V = Fintype.card K ^ 2) (q : 5 ≤ Fintype.card K) (odd : 2 ≠ 0)
  (law : Ramsey567.Derivative.Law f T B) (good : ∀ (u v : V), u ≠ 0 → v ≠ 0 → u ≠ v → Ramsey567.Derivative.Good f u v) :
  Ramsey567.Derivative.Active T
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.solves</code> · private</summary>

[Source](reductions/Reduction567.lean#L5935)

~~~lean
Ramsey567.Derivative.solves {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V] [DecidableEq V]
  {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K} {h u v : V} (card : Fintype.card V = Fintype.card K ^ 2)
  (sym : Ramsey567.Derivative.Symmetric T) (reg : ¬Ramsey567.Derivative.Singular T h)
  (s : Ramsey567.Derivative.Spans K u v) (a b : K) : ∃ x, ((T u) h) x = a ∧ ((T v) h) x = b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.not_good</code> · public</summary>

[Source](reductions/Reduction567.lean#L5954)

~~~lean
Ramsey567.Derivative.not_good {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
  [DecidableEq V] {f : V → K} {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K} {B : V →ₗ[K] V →ₗ[K] K}
  (card : Fintype.card V = Fintype.card K ^ 2) (q : 5 ≤ Fintype.card K) (odd : 2 ≠ 0)
  (sym : Ramsey567.Derivative.Symmetric T) (law : Ramsey567.Derivative.Law f T B) :
  ¬∀ (u v : V), u ≠ 0 → v ≠ 0 → u ≠ v → Ramsey567.Derivative.Good f u v
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.forced</code> · public</summary>

[Source](reductions/Reduction567.lean#L5978)

~~~lean
Ramsey567.Derivative.forced {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V] [DecidableEq V]
  {f : V → K} {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K} {B : V →ₗ[K] V →ₗ[K] K} [DecidableEq K] {G : SimpleGraph (V × K)}
  (card : Fintype.card V = Fintype.card K ^ 2) (q : 5 ≤ Fintype.card K) (odd : 2 ≠ 0)
  (sym : Ramsey567.Derivative.Symmetric T) (law : Ramsey567.Derivative.Law f T B)
  (edge : ∀ (x y : V × K), x ≠ y → f (x.1 + y.1) = x.2 + y.2 → G.Adj x y) : Erdos567.K33.IsContained G
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.cubic_law</code> · public</summary>

[Source](reductions/Reduction567.lean#L6003)

~~~lean
Ramsey567.Derivative.cubic_law {K V : Type} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K)
  (B : V →ₗ[K] V →ₗ[K] K) (l : V →ₗ[K] K) (c : K) (sym : Ramsey567.Derivative.Symmetric T)
  (sb : ∀ (x y : V), (B x) y = (B y) x) :
  Ramsey567.Derivative.Law (fun x => ((T x) x) x + (B x) x + l x + c) (3 • T) (2 • B)
~~~

Axioms <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Derivative.cubic_forced</code> · public</summary>

[Source](reductions/Reduction567.lean#L6010)

~~~lean
Ramsey567.Derivative.cubic_forced {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
  [DecidableEq V] [DecidableEq K] {G : SimpleGraph (V × K)} (card : Fintype.card V = Fintype.card K ^ 2)
  (q : 5 ≤ Fintype.card K) (odd : 2 ≠ 0) (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (B : V →ₗ[K] V →ₗ[K] K) (l : V →ₗ[K] K) (c : K)
  (sym : Ramsey567.Derivative.Symmetric T) (sb : ∀ (x y : V), (B x) y = (B y) x)
  (edge :
    ∀ (x y : V × K),
      x ≠ y →
        have z := x.1 + y.1;
        ((T z) z) z + (B z) z + l z + c = x.2 + y.2 → G.Adj x y) :
  Erdos567.K33.IsContained G
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.heavy_symm</code> · public</summary>

[Source](reductions/Reduction567.lean#L6042)

~~~lean
Ramsey567.Rect.heavy_symm {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : Finset V} {x y : V}
  (h : Ramsey567.Rect.heavy G b x y) : Ramsey567.Rect.heavy G b y x
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.fourth</code> · private</summary>

[Source](reductions/Reduction567.lean#L6045)

~~~lean
Ramsey567.Rect.fourth {V : Type} [DecidableEq V] {s : Finset V} (h : 4 < s.card) (x y z w : V) :
  ∃ t ∈ s, t ≠ x ∧ t ≠ y ∧ t ≠ z ∧ t ≠ w
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.no_heavy</code> · public</summary>

[Source](reductions/Reduction567.lean#L6056)

~~~lean
Ramsey567.Rect.no_heavy {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V} {p : V}
  (free : ¬Erdos567.Q3.IsContained G) (hp : p ∉ a) (hub : ∀ t ∈ b, G.Adj p t) {q : V} (hq : q ∈ b) {x y z : V}
  (hx : x ∈ Ramsey567.Rect.nbr G a q) (hy : y ∈ Ramsey567.Rect.nbr G a q) (hz : z ∈ Ramsey567.Rect.nbr G a q)
  (hxy : Ramsey567.Rect.heavy G b x y) (hyz : Ramsey567.Rect.heavy G b y z) (hzx : Ramsey567.Rect.heavy G b z x) : False
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.light_mass</code> · public</summary>

[Source](reductions/Reduction567.lean#L6104)

~~~lean
Ramsey567.Rect.light_mass {V : Type} [DecidableEq V] (a : Finset V) (w : V → ℕ) (R : V → V → Prop) [DecidableRel R]
  (sym : ∀ (x y : V), R x y → R y x) (no : ∀ x ∈ a, ∀ y ∈ a, ∀ z ∈ a, R x y → R y z → R z x → False) :
  (∑ x ∈ a, w x) ^ 2 ≤ 2 * ∑ x ∈ a, ∑ y ∈ a, if R x y then 0 else w x * w y
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.pairs_swap</code> · public</summary>

[Source](reductions/Reduction567.lean#L6161)

~~~lean
Ramsey567.Rect.pairs_swap {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Finset V)
  (f : V → V → ℕ) :
  ∑ q ∈ b, ∑ x ∈ Ramsey567.Rect.nbr G a q, ∑ y ∈ Ramsey567.Rect.nbr G a q, f x y =
    ∑ x ∈ a, ∑ y ∈ a, (Ramsey567.Rect.common G b x y).card * f x y
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.pairs_cap</code> · public</summary>

[Source](reductions/Reduction567.lean#L6184)

~~~lean
Ramsey567.Rect.pairs_cap {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} (a b : Finset V)
  (w : V → ℕ) (f : V → V → ℕ) (diag : ∀ x ∈ a, f x x ≤ w x * w x)
  (off : ∀ x ∈ a, ∀ y ∈ a, x ≠ y → (Ramsey567.Rect.common G b x y).card * f x y ≤ c * (w x * w y)) :
  ∑ q ∈ b, ∑ x ∈ Ramsey567.Rect.nbr G a q, ∑ y ∈ Ramsey567.Rect.nbr G a q, f x y ≤
    c * (∑ x ∈ a, w x) ^ 2 + ∑ x ∈ a, Ramsey567.Rect.deg G b x * w x ^ 2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.cube_moment</code> · public</summary>

[Source](reductions/Reduction567.lean#L6205)

~~~lean
Ramsey567.Rect.cube_moment {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V} {p : V}
  (free : ¬Erdos567.Q3.IsContained G) (hp : p ∉ a) (hub : ∀ t ∈ b, G.Adj p t) (w : V → ℕ) :
  ∑ q ∈ b, (∑ x ∈ Ramsey567.Rect.nbr G a q, w x) ^ 2 ≤
    2 * (4 * (∑ x ∈ a, w x) ^ 2 + ∑ x ∈ a, Ramsey567.Rect.deg G b x * w x ^ 2)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.common_cap</code> · public</summary>

[Source](reductions/Reduction567.lean#L6233)

~~~lean
Ramsey567.Rect.common_cap {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : Finset V} {p : V}
  (free : ¬Erdos567.K33.IsContained G) (hub : ∀ t ∈ b, G.Adj p t) {x y : V} (xp : x ≠ p) (yp : y ≠ p) (ne : x ≠ y) :
  (Ramsey567.Rect.common G b x y).card ≤ 2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.k33_moment</code> · public</summary>

[Source](reductions/Reduction567.lean#L6254)

~~~lean
Ramsey567.Rect.k33_moment {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V} {p : V}
  (free : ¬Erdos567.K33.IsContained G) (hp : p ∉ a) (hub : ∀ t ∈ b, G.Adj p t) (w : V → ℕ) :
  ∑ q ∈ b, (∑ x ∈ Ramsey567.Rect.nbr G a q, w x) ^ 2 ≤
    2 * (∑ x ∈ a, w x) ^ 2 + ∑ x ∈ a, Ramsey567.Rect.deg G b x * w x ^ 2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.cube_local</code> · public</summary>

[Source](reductions/Reduction567.lean#L6268)

~~~lean
Ramsey567.Rect.cube_local {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V} {p : V}
  (free : ¬Erdos567.Q3.IsContained G) (hp : p ∉ a) (hub : ∀ t ∈ b, G.Adj p t) :
  ∑ q ∈ b, Ramsey567.Rect.deg G a q ^ 2 ≤ 8 * a.card ^ 2 + 2 * Ramsey567.Rect.count G a b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Rect.k33_local</code> · public</summary>

[Source](reductions/Reduction567.lean#L6275)

~~~lean
Ramsey567.Rect.k33_local {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : Finset V} {p : V}
  (free : ¬Erdos567.K33.IsContained G) (hp : p ∉ a) (hub : ∀ t ∈ b, G.Adj p t) :
  ∑ q ∈ b, Ramsey567.Rect.deg G a q ^ 2 ≤ 2 * a.card ^ 2 + Ramsey567.Rect.count G a b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.twice_mono</code> · private</summary>

[Source](reductions/Reduction567.lean#L6326)

~~~lean
Ramsey567.Peel.twice_mono {V : Type} {S : Finset V} {D : Finset (V × V)} {T : Finset V} {E : Finset (V × V)}
  (h : ∀ (x y : V), Ramsey567.Peel.seen T E x y → Ramsey567.Peel.seen S D x y) {x y z : V}
  (m : Ramsey567.Peel.twice T E x y z) : Ramsey567.Peel.twice S D x y z
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.erase_good</code> · public</summary>

[Source](reductions/Reduction567.lean#L6334)

~~~lean
Ramsey567.Peel.erase_good {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
  {D : Finset (V × V)} {d t : ℕ} (h : Ramsey567.Peel.Good G d t S D) {x : V} (hx : x ∈ S)
  (small : (Ramsey567.Peel.live G S D x).card ≤ d) : Ramsey567.Peel.Good G d t (S.erase x) D
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.block_card</code> · private</summary>

[Source](reductions/Reduction567.lean#L6384)

~~~lean
Ramsey567.Peel.block_card {V : Type} [DecidableEq V] (x y z : V) : (Ramsey567.Peel.block x y z).card ≤ 6
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.all_live</code> · private</summary>

[Source](reductions/Reduction567.lean#L6390)

~~~lean
Ramsey567.Peel.all_live {V : Type} {S : Finset V} {D : Finset (V × V)} {x y z : V} (h : Ramsey567.Peel.twice S D x y z)
  (xy : (x, y) ∉ D) (yz : (y, z) ∉ D) (zx : (z, x) ∉ D) : x ∈ S ∧ y ∈ S ∧ z ∈ S
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.new_triangles</code> · private</summary>

[Source](reductions/Reduction567.lean#L6397)

~~~lean
Ramsey567.Peel.new_triangles {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {D : Finset (V × V)} {x y : V} (hx : x ∈ S) (hy : y ∈ S)
  (sym : ∀ (a b : V), (a, b) ∈ D → (b, a) ∈ D ∧ G.Adj a b) :
  Ramsey567.Peel.burnt G S (insert (x, y) (insert (y, x) D)) ⊆
    Ramsey567.Peel.burnt G S D ∪
      (Ramsey567.Peel.live G S D x ∩ Ramsey567.Peel.live G S D y).biUnion (Ramsey567.Peel.block x y)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.mark_good</code> · public</summary>

[Source](reductions/Reduction567.lean#L6434)

~~~lean
Ramsey567.Peel.mark_good {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
  {D : Finset (V × V)} {d t : ℕ} (h : Ramsey567.Peel.Good G d t S D) {x y : V} (hx : x ∈ S)
  (hy : y ∈ Ramsey567.Peel.live G S D x)
  (small : (Ramsey567.Peel.live G S D x ∩ Ramsey567.Peel.live G S D y).card ≤ t) :
  Ramsey567.Peel.Good G d t S (insert (x, y) (insert (y, x) D))
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.terminal</code> · public</summary>

[Source](reductions/Reduction567.lean#L6468)

~~~lean
Ramsey567.Peel.terminal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d t : ℕ) :
  ∃ S D,
    Ramsey567.Peel.Good G d t S D ∧
      (∀ x ∈ S, d < (Ramsey567.Peel.live G S D x).card) ∧
        ∀ x ∈ S, ∀ y ∈ Ramsey567.Peel.live G S D x, t < (Ramsey567.Peel.live G S D x ∩ Ramsey567.Peel.live G S D y).card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.rows</code> · public</summary>

[Source](reductions/Reduction567.lean#L6500)

~~~lean
Ramsey567.Peel.rows {V : Type} [Fintype V] [DecidableEq V] {W : Type} [Fintype W] [DecidableEq W] (E : Finset (V × W)) :
  ∑ x, (Ramsey567.Peel.row E x).card = E.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.wedges</code> · public</summary>

[Source](reductions/Reduction567.lean#L6508)

~~~lean
Ramsey567.Peel.wedges {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
  {D : Finset (V × V)} {d t : ℕ} (h : Ramsey567.Peel.Good G d t S D) :
  ∑ x, Ramsey567.Scales.cross G (Ramsey567.Peel.row D x) (Ramsey567.Peel.row D x) ≤ 6 * t * D.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.marks</code> · public</summary>

[Source](reductions/Reduction567.lean#L6530)

~~~lean
Ramsey567.Peel.marks {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
  {D : Finset (V × V)} {d t k : ℕ} (h : Ramsey567.Peel.Good G d t S D)
  (tiny : ∀ (I : Finset V), Gᶜ.IsClique ↑I → I.card ≤ k) : D.card ≤ 2 * (4 * (12 * t + 1) + 2) * k * Fintype.card V
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.lost</code> · public</summary>

[Source](reductions/Reduction567.lean#L6561)

~~~lean
Ramsey567.Peel.lost {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
  {D : Finset (V × V)} {d t : ℕ} (h : Ramsey567.Peel.Good G d t S D) :
  ∑ x ∈ Finset.univ \ S, G.degree x ≤ D.card + 2 * d * (Finset.univ \ S).card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.rich_of_tiny</code> · public</summary>

[Source](reductions/Reduction567.lean#L6594)

~~~lean
Ramsey567.Peel.rich_of_tiny {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k t r : ℕ}
  (hk : 0 < k) (tiny : ∀ (I : Finset V), Gᶜ.IsClique ↑I → I.card ≤ k)
  (high : ∀ (x : V), 2 * r * Ramsey567.Peel.cost t * k ≤ G.degree x) : Ramsey567.Peel.Rich G k t r
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.triangle_iff</code> · public</summary>

[Source](reductions/Reduction567.lean#L6632)

~~~lean
Ramsey567.Peel.triangle_iff {U : Type} [Fintype U] {F : SimpleGraph U} {r s C : ℕ} (hs : 0 < s) (hr : s ≤ r)
  (trim : Ramsey567.Scales.UpperTrim F r s C) (A b t j : ℕ) :
  F.IsRamseySizeLinear ↔ Ramsey567.Peel.TriangleTest F r A s b C t j
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.K33_triangles</code> · public</summary>

[Source](reductions/Reduction567.lean#L6670)

~~~lean
Ramsey567.Peel.K33_triangles (A b t j : ℕ) :
  Erdos567.K33.IsRamseySizeLinear ↔ Ramsey567.Peel.TriangleTest Erdos567.K33 3 A 1 b Ramsey567.Scales.k33C t j
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.cube_triangles</code> · public</summary>

[Source](reductions/Reduction567.lean#L6674)

~~~lean
Ramsey567.Peel.cube_triangles (A b t j : ℕ) :
  Erdos567.Q3.IsRamseySizeLinear ↔ Ramsey567.Peel.TriangleTest Erdos567.Q3 5 A 2 b Ramsey567.Scales.cubeC t j
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.link_mem</code> · public</summary>

[Source](reductions/Reduction567.lean#L6692)

~~~lean
Ramsey567.Peel.link_mem {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
  {D : Finset (V × V)} {x y : V} : y ∈ Ramsey567.Peel.link G S D x ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y ∧ (x, y) ∉ D
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.link_sym</code> · public</summary>

[Source](reductions/Reduction567.lean#L6695)

~~~lean
Ramsey567.Peel.link_sym {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
  {D : Finset (V × V)} {d t : ℕ} (h : Ramsey567.Peel.Good G d t S D) {x y : V} (he : y ∈ Ramsey567.Peel.link G S D x) :
  x ∈ Ramsey567.Peel.link G S D y
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.link_loss</code> · public</summary>

[Source](reductions/Reduction567.lean#L6706)

~~~lean
Ramsey567.Peel.link_loss {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
  {D : Finset (V × V)} (p : V) {A : Finset V} (sub : A ⊆ Ramsey567.Peel.link G S D p) :
  Ramsey567.Scales.cross G A A ≤
    Ramsey567.Peel.inside G S D A + (Ramsey567.Peel.row (Ramsey567.Peel.burnt G S D) p).card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.deficit</code> · public</summary>

[Source](reductions/Reduction567.lean#L6736)

~~~lean
Ramsey567.Peel.deficit {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
  {D : Finset (V × V)} {d t : ℕ} (h : Ramsey567.Peel.Good G d t S D) (u : ℕ) :
  ∑ p, Ramsey567.Peel.defects G S D u p ≤ u * Fintype.card V ^ 2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.tail_est</code> · private</summary>

[Source](reductions/Reduction567.lean#L6777)

~~~lean
Ramsey567.Peel.tail_est {V : Type} [Fintype V] [DecidableEq V] (f g : V → ℕ) (S : Finset V) {j a : ℕ} (ha : 0 < a)
  (low : ∀ x ∈ S, a ≤ g x) (upper : j ^ 2 * ∑ x, f x ≤ a * Fintype.card V) :
  j * {x ∈ S | g x < j * f x}.card ≤ Fintype.card V
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.many_strong</code> · public</summary>

[Source](reductions/Reduction567.lean#L6798)

~~~lean
Ramsey567.Peel.many_strong {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {D : Finset (V × V)} {δ d t k j : ℕ} (pos : 0 < δ) (h : Ramsey567.Peel.Good G d t S D)
  (deg : ∀ x ∈ S, δ < 4 * (Ramsey567.Peel.live G S D x).card) (tiny : ∀ (I : Finset V), Gᶜ.IsClique ↑I → I.card ≤ k)
  (loc : 4 * j * (4 * (t + 1) + 2) * k ≤ δ) (mass : 24 * j ^ 2 * t * Ramsey567.Peel.cost t * k ≤ δ)
  (sq : 16 * j ^ 2 * t * Fintype.card V ≤ δ ^ 2) :
  ∃ R ⊆ S, j * (S \ R).card ≤ 2 * Fintype.card V ∧ ∀ p ∈ R, Ramsey567.Peel.Strong G S D t j p
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.links_of_tiny</code> · public</summary>

[Source](reductions/Reduction567.lean#L6890)

~~~lean
Ramsey567.Peel.links_of_tiny {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  [Nonempty V] {k t j : ℕ} (hk : 0 < k) (tiny : ∀ (I : Finset V), Gᶜ.IsClique ↑I → I.card ≤ k)
  (high :
    ∀ (y : V),
      Ramsey567.Peel.factor t j * k < G.degree y ∧ Ramsey567.Peel.factor t j * Fintype.card V < G.degree y ^ 2) :
  Ramsey567.Peel.Links G k t j
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.link_iff</code> · public</summary>

[Source](reductions/Reduction567.lean#L6934)

~~~lean
Ramsey567.Peel.link_iff {U : Type} [Fintype U] {F : SimpleGraph U} {r s C : ℕ} (hs : 0 < s) (hr : s ≤ r)
  (trim : Ramsey567.Scales.UpperTrim F r s C) (A b t j : ℕ) :
  F.IsRamseySizeLinear ↔ Ramsey567.Peel.LinkTest F r A s b C t j
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.K33_links</code> · public</summary>

[Source](reductions/Reduction567.lean#L6964)

~~~lean
Ramsey567.Peel.K33_links (A b t j : ℕ) :
  Erdos567.K33.IsRamseySizeLinear ↔ Ramsey567.Peel.LinkTest Erdos567.K33 3 A 1 b Ramsey567.Scales.k33C t j
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Peel.cube_links</code> · public</summary>

[Source](reductions/Reduction567.lean#L6968)

~~~lean
Ramsey567.Peel.cube_links (A b t j : ℕ) :
  Erdos567.Q3.IsRamseySizeLinear ↔ Ramsey567.Peel.LinkTest Erdos567.Q3 5 A 2 b Ramsey567.Scales.cubeC t j
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Split.shrink</code> · public</summary>

[Source](reductions/Reduction567.lean#L6989)

~~~lean
Ramsey567.Split.shrink {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V] {H : SimpleGraph W}
  {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (bd : ∀ (x : V), G.degree x ≤ d) {s a : Finset W} {R : Finset V}
  (fail : ¬Ramsey567.Split.Place H G s R) (ok : Ramsey567.Split.Place H G (s \ a) R) :
  ∃ T ⊆ R, ¬Ramsey567.Split.Place H G a T ∧ R.card ≤ T.card + (s \ a).card + (Ramsey567.Split.boundary H s a).card * d
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Split.robust</code> · public</summary>

[Source](reductions/Reduction567.lean#L7045)

~~~lean
Ramsey567.Split.robust {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V] {H : SimpleGraph W}
  {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] {d L : ℕ} (r : ℕ) (len : Fintype.card W < 2 ^ L)
  (bd : ∀ (x : V), G.degree x ≤ d) (fail : ¬H.IsContained Gᶜ) :
  ∃ s R,
    s.Nonempty ∧
      ¬Ramsey567.Split.Place H G s R ∧
        Fintype.card V + s.card ≤ R.card + Fintype.card W + L * (r * d) ∧
          (∀ a ⊆ s, a.card < s.card → Ramsey567.Split.Place H G a R) ∧
            ∀ a ⊆ s, a.Nonempty → 2 * a.card ≤ s.card → r < (Ramsey567.Split.boundary H s a).card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Split.potential</code> · public</summary>

[Source](reductions/Reduction567.lean#L7097)

~~~lean
Ramsey567.Split.potential {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V] {H : SimpleGraph W}
  {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] {d : ℕ} (f : Finset W → ℕ)
  (mono : ∀ (a s : Finset W), a ⊆ s → f a ≤ f s) (bd : ∀ (x : V), G.degree x ≤ d) (fail : ¬H.IsContained Gᶜ) :
  ∃ s R,
    s.Nonempty ∧
      ¬Ramsey567.Split.Place H G s R ∧
        Fintype.card V + s.card + f s * d ≤ R.card + Fintype.card W + f Finset.univ * d ∧
          (∀ a ⊆ s, a.card < s.card → Ramsey567.Split.Place H G a R) ∧
            ∀ a ⊆ s, a.Nonempty → a.card < s.card → f s < f a + (Ramsey567.Split.boundary H s a).card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

### [Core567](blocks/Core567.lean) · 18 declarations

<details>
<summary><code>Ramsey567.extend</code> · private</summary>

[Source](blocks/Core567.lean#L56)

~~~lean
Ramsey567.extend {V : Type} {G : SimpleGraph V} {a : ℕ} {s u : Finset V} {x : V} (hx : x ∈ s)
  (hu : ∀ y ∈ u, y ∈ s ∧ G.Adj x y) (p : Ramsey567.Patch G u a) : Ramsey567.Patch G s (a + 1)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.patch_or</code> · private</summary>

[Source](blocks/Core567.lean#L66)

~~~lean
Ramsey567.patch_or {V : Type} (G : SimpleGraph V) (a b : ℕ) (s : Finset V) (hs : 2 ^ (a + b) ≤ s.card) :
  Ramsey567.Patch G s a ∨ Ramsey567.Patch Gᶜ s b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.patch_copy</code> · private</summary>

[Source](blocks/Core567.lean#L94)

~~~lean
Ramsey567.patch_copy {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype W] {s : Finset V}
  (p : Ramsey567.Patch G s (Fintype.card W)) : H.IsContained G
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.threshold</code> · public</summary>

[Source](blocks/Core567.lean#L104)

~~~lean
Ramsey567.threshold {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) {n : ℕ} :
  G.graphRamsey H ≤ n ↔ ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.linear_iff</code> · public</summary>

[Source](blocks/Core567.lean#L119)

~~~lean
Ramsey567.linear_iff {V : Type} [Fintype V] (G : SimpleGraph V) :
  G.IsRamseySizeLinear ↔
    ∃ k,
      0 < k ∧
        ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [inst : DecidableRel H.Adj],
          (∀ (v : Fin n), 0 < H.degree v) →
            ∀ (C : SimpleGraph (Fin (k * H.edgeSet.ncard))), ¬G.IsContained C → H.IsContained Cᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.fits_independent</code> · public</summary>

[Source](blocks/Core567.lean#L148)

~~~lean
Ramsey567.fits_independent {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty V] {s : Finset W}
  {t : Finset V} (ht : Gᶜ.IsClique ↑t) (h : s.card ≤ t.card) : Ramsey567.Fits H G s
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.fits_top</code> · public</summary>

[Source](blocks/Core567.lean#L167)

~~~lean
Ramsey567.fits_top {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype W] :
  Ramsey567.Fits H G Finset.univ ↔ H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.fits_insert</code> · public</summary>

[Source](blocks/Core567.lean#L175)

~~~lean
Ramsey567.fits_insert {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype W] [Fintype V] [DecidableRel H.Adj]
  [DecidableRel G.Adj] [DecidableEq W] {s : Finset W} {x : W} (hx : x ∉ s) (h : Ramsey567.Fits H G s) {d : ℕ}
  (hd : ∀ (v : V), G.degree v ≤ d) (room : s.card + (H.neighborFinset x ∩ s).card * d < Fintype.card V) :
  Ramsey567.Fits H G (insert x s)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.degree_mass</code> · public</summary>

[Source](blocks/Core567.lean#L222)

~~~lean
Ramsey567.degree_mass {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
  ∑ v, H.degree v = 2 * H.edgeSet.ncard
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.order_le</code> · public</summary>

[Source](blocks/Core567.lean#L226)

~~~lean
Ramsey567.order_le {W : Type} {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj] (h : ∀ (v : W), 0 < H.degree v) :
  Fintype.card W ≤ 2 * H.edgeSet.ncard
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.critical</code> · public</summary>

[Source](blocks/Core567.lean#L232)

~~~lean
Ramsey567.critical {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype W] [Fintype V] [DecidableRel H.Adj]
  [DecidableRel G.Adj] [Nonempty V] [DecidableEq W] (fail : ¬H.IsContained Gᶜ) {d : ℕ}
  (hd : ∀ (v : V), G.degree v ≤ d) :
  ∃ s,
    ¬Ramsey567.Fits H G s ∧
      s.Nonempty ∧
        (∀ x ∈ s, Fintype.card V < s.card + (H.neighborFinset x ∩ s).card * d) ∧
          s.card * (Fintype.card V + 1 - s.card) ≤ 2 * H.edgeSet.ncard * d
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.pack</code> · public</summary>

[Source](blocks/Core567.lean#L273)

~~~lean
Ramsey567.pack {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype W] [Fintype V] [DecidableRel H.Adj]
  [DecidableRel G.Adj] [Nonempty V] (h : ∀ (v : W), 0 < H.degree v) {d : ℕ} (hd : ∀ (v : V), G.degree v ≤ d)
  {t : Finset V} (ht : Gᶜ.IsClique ↑t)
  (room : 2 * H.edgeSet.ncard * d < (t.card + 1) * (Fintype.card V + 1 - 2 * H.edgeSet.ncard)) : H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.k33_iff</code> · public</summary>

[Source](blocks/Core567.lean#L294)

~~~lean
Ramsey567.k33_iff {V : Type} {G : SimpleGraph V} :
  Erdos567.K33.IsContained G ↔ ∃ a b, Function.Injective a ∧ Function.Injective b ∧ ∀ (i j : Fin 3), G.Adj (a i) (b j)
~~~

Axioms <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.star_lower</code> · private</summary>

[Source](blocks/Core567.lean#L330)

~~~lean
Ramsey567.star_lower {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r k : ℕ} {x : V}
  (hx : r * k ≤ G.degree x) : k ^ r ≤ (Finset.filter (Ramsey567.Star G x) Finset.univ).card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.star_upper</code> · private</summary>

[Source](blocks/Core567.lean#L350)

~~~lean
Ramsey567.star_upper {V : Type} [Fintype V] {G : SimpleGraph V} {r : ℕ} (hf : Ramsey567.Thin G r) (a : Fin r → V)
  (hr : 0 < r) : {x | Ramsey567.Star G x a}.card < r
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.trim</code> · public</summary>

[Source](blocks/Core567.lean#L361)

~~~lean
Ramsey567.trim {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r k : ℕ} (hf : Ramsey567.Thin G r)
  (hr : 0 < r) (scale : 2 * r * Fintype.card V ^ r ≤ Fintype.card V * k ^ r) (hk : 0 < k) :
  ∃ s, Fintype.card V ≤ 2 * s.card ∧ ∀ v ∈ s, G.degree v < r * k
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.comap_mono</code> · public</summary>

[Source](blocks/Core567.lean#L396)

~~~lean
Ramsey567.comap_mono {V W : Type} (G : SimpleGraph V) {f : W → V} (hi : Function.Injective f) :
  (SimpleGraph.comap f G).IsContained G ∧ (SimpleGraph.comap f G)ᶜ.IsContained Gᶜ
~~~

Axioms <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.thin33</code> · public</summary>

[Source](blocks/Core567.lean#L400)

~~~lean
Ramsey567.thin33 {V : Type} {G : SimpleGraph V} (h : ¬Erdos567.K33.IsContained G) : Ramsey567.Thin G 3
~~~

Axioms <code>Quot.sound</code>, <code>propext</code>

</details>

### [Blocks](blocks/Blocks.lean) · 19 declarations

<details>
<summary><code>Ramsey567.Blocks.small_vertex</code> · private</summary>

[Source](blocks/Blocks.lean#L14)

~~~lean
Ramsey567.Blocks.small_vertex {V : Type} {G : SimpleGraph V} (free : ¬Erdos567.K33.IsContained G) (s : Finset V)
  (hs : s.Nonempty) {r : ℕ} (hr : 0 < r) (size : 6 * s.card ^ 2 ≤ r ^ 3) :
  ∃ x ∈ s, ∃ t, t.card ≤ 3 * r ∧ ∀ y ∈ s, G.Adj x y → y ∈ t
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Blocks.peel</code> · public</summary>

[Source](blocks/Blocks.lean#L34)

~~~lean
Ramsey567.Blocks.peel {V : Type} {G : SimpleGraph V} (free : ¬Erdos567.K33.IsContained G) (s : Finset V) {r : ℕ}
  (hr : 0 < r) (size : 6 * s.card ^ 2 ≤ r ^ 3) :
  ∃ out, (∀ (x : V), (out x).card ≤ 3 * r) ∧ ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → y ∈ out x ∨ x ∈ out y
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Blocks.row_bound</code> · private</summary>

[Source](blocks/Blocks.lean#L67)

~~~lean
Ramsey567.Blocks.row_bound {V I : Type} [DecidableEq I] (c : V → I) (s : Finset V) (D k : ℕ)
  (cap : ∀ x ∈ s, {y ∈ s | c y = c x}.card ≤ D) : k * s.card ≤ k * (k + D) + ∑ x ∈ s, {y ∈ s | c y ≠ c x}.card
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Blocks.mixed_budget</code> · public</summary>

[Source](blocks/Blocks.lean#L82)

~~~lean
Ramsey567.Blocks.mixed_budget {V I : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableEq I]
  (free : ¬Erdos567.K33.IsContained G) (c : V → V → I) (sym : ∀ (x y : V), G.Adj x y → c x y = c y x)
  (block : I → Finset V) (cover : ∀ (x y : V), G.Adj x y → x ∈ block (c x y)) {r : ℕ} (hr : 0 < r)
  (size : ∀ (i : I), 6 * (block i).card ^ 2 ≤ r ^ 3) (k : ℕ) :
  k * G.edgeSet.ncard ≤ Fintype.card V * (k * (k + 3 * r)) + Ramsey567.Blocks.mixed G c
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Blocks.cheap</code> · private</summary>

[Source](blocks/Blocks.lean#L131)

~~~lean
Ramsey567.Blocks.cheap {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [DecidableRel G.Adj] [Fintype W]
  [DecidableRel H.Adj] [Nonempty V] (pos : ∀ (x : W), 0 < H.degree x) {d b : ℕ} (cap : ∀ (v : V), G.degree v ≤ d)
  (scale : d * (d + 1) ≤ b * Fintype.card V) (room : 2 * (b + 1) * H.edgeSet.ncard ≤ Fintype.card V) : H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Blocks.pack_average</code> · public</summary>

[Source](blocks/Blocks.lean#L156)

~~~lean
Ramsey567.Blocks.pack_average {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [DecidableRel G.Adj]
  [Fintype W] [DecidableRel H.Adj] (pos : ∀ (x : W), 0 < H.degree x) {a k : ℕ} (hn : 0 < Fintype.card V)
  (hk : k ^ 2 ≤ 4 * Fintype.card V) (edges : G.edgeSet.ncard ≤ Fintype.card V * (a * k))
  (room : 4 * (8 * (4 * a + 1) ^ 2 + 1) * H.edgeSet.ncard ≤ Fintype.card V) : H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Blocks.localized</code> · public</summary>

[Source](blocks/Blocks.lean#L205)

~~~lean
Ramsey567.Blocks.localized {V I W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [DecidableRel G.Adj]
  [DecidableEq I] [Fintype W] [DecidableRel H.Adj] (free : ¬Erdos567.K33.IsContained G) (c : V → V → I)
  (sym : ∀ (x y : V), G.Adj x y → c x y = c y x) (block : I → Finset V)
  (cover : ∀ (x y : V), G.Adj x y → x ∈ block (c x y)) (size : ∀ (i : I), (block i).card ^ 4 ≤ Fintype.card V ^ 3)
  {L : ℕ} (few : Ramsey567.Blocks.mixed G c ≤ L * Fintype.card V ^ 2) (hn : 0 < Fintype.card V)
  (pos : ∀ (x : W), 0 < H.degree x) (room : Ramsey567.Blocks.budget L * H.edgeSet.ncard ≤ Fintype.card V) :
  H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Blocks.restricted</code> · public</summary>

[Source](blocks/Blocks.lean#L264)

~~~lean
Ramsey567.Blocks.restricted (L : ℕ) :
  Erdos567.K33.IsRamseySizeLinear ↔
    ∃ C,
      ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [inst : DecidableRel H.Adj],
        (∀ (x : Fin n), 0 < H.degree x) →
          ∀ (N : ℕ),
            0 < N →
              C * H.edgeSet.ncard ≤ N →
                ∀ (G : SimpleGraph (Fin N)) [inst : DecidableRel G.Adj],
                  ¬Erdos567.K33.IsContained G → Ramsey567.Blocks.Dispersed G L → H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Blocks.shapeB</code> · public</summary>

[Source](blocks/Blocks.lean#L299)

~~~lean
Ramsey567.Blocks.shapeB
  (fam :
    ∀ (c : ℕ),
      0 < c →
        ∃ N t G,
          2 ≤ t ∧ c * t ^ 2 ≤ N ∧ ¬Erdos567.K33.IsContained G ∧ ∀ (s : Finset (Fin N)), Gᶜ.IsClique ↑s → s.card < t) :
  ¬Erdos567.K33.IsRamseySizeLinear
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Blocks.witnesses</code> · public</summary>

[Source](blocks/Blocks.lean#L339)

~~~lean
Ramsey567.Blocks.witnesses : (∀ (x : Fin 2), 0 < ⊤.degree x) ∧ ¬Erdos567.K33.IsContained ⊥
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Support.external</code> · public</summary>

[Source](blocks/Blocks.lean#L365)

~~~lean
Ramsey567.Support.external {V I : Type} [Fintype V] [DecidableEq V] {A : SimpleGraph V} [DecidableRel A.Adj]
  (B : I → Finset V) (lin : Ramsey567.Support.Linearity B) (cl : ∀ (i : I), A.IsClique ↑(B i))
  (loc : Ramsey567.Support.Confined A B) (i : I) (big : 5 ≤ (B i).card) (y : V) (hy : y ∉ B i) :
  (B i ∩ A.neighborFinset y).card ≤ 2
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Support.swap</code> · private</summary>

[Source](blocks/Blocks.lean#L410)

~~~lean
Ramsey567.Support.swap {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] (B : I → Finset V) (w : V → ℕ) :
  ∑ x, (Ramsey567.Support.through B x).card * w x = ∑ i, ∑ x ∈ B i, w x
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Support.ambient</code> · private</summary>

[Source](blocks/Blocks.lean#L420)

~~~lean
Ramsey567.Support.ambient {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] {A : SimpleGraph V} [DecidableRel A.Adj]
  (B : I → Finset V) (lin : Ramsey567.Support.Linearity B) (cl : ∀ (i : I), A.IsClique ↑(B i)) {b : ℕ}
  (size : ∀ (i : I), (B i).card = b) (x : V) : (Ramsey567.Support.through B x).card * (b - 1) ≤ A.degree x
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Support.cost</code> · private</summary>

[Source](blocks/Blocks.lean#L444)

~~~lean
Ramsey567.Support.cost {V I : Type} [Fintype V] [DecidableEq V] {A : SimpleGraph V} [DecidableRel A.Adj]
  (B : I → Finset V) (out : ∀ (i : I), ∀ y ∉ B i, (B i ∩ A.neighborFinset y).card ≤ 2) {b : ℕ}
  (size : ∀ (i : I), (B i).card = b) (i : I) : ∑ x ∈ B i, A.degree x ≤ 2 * Fintype.card V + b * b
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Support.incidence</code> · public</summary>

[Source](blocks/Blocks.lean#L469)

~~~lean
Ramsey567.Support.incidence {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] {A : SimpleGraph V}
  [DecidableRel A.Adj] (B : I → Finset V) (lin : Ramsey567.Support.Linearity B) (cl : ∀ (i : I), A.IsClique ↑(B i))
  (out : ∀ (i : I), ∀ y ∉ B i, (B i ∩ A.neighborFinset y).card ≤ 2) {b : ℕ} (size : ∀ (i : I), (B i).card = b) :
  Fintype.card I * b * b * (b - 1) ≤ Fintype.card V * (2 * Fintype.card V + b * b)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Support.retained</code> · public</summary>

[Source](blocks/Blocks.lean#L502)

~~~lean
Ramsey567.Support.retained {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (B : I → Finset V) (free : ¬Erdos567.K33.IsContained G) (cover : ∀ (x y : V), G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i)
  {b r : ℕ} (size : ∀ (i : I), (B i).card = b) (hr : 0 < r) (cap : 6 * b ^ 2 ≤ r ^ 3) :
  G.edgeSet.ncard ≤ Fintype.card I * b * (3 * r)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Support.scales</code> · private</summary>

[Source](blocks/Blocks.lean#L532)

~~~lean
Ramsey567.Support.scales {n b a : ℕ} (big : 5 ≤ b) (lo : n ^ 3 ≤ b ^ 8) (hi : b ^ 4 ≤ n ^ 3)
  (count : a * b * b * (b - 1) ≤ n * (2 * n + b * b)) :
  ∃ k r, 0 < r ∧ 6 * b ^ 2 ≤ r ^ 3 ∧ k ^ 2 ≤ 4 * n ∧ a * b * (3 * r) ≤ n * (72 * k)
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Support.exterior_pack</code> · public</summary>

[Source](blocks/Blocks.lean#L591)

~~~lean
Ramsey567.Support.exterior_pack {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] {A G : SimpleGraph V}
  [DecidableRel A.Adj] [DecidableRel G.Adj] {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (B : I → Finset V) (lin : Ramsey567.Support.Linearity B) (cl : ∀ (i : I), A.IsClique ↑(B i))
  (out : ∀ (i : I), ∀ y ∉ B i, (B i ∩ A.neighborFinset y).card ≤ 2) {b : ℕ} (size : ∀ (i : I), (B i).card = b)
  (big : 5 ≤ b) (lo : Fintype.card V ^ 3 ≤ b ^ 8) (hi : b ^ 4 ≤ Fintype.card V ^ 3) (free : ¬Erdos567.K33.IsContained G)
  (cover : ∀ (x y : V), G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i) (pos : ∀ (x : W), 0 < H.degree x)
  (room : 4 * (8 * (4 * 72 + 1) ^ 2 + 1) * H.edgeSet.ncard ≤ Fintype.card V) : H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Support.support_pack</code> · public</summary>

[Source](blocks/Blocks.lean#L611)

~~~lean
Ramsey567.Support.support_pack {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] {A G : SimpleGraph V}
  [DecidableRel A.Adj] [DecidableRel G.Adj] {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
  (B : I → Finset V) (lin : Ramsey567.Support.Linearity B) (cl : ∀ (i : I), A.IsClique ↑(B i))
  (loc : Ramsey567.Support.Confined A B) {b : ℕ} (size : ∀ (i : I), (B i).card = b) (big : 5 ≤ b)
  (lo : Fintype.card V ^ 3 ≤ b ^ 8) (hi : b ^ 4 ≤ Fintype.card V ^ 3) (free : ¬Erdos567.K33.IsContained G)
  (cover : ∀ (x y : V), G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i) (pos : ∀ (x : W), 0 < H.degree x)
  (room : 4 * (8 * (4 * 72 + 1) ^ 2 + 1) * H.edgeSet.ncard ≤ Fintype.card V) : H.IsContained Gᶜ
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

### [Fiber](blocks/Fiber.lean) · 3 declarations

<details>
<summary><code>Ramsey567.Fiber.separated</code> · public</summary>

[Source](blocks/Fiber.lean#L18)

~~~lean
Ramsey567.Fiber.separated {E : Type} [Field E] [Fintype E] [Algebra (ZMod 2) E] [FiniteDimensional (ZMod 2) E] {h : ℕ}
  (dim : Module.finrank (ZMod 2) E = 2 * h + 1) :
  ∃ a Y,
    Function.Injective a ∧
      Function.Injective Y ∧
        (∀ (i : Fin h → ZMod 2), a i ≠ 0) ∧ ∀ (i j : Fin h → ZMod 2) (u v : Fin (2 * h) → ZMod 2), Y u + Y v ≠ a i * a j
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Fiber.obstruction</code> · public</summary>

[Source](blocks/Fiber.lean#L60)

~~~lean
Ramsey567.Fiber.obstruction {E V : Type} [Field E] [Fintype E] [Algebra (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
  {G : SimpleGraph V} {h : ℕ} (dim : Module.finrank (ZMod 2) E = 2 * h + 1) (f : E → E → V)
  (inj : ∀ (a b y z : E), a ≠ 0 → b ≠ 0 → f a y = f b z → a = b ∧ y = z)
  (edge : ∀ (a b y z : E), a ≠ 0 → b ≠ 0 → G.Adj (f a y) (f b z) → y + z = a * b) :
  ∃ s, Gᶜ.IsClique ↑s ∧ 8 * s.card ^ 2 = Fintype.card E ^ 3
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>

<details>
<summary><code>Ramsey567.Fiber.symplectic</code> · public</summary>

[Source](blocks/Fiber.lean#L86)

~~~lean
Ramsey567.Fiber.symplectic {E V : Type} [Field E] [Fintype E] [Algebra (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
  {G : SimpleGraph V} [CharP E 2] {h : ℕ} (dim : Module.finrank (ZMod 2) E = 2 * h + 1) (label : E → E → E → V)
  (inj : ∀ (a b y z : E), a ≠ 0 → b ≠ 0 → label 0 y a = label 0 z b → a = b ∧ y = z)
  (edge :
    ∀ (a b x y u v : E),
      a ≠ 0 →
        b ≠ 0 →
          G.Adj (label x y a) (label u v b) →
            x ^ (2 ^ (h + 1) + 2) + x * y + y ^ 2 ^ (h + 1) + (u ^ (2 ^ (h + 1) + 2) + u * v + v ^ 2 ^ (h + 1)) +
                  x * v +
                u * y =
              a * b) :
  ∃ s, Gᶜ.IsClique ↑s ∧ 8 * s.card ^ 2 = Fintype.card E ^ 3
~~~

Axioms <code>Classical.choice</code>, <code>Quot.sound</code>, <code>propext</code>

</details>
