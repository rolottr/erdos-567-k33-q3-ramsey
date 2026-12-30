module

/-
Copyright 2025-2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (the "License").
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND.
Extracts from Ramsey.lean and 567.lean at
f8e3d4595c56064d4e66dba2b7cffcbd6ae5ddee, with narrowed imports.
Shared proofs adapted from Reduction567.lean for this toolchain.
-/
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SimpleGraph
open scoped Finset

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

def IsRamseySizeLinear {α : Type*} [Fintype α] (G : SimpleGraph α) : Prop :=
  ∃ c > (0 : ℝ), ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    (∀ v, 0 < H.degree v) →
    (graphRamsey G H : ℝ) ≤ c * H.edgeSet.ncard

end SimpleGraph

namespace Erdos567
open SimpleGraph

def K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)
end Erdos567

/-! ## Threshold -/

open SimpleGraph Finset
namespace Ramsey567

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

private def Patch (G : SimpleGraph V) (s : Finset V) (a : ℕ) :=
  ∃ t : Finset V, t ⊆ s ∧ t.card = a ∧ G.IsClique t

private lemma extend {a : ℕ} {s u : Finset V} {x : V} (hx : x ∈ s)
    (hu : ∀ y ∈ u, y ∈ s ∧ G.Adj x y) (p : Patch G u a) : Patch G s (a+1) := by
  classical
  obtain ⟨t, htu, ht, hc⟩ := p
  have hn : x ∉ t := fun h => (hu _ (htu h)).2.ne rfl
  refine ⟨insert x t, insert_subset hx (fun y hy => (hu y (htu hy)).1),
    (card_insert_of_notMem hn).trans (congrArg Nat.succ ht), ?_⟩
  rw [coe_insert]
  exact hc.insert (fun y hy _ => (hu y (htu hy)).2)

private lemma patch_or (G : SimpleGraph V) (a b : ℕ) (s : Finset V)
    (hs : 2^(a+b) ≤ s.card) : Patch G s a ∨ Patch Gᶜ s b := by
  classical
  induction a generalizing b s with
  | zero => exact Or.inl ⟨∅, empty_subset _, rfl, by simp⟩
  | succ a iha =>
    induction b generalizing s with
    | zero => exact Or.inr ⟨∅, empty_subset _, rfl, by simp⟩
    | succ b ihb =>
      rw [show a+1+(b+1) = a+b+1+1 by omega, pow_succ] at hs
      have hp : 0 < 2^(a+b+1) := by positivity
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < s.card by omega)
      let r := s.erase x
      let u := r.filter (G.Adj x)
      let w := r.filter (fun y => ¬G.Adj x y)
      have hsum : u.card + w.card = s.card - 1 :=
        (card_filter_add_card_filter_not (s := r) (G.Adj x)).trans (card_erase_of_mem hx)
      have sub (y) (hy : y ∈ r) := mem_erase.mp hy
      by_cases h : 2^(a+b+1) ≤ u.card
      · rcases iha (b+1) u (by rwa [← Nat.add_assoc]) with hr|⟨t, htu, ht, hc⟩
        · exact Or.inl (extend hx (fun y hy => ⟨(sub y (mem_filter.mp hy).1).2,
            (mem_filter.mp hy).2⟩) hr)
        · exact Or.inr ⟨t, fun y hy => (sub y (mem_filter.mp (htu hy)).1).2, ht, hc⟩
      · rcases ihb w (by rw [show a+1+b = a+b+1 by omega]; omega) with ⟨t, htw, ht, hc⟩|hb
        · exact Or.inl ⟨t, fun y hy => (sub y (mem_filter.mp (htw hy)).1).2, ht, hc⟩
        · exact Or.inr (extend hx (fun y hy => ⟨(sub y (mem_filter.mp hy).1).2,
            (sub y (mem_filter.mp hy).1).1.symm, (mem_filter.mp hy).2⟩) hb)

private lemma patch_copy [Fintype W] {s : Finset V} (p : Patch G s (Fintype.card W)) :
    H.IsContained G := by
  obtain ⟨t, _, ht, hc⟩ := p
  let e : W ≃ ↥t := Fintype.equivOfCardEq (by rw [Fintype.card_coe, ht])
  exact ⟨⟨⟨fun x => (e x).val, fun {x y} h =>
    hc (e x).property (e y).property (fun he => h.ne (e.injective (Subtype.ext he)))⟩,
    Subtype.val_injective.comp e.injective⟩⟩

variable [Fintype V] [Fintype W]

theorem threshold (G : SimpleGraph V) (H : SimpleGraph W) {n : ℕ} :
    graphRamsey G H ≤ n ↔ ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ := by
  classical
  refine ⟨fun h C => ?_, fun h => Nat.sInf_le h⟩
  have ht : ∀ D : SimpleGraph (Fin (graphRamsey G H)), G.IsContained D ∨ H.IsContained Dᶜ := by
    refine Nat.sInf_mem (s := {n : ℕ | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ}) ?_
    refine ⟨2^(Fintype.card V + Fintype.card W), fun D => ?_⟩
    exact (patch_or D (Fintype.card V) (Fintype.card W) univ (by simp)).imp patch_copy patch_copy
  let f := Fin.castLE h
  have hi : Function.Injective f := Fin.castLE_injective h
  rcases ht (C.comap f) with hr|hb
  · left; exact IsContained.trans hr (show (C.comap f).IsContained C from ⟨⟨⟨f, fun h => h⟩, hi⟩⟩)
  · right; exact IsContained.trans hb (show (C.comap f)ᶜ.IsContained Cᶜ from
      ⟨⟨⟨f, fun {_ _} h => ⟨hi.ne h.1, h.2⟩⟩, hi⟩⟩)

theorem linear_iff (G : SimpleGraph V) : IsRamseySizeLinear G ↔
    ∃ k : ℕ, 0 < k ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      (∀ v, 0 < H.degree v) → ∀ C : SimpleGraph (Fin (k * H.edgeSet.ncard)),
        ¬G.IsContained C → H.IsContained Cᶜ := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨k, hk⟩ := exists_nat_gt c
    refine ⟨k, by exact_mod_cast hc.trans hk, fun n H i hd C hn => ?_⟩
    have hu := (h n H hd).trans (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _))
    exact ((threshold G H).mp (by exact_mod_cast hu) C).resolve_left hn
  · rintro ⟨k, hk, h⟩
    refine ⟨k, by exact_mod_cast hk, fun n H i hd => ?_⟩
    have hu : graphRamsey G H ≤ k * H.edgeSet.ncard :=
      (threshold G H).mpr fun C => or_iff_not_imp_left.mpr (h n H hd C)
    exact_mod_cast hu

end Ramsey567

/-! ## Core -/

open SimpleGraph Finset
namespace Ramsey567

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A partial copy in the complement. The total function is unconstrained off s. -/
def Fits (H : SimpleGraph W) (G : SimpleGraph V) (s : Finset W) : Prop :=
  ∃ f : W → V, Set.InjOn f s ∧ ∀ x ∈ s, ∀ y ∈ s, H.Adj x y → ¬G.Adj (f x) (f y)

lemma fits_independent [Nonempty V] {s : Finset W} {t : Finset V}
    (ht : Gᶜ.IsClique t) (h : s.card ≤ t.card) : Fits H G s := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥s ≤ Fintype.card ↥t by simpa using h)
  let f (x : W) := if hx : x ∈ s then (e ⟨x, hx⟩).val else Classical.arbitrary V
  have hf (x) (hx : x ∈ s) : f x = (e ⟨x,hx⟩).val := dite_eq_left hx
  have hi : Set.InjOn f s := by
    intro x hx y hy he
    rw [hf x hx, hf y hy] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  refine ⟨f, hi, fun x hx y hy hxy => ?_⟩
  have hn := hi.ne (show x ∈ (s : Set W) from hx) hy hxy.ne
  rw [hf x hx, hf y hy] at hn ⊢
  exact (ht (e ⟨x,hx⟩).property (e ⟨y,hy⟩).property hn).2

variable [Fintype W] [Fintype V] [DecidableRel H.Adj] [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel H.Adj] [DecidableRel G.Adj] in
lemma fits_top : Fits H G univ ↔ H.IsContained Gᶜ := by
  constructor
  · rintro ⟨f, hi, hf⟩
    have inj : Function.Injective f := fun x y h => hi (mem_univ x) (mem_univ y) h
    exact ⟨⟨⟨f, fun {x y} h => ⟨inj.ne h.ne, hf x (mem_univ _) y (mem_univ _) h⟩⟩, inj⟩⟩
  · rintro ⟨f⟩
    exact ⟨f, f.injective.injOn, fun _ _ _ _ h => (f.toHom.map_rel' h).2⟩

lemma fits_insert [DecidableEq W] {s : Finset W} {x : W} (hx : x ∉ s) (h : Fits H G s) {d : ℕ}
    (hd : ∀ v, G.degree v ≤ d)
    (room : s.card + ((H.neighborFinset x) ∩ s).card * d < Fintype.card V)
    : Fits H G (insert x s) := by
  classical
  obtain ⟨f, hi, hf⟩ := h
  let a := H.neighborFinset x ∩ s
  let bad := s.image f ∪ a.biUnion (fun y => G.neighborFinset (f y))
  have small : bad.card < Fintype.card V := by
    refine lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add card_image_le
      (card_biUnion_le.trans ?_))) room
    exact (sum_le_sum (fun y (_ : y ∈ a) => show (G.neighborFinset (f y)).card ≤ d from
      hd (f y))).trans (by simp [a])
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card
    (show bad.card < (univ : Finset V).card by simpa using small)
  have hn (y : W) (hy : y ∈ s) : z ≠ f y := fun he =>
    hz (mem_union_left _ (mem_image.mpr ⟨y, hy, he.symm⟩))
  have ha (y : W) (hy : y ∈ s) (hxy : H.Adj x y) : ¬G.Adj z (f y) := fun he =>
    hz (mem_union_right _ (mem_biUnion.mpr ⟨y, mem_inter.mpr
      ⟨(H.mem_neighborFinset x y).mpr hxy, hy⟩, (G.mem_neighborFinset _ _).mpr he.symm⟩))
  let g (y : W) := if y = x then z else f y
  have gx : g x = z := ite_eq_left rfl
  have gy (y) (hy : y ∈ s) : g y = f y := ite_eq_right (by rintro rfl; contradiction)
  refine ⟨g, ?_, ?_⟩
  · intro u hu v hv he
    rcases mem_insert.mp hu with eu|hu1 <;> rcases mem_insert.mp hv with ev|hv1
    · exact eu.trans ev.symm
    · subst u
      rw [gx, gy _ hv1] at he
      exact (hn _ hv1 he).elim
    · subst v
      rw [gy _ hu1, gx] at he
      exact (hn _ hu1 he.symm).elim
    · rw [gy _ hu1, gy _ hv1] at he
      exact hi hu1 hv1 he
  · intro u hu1 v hv1 huv
    rcases mem_insert.mp hu1 with eu|hu1 <;> rcases mem_insert.mp hv1 with ev|hv1
    · exact (huv.ne (eu.trans ev.symm)).elim
    · subst u
      rw [gx, gy _ hv1]
      exact ha _ hv1 huv
    · subst v
      rw [gy _ hu1, gx]
      exact fun he => ha _ hu1 huv.symm he.symm
    · rw [gy _ hu1, gy _ hv1]
      exact hf _ hu1 _ hv1 huv

theorem degree_mass (H : SimpleGraph W) [DecidableRel H.Adj] :
    ∑ v, H.degree v = 2 * H.edgeSet.ncard := by
  rw [H.sum_degrees_eq_twice_card_edges, ← H.coe_edgeFinset, Set.ncard_coe_finset]

theorem order_le (h : ∀ v, 0 < H.degree v) : Fintype.card W ≤ 2 * H.edgeSet.ncard := by
  rw [← degree_mass H]
  simpa using sum_le_sum (s := univ) (fun v _ => show 1 ≤ H.degree v from h v)

/-- Failure forces a minimal nonembeddable induced core. Every core vertex
blocks the remaining host slots via its already placed neighbors. -/
theorem critical [Nonempty V] [DecidableEq W] (fail : ¬H.IsContained Gᶜ)
    {d : ℕ} (hd : ∀ v, G.degree v ≤ d) :
    ∃ s : Finset W, ¬Fits H G s ∧ s.Nonempty ∧
      (∀ x ∈ s, Fintype.card V < s.card + (H.neighborFinset x ∩ s).card * d) ∧
      s.card * (Fintype.card V + 1 - s.card) ≤ 2 * H.edgeSet.ncard * d := by
  classical
  let B := univ.filter (fun t : Finset W => ¬Fits H G t)
  have hb : (univ : Finset W) ∈ B := mem_filter.mpr ⟨mem_univ _, mt fits_top.mp fail⟩
  obtain ⟨s, hs, hmin⟩ := exists_min_image B Finset.card ⟨_, hb⟩
  have no := (mem_filter.mp hs).2
  have ne : s.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at no
    exact no ⟨fun _ => Classical.arbitrary V, by simp, by simp⟩
  have bound (x) (hx : x ∈ s) :
      Fintype.card V < s.card + (H.neighborFinset x ∩ s).card * d := by
    have lt := card_erase_lt_of_mem hx
    have good : Fits H G (s.erase x) := by
      by_contra hn
      exact lt.not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _, hn⟩))
    by_contra! h
    have le := Nat.mul_le_mul_right d (card_le_card (inter_subset_inter
      (Subset.refl (H.neighborFinset x)) (erase_subset x s)))
    have hh := fits_insert (notMem_erase x s) good hd (by omega)
    rw [insert_erase hx] at hh
    exact no hh
  refine ⟨s, no, ne, bound, ?_⟩
  calc
    _ = ∑ _x ∈ s, (Fintype.card V + 1 - s.card) := by simp
    _ ≤ ∑ x ∈ s, H.degree x * d := by
      apply sum_le_sum
      intro x hx
      have hh := bound x hx
      have le := Nat.mul_le_mul_right d (card_le_card (inter_subset_left : H.neighborFinset x ∩ s ⊆ H.neighborFinset x))
      change _ ≤ (H.neighborFinset x).card * d
      omega
    _ ≤ ∑ x, H.degree x * d := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = _ := by rw [← Finset.sum_mul, degree_mass]

/-- A host with an independent set large compared to its maximum degree packs
against all sufficiently small targets, irrespective of their degree sequence. -/
theorem pack [Nonempty V] (h : ∀ v, 0 < H.degree v) {d : ℕ} (hd : ∀ v, G.degree v ≤ d)
    {t : Finset V} (ht : Gᶜ.IsClique t)
    (room : 2 * H.edgeSet.ncard * d <
      (t.card + 1) * (Fintype.card V + 1 - 2 * H.edgeSet.ncard)) : H.IsContained Gᶜ := by
  classical
  by_contra fail
  obtain ⟨s, hs, _, _, hm⟩ := critical fail hd
  have hl : t.card < s.card := lt_of_not_ge (fun he => hs (fits_independent ht he))
  have hu := (card_le_univ s).trans (order_le h)
  exact room.not_ge ((Nat.mul_le_mul hl (Nat.sub_le_sub_left hu _)).trans hm)

end Ramsey567

/-! ## Patterns -/

open SimpleGraph Erdos567
namespace Ramsey567

variable {V : Type} {G : SimpleGraph V}

/-- The sides are disjoint automatically by looplessness. -/
theorem k33_iff : K33.IsContained G ↔
    ∃ a b : Fin 3 → V, Function.Injective a ∧ Function.Injective b ∧
      ∀ i j, G.Adj (a i) (b j) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨fun i => f (.inl i), fun j => f (.inr j),
      f.injective.comp Sum.inl_injective, f.injective.comp Sum.inr_injective,
      fun i j => f.toHom.map_rel' (show K33.Adj (.inl i) (.inr j) from by simp [K33])⟩
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨⟨⟨Sum.elim a b, ?_⟩, ?_⟩⟩
    · rintro (i|i) (j|j) he
      · simp [K33] at he
      · exact h i j
      · exact (h j i).symm
      · simp [K33] at he
    · rintro (i|i) (j|j) he
      · exact congrArg Sum.inl (ha he)
      · exact ((h i j).ne he).elim
      · exact ((h j i).ne he.symm).elim
      · exact congrArg Sum.inr (hb he)

end Ramsey567

open SimpleGraph Finset
namespace Ramsey567

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

def Thin (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ a b : Fin r → V, Function.Injective a → Function.Injective b →
    (∀ i j, G.Adj (a i) (b j)) → False

private def Star (G : SimpleGraph V) {r : ℕ} (x : V) (a : Fin r → V) : Prop :=
  Function.Injective a ∧ ∀ i, G.Adj x (a i)

open Classical in
private lemma star_lower {r k : ℕ} {x : V} (hx : r * k ≤ G.degree x) :
    k^r ≤ (univ.filter (Star G (r := r) x)).card := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r × Fin k) ≤ Fintype.card ↥(G.neighborFinset x) by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]; exact hx)
  let f (p : Fin r → Fin k) (i : Fin r) : V := (e (i, p i)).val
  have hi : Function.Injective f := by
    intro p q h
    funext i
    exact congrArg Prod.snd (e.injective (Subtype.ext (congrFun h i)))
  have sub : univ.image f ⊆ univ.filter (Star G (r := r) x) := by
    intro a ha
    obtain ⟨p, _, rfl⟩ := mem_image.mp ha
    refine mem_filter.mpr ⟨mem_univ _, fun i j he => ?_, fun i => ?_⟩
    · exact congrArg Prod.fst (e.injective (Subtype.ext he))
    · exact (G.mem_neighborFinset x _).mp (e (i,p i)).property
  simpa [card_image_of_injective _ hi] using card_le_card sub

open Classical in
omit [DecidableRel G.Adj] in
private lemma star_upper {r : ℕ} (hf : Thin G r) (a : Fin r → V) (hr : 0 < r) :
    (univ.filter (fun x => Star G x a)).card < r := by
  by_contra! h
  let s := univ.filter (fun x => Star G x a)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card ↥s by rw [Fintype.card_fin, Fintype.card_coe]; exact h)
  have he (i) := (mem_filter.mp (e i).property).2
  exact hf (fun i => (e i).val) a (Subtype.val_injective.comp e.injective)
    (he ⟨0, hr⟩).1 (fun i j => (he i).2 j)

/-- Delete the high-degree tail, using only ordered r-star counting. -/
theorem trim {r k : ℕ} (hf : Thin G r) (hr : 0 < r)
    (scale : 2 * r * (Fintype.card V)^r ≤ Fintype.card V * k^r) (hk : 0 < k) :
    ∃ s : Finset V, Fintype.card V ≤ 2 * s.card ∧ ∀ v ∈ s, G.degree v < r * k := by
  classical
  let b := univ.filter (fun x => r * k ≤ G.degree x)
  have total : b.card * k^r ≤ (Fintype.card V)^r * r := by
    calc
      _ = ∑ _x ∈ b, k^r := by simp
      _ ≤ ∑ x ∈ b, (univ.filter (Star G (r := r) x)).card :=
        sum_le_sum fun x hx => star_lower (mem_filter.mp hx).2
      _ ≤ ∑ x, (univ.filter (Star G (r := r) x)).card :=
        sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = ∑ a : Fin r → V, (univ.filter (fun x => Star G x a)).card := by
        simp_rw [card_filter]
        rw [sum_comm]
      _ ≤ ∑ _a : Fin r → V, r := sum_le_sum fun a _ => (star_upper hf a hr).le
      _ = _ := by simp
  have sb : 2 * b.card ≤ Fintype.card V := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hk r)
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 2 total).trans (by rwa [show 2 * (Fintype.card V ^ r * r) =
      2 * r * Fintype.card V ^ r by ring])
  refine ⟨univ \ b, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  · intro v hv
    exact lt_of_not_ge (fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, h⟩))

end Ramsey567

namespace Ramsey567
open SimpleGraph Erdos567 Finset

variable {U V W : Type} {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}

theorem comap_mono (G : SimpleGraph V) {f : W → V} (hi : Function.Injective f) :
    (G.comap f).IsContained G ∧ (G.comap f)ᶜ.IsContained Gᶜ :=
  ⟨⟨⟨⟨f, fun h => h⟩, hi⟩⟩, ⟨⟨⟨f, fun {_ _} h => ⟨hi.ne h.1, h.2⟩⟩, hi⟩⟩⟩

theorem thin33 (h : ¬K33.IsContained G) : Thin G 3 :=
  fun a b ha hb he => h (k33_iff.mpr ⟨a,b,ha,hb,he⟩)

end Ramsey567
