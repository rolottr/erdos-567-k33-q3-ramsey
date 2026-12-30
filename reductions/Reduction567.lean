module

/-
Copyright 2025-2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (the "License").
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND.
Extracts from Ramsey.lean, Hypercube.lean and 567.lean at
01fdb69ae97b3672491f085c4d5196f2cfd5047f, with narrowed imports.
-/
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Polynomial.Roots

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

def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm.symm _ _ := by simp [eq_comm]
  loopless.irrefl _ := by simp

instance (n : ℕ) : DecidableRel (hypercube n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (#{i | u i ≠ v i} = 1))
end SimpleGraph

namespace Erdos567
open SimpleGraph

abbrev Q3 : SimpleGraph (Fin 3 → Bool) := hypercube 3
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
  have hf (x) (hx : x ∈ s) : f x = (e ⟨x,hx⟩).val := dif_pos hx
  have hi : Set.InjOn f s := by
    intro x hx y hy he
    rw [hf x hx, hf y hy] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  refine ⟨f, hi, fun x hx y hy hxy => ?_⟩
  have hn := hi.ne (show x ∈ (s : Set W) from hx) hy hxy.ne
  rw [hf x hx, hf y hy] at hn ⊢
  exact (ht (e ⟨x,hx⟩).property (e ⟨y,hy⟩).property hn).2

variable [Fintype W] [Fintype V] [DecidableRel H.Adj] [DecidableRel G.Adj]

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

/-! ## Norm -/

open SimpleGraph Finset
namespace Ramsey567

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The graph on s is a matching plus isolated vertices. -/
theorem half [Fintype V] [Nonempty V] (s : Finset V)
    (hu : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, G.Adj x y → G.Adj x z → y = z) :
    ∃ t : Finset V, Gᶜ.IsClique t ∧ s.card ≤ 2 * t.card := by
  classical
  let B := s.powerset.filter fun t : Finset V => Gᶜ.IsClique t
  have hb : ∅ ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩
  obtain ⟨t, ht, hm⟩ := exists_max_image B Finset.card ⟨_, hb⟩
  obtain ⟨hts, hc⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hts
  have dom (x) (hx : x ∈ s \ t) : ∃ y ∈ t, G.Adj x y := by
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hx
    by_contra! h
    have hh : insert x t ∈ B := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hs sub), ?_⟩
      rw [coe_insert]
      exact hc.insert (fun y hy hxy => ⟨hxy, h y hy⟩)
    exact (Nat.not_succ_le_self _) ((card_insert_of_notMem hn) ▸ hm _ hh :
      t.card + 1 ≤ t.card)
  choose! f hf ha using dom
  have hs : (s \ t).image f ⊆ t := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hf _ hx
  have hi : Set.InjOn f (s \ t : Finset V) := by
    intro x hx y hy he
    have h := (ha y hy).symm
    rw [← he] at h
    exact hu _ (sub (hf _ hx)) _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1
      (ha x hx).symm h
  have h := card_le_card hs
  rw [card_image_of_injOn hi, card_sdiff_of_subset sub] at h
  exact ⟨t, hc, by omega⟩

section Norm
variable {E : Type} [Field E] (σ : E ≃+* E)
def nm (x : E) := x * σ x

lemma identity (hσ : ∀ x, σ (σ x) = x) (x y : E) :
    (1 + nm σ x) * (1 + nm σ y) - nm σ (x+y) = nm σ (1 - x * σ y) := by
  simp only [nm, map_add, map_sub, map_one, map_mul, hσ]
  ring

variable [Fintype V] (p a : V → E)
    (inj : Function.Injective (fun v => (p v, a v)))
    (adj : ∀ x y, G.Adj x y → nm σ (p x + p y) = a x * a y)

include inj adj in
theorem sheet [Nonempty V] (hσ : ∀ x, σ (σ x) = x) (s : Finset V)
    (hs : ∀ x ∈ s, a x = 1 + nm σ (p x)) :
    ∃ t : Finset V, Gᶜ.IsClique t ∧ s.card ≤ 2 * t.card := by
  have key (x) (hx : x ∈ s) (y) (hy : y ∈ s) (he : G.Adj x y) :
      p x * σ (p y) = 1 := by
    have h := identity σ hσ (p x) (p y)
    rw [adj x y he, hs x hx, hs y hy, sub_self] at h
    have hh : 1 - p x * σ (p y) = 0 := by
      rcases mul_eq_zero.mp h.symm with hh|hh
      · exact hh
      · exact σ.injective (by rw [hh, map_zero])
    exact (sub_eq_zero.mp hh).symm
  apply half s
  intro x hx y hy z hz hxy hxz
  have h1 := key x hx y hy hxy
  have h2 := key x hx z hz hxz
  have hn : p x ≠ 0 := by intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
  have e := σ.injective (mul_left_cancel₀ hn (h1.trans h2.symm))
  apply inj
  exact Prod.ext e (by change a y = a z; rw [hs y hy, hs z hz, e])

include inj adj in
theorem norm_degree [Fintype E] [DecidableRel G.Adj] (ha : ∀ x, a x ≠ 0) (x : V) :
    G.degree x ≤ Fintype.card E := by
  classical
  have hi : Set.InjOn p (G.neighborFinset x) := by
    intro y hy z hz e
    have h1 := adj x y ((G.mem_neighborFinset x y).mp hy)
    have h2 := adj x z ((G.mem_neighborFinset x z).mp hz)
    rw [e] at h1
    exact inj (Prod.ext e (mul_left_cancel₀ (ha x) (h1.symm.trans h2)))
  exact (card_image_of_injOn hi).symm.le.trans (card_le_univ _)

include inj adj in
theorem norm_pack [Fintype E] [Nonempty V] [DecidableRel G.Adj]
    [Fintype W] [DecidableRel H.Adj] (hσ : ∀ x, σ (σ x) = x)
    (ha : ∀ x, a x ≠ 0) (s : Finset V) (hs : ∀ x ∈ s, a x = 1 + nm σ (p x))
    (large : Fintype.card E ≤ 2 * s.card) (h : ∀ v, 0 < H.degree v)
    (size : 10 * H.edgeSet.ncard ≤ Fintype.card V) : H.IsContained Gᶜ := by
  obtain ⟨t, ht, hcard⟩ := sheet σ p a inj adj hσ s hs
  apply pack h (norm_degree σ p a inj adj ha) ht
  calc
    _ ≤ 2 * H.edgeSet.ncard * (4 * t.card) := Nat.mul_le_mul_left _ (by omega)
    _ = t.card * (8 * H.edgeSet.ncard) := by ring
    _ < _ := Nat.mul_lt_mul_of_le_of_lt (by omega) (by omega) (by omega)
end Norm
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

private def evenBits (i : Fin 4) (j : Fin 3) : Bool :=
  decide (i ≠ 0 ∧ i.val ≠ j.val + 1)

private def bits : Fin 4 ⊕ Fin 4 → Fin 3 → Bool :=
  Sum.elim evenBits (fun i j => !(evenBits i j))

private theorem bits_bij : Function.Bijective bits := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨by decide +kernel, by simp⟩

private theorem opposite : ∀ i j, Q3.Adj (bits (.inl i)) (bits (.inr j)) ↔ i ≠ j := by
  decide +kernel

/-- K₄,₄ with opposite pairs omitted. Fixing index zero as the two poles,
the six remaining required edges between indices 1,2,3 form a six-cycle. -/
theorem cube_iff : Q3.IsContained G ↔
    ∃ f : Fin 4 ⊕ Fin 4 → V, Function.Injective f ∧
      ∀ i j, i ≠ j → G.Adj (f (.inl i)) (f (.inr j)) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨fun i => f (bits i), f.injective.comp bits_bij.injective,
      fun i j h => f.toHom.map_rel' ((opposite i j).mpr h)⟩
  · rintro ⟨f, hf, he⟩
    let e := Equiv.ofBijective bits bits_bij
    refine ⟨⟨⟨f ∘ e.symm, ?_⟩, hf.comp e.symm.injective⟩⟩
    intro x y
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have left : ∀ i j, ¬Q3.Adj (bits (.inl i)) (bits (.inl j)) := by decide +kernel
    have right : ∀ i j, ¬Q3.Adj (bits (.inr i)) (bits (.inr j)) := by decide +kernel
    intro h
    cases u with
    | inl i =>
      cases v with
      | inl j => exact (left i j h).elim
      | inr j => exact he i j ((opposite i j).mp h)
    | inr i =>
      cases v with
      | inl j => exact (he j i ((opposite j i).mp h.symm)).symm
      | inr j => exact (right i j h).elim

theorem edge_target : ∃ H : SimpleGraph (Fin 2), ∃ _ : DecidableRel H.Adj, ∀ v, 0 < H.degree v := by
  refine ⟨⊤, inferInstance, ?_⟩
  simp

end Ramsey567

/-! ## Trim -/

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

/-! ## Restriction to high minimum degree -/

namespace Ramsey567
open SimpleGraph Erdos567 Finset

variable {U V W : Type} {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}

theorem comap_mono (G : SimpleGraph V) {f : W → V} (hi : Function.Injective f) :
    (G.comap f).IsContained G ∧ (G.comap f)ᶜ.IsContained Gᶜ :=
  ⟨⟨⟨⟨f, fun h => h⟩, hi⟩⟩, ⟨⟨⟨f, fun {_ _} h => ⟨hi.ne h.1, h.2⟩⟩, hi⟩⟩⟩

theorem thin33 (h : ¬K33.IsContained G) : Thin G 3 :=
  fun a b ha hb he => h (k33_iff.mpr ⟨a,b,ha,hb,he⟩)

theorem thinCube (h : ¬Q3.IsContained G) : Thin G 4 := by
  intro a b ha hb he
  apply h
  refine cube_iff.mpr ⟨Sum.elim a b, ?_, fun i j _ => he i j⟩
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (ha e)
  · exact ((he i j).ne e).elim
  · exact ((he j i).ne e.symm).elim
  · exact congrArg Sum.inr (hb e)

variable [Fintype V] [Fintype W]

private lemma edges_mono [DecidableRel G.Adj] [DecidableRel H.Adj] (h : H.IsContained G) :
    H.edgeSet.ncard ≤ G.edgeSet.ncard := by
  obtain ⟨f⟩ := h
  rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
  exact Fintype.card_le_of_injective _ f.mapEdgeSet.injective

private lemma restrict_target [Nonempty V] [DecidableRel H.Adj] [DecidableEq W]
    {s : Finset W} (bad : ¬ Fits H G s) :
    ∃ (K : SimpleGraph (Fin s.card)) (_ : DecidableRel K.Adj),
      K.edgeSet.ncard ≤ H.edgeSet.ncard ∧ ¬K.IsContained Gᶜ ∧
        ∀ i, ∃ x ∈ s, (H.neighborFinset x ∩ s).card ≤ K.degree i := by
  classical
  let e := s.equivFin
  let f (i : Fin s.card) : W := (e.symm i).val
  have hi : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  let K := H.comap f
  letI : DecidableRel K.Adj := Classical.decRel _
  refine ⟨K, inferInstance, edges_mono (comap_mono H hi).1, ?_, ?_⟩
  · rintro ⟨p⟩
    let j (x : W) := if hx : x ∈ s then p (e ⟨x,hx⟩) else Classical.arbitrary V
    have hj (x) (hx : x ∈ s) : j x = p (e ⟨x,hx⟩) := dif_pos hx
    apply bad
    refine ⟨j, ?_, ?_⟩
    · intro x hx y hy he
      rw [hj x hx, hj y hy] at he
      exact congrArg Subtype.val (e.injective (p.injective he))
    · intro x hx y hy hxy
      rw [hj x hx, hj y hy]
      have hh : K.Adj (e ⟨x,hx⟩) (e ⟨y,hy⟩) := by
        change H.Adj (e.symm (e ⟨x,hx⟩)).val (e.symm (e ⟨y,hy⟩)).val
        simpa using hxy
      exact (p.toHom.map_rel' hh).2
  · intro i
    refine ⟨f i, (e.symm i).property, ?_⟩
    have sub : H.neighborFinset (f i) ∩ s ⊆ (K.neighborFinset i).image f := by
      intro x hx
      obtain ⟨hx, hxs⟩ := mem_inter.mp hx
      have eq : f (e ⟨x,hxs⟩) = x := by simp [f]
      refine mem_image.mpr ⟨e ⟨x,hxs⟩, (K.mem_neighborFinset _ _).mpr ?_, eq⟩
      change H.Adj (f i) (f (e ⟨x,hxs⟩))
      rw [eq]
      exact (H.mem_neighborFinset _ _).mp hx
    exact (card_le_card sub).trans card_image_le

/-- Only graphs of high minimum degree must be tested. The factor A is
specified before the implicit constant and may be arbitrarily large. -/
def DenseTest (F : SimpleGraph U) (r A : ℕ) (s : ℕ := 1) :=
  ∃ c : ℕ, 0 < c ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    (∀ v, 0 < H.degree v) → (∀ v, A * H.edgeSet.ncard ^ s ≤ H.degree v ^ r) →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), c * H.edgeSet.ncard ≤ Fintype.card V →
      ¬F.IsContained G → H.IsContained Gᶜ

variable [Fintype U]

theorem test_of_linear {r A s : ℕ} (h : IsRamseySizeLinear F) : DenseTest F r A s := by
  obtain ⟨c, hc, hp⟩ := (linear_iff F).mp h
  refine ⟨c, hc, fun n H i hd _ V j G hN hG => ?_⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (c * H.edgeSet.ncard)) ≤ Fintype.card V by simpa using hN)
  obtain ⟨h1, h2⟩ := comap_mono G f.injective
  exact (hp n H hd _ (fun h => hG (h.trans h1))).trans h2

end Ramsey567

namespace Ramsey567
open SimpleGraph Erdos567 Finset

private def factor (r : ℕ) := (4*r)^r * 2^r * (2*r)

private lemma choose_scale {r N : ℕ} (hr : 0 < r) (hn : 0 < N) :
    ∃ k : ℕ, 0 < k ∧ 2 * r * N^r ≤ N * k^r ∧
      N * k^r ≤ 2^r * (2*r*N^r) := by
  let L := 2 * r * N^r
  have lp : 0 < L := by unfold L; positivity
  have h : ∃ k, L ≤ N * k^r := by
    refine ⟨L, le_trans ?_ (Nat.le_mul_of_pos_left _ hn)⟩
    exact Nat.le_self_pow (by omega) _
  let k := Nat.find h
  have hk : L ≤ N * k^r := Nat.find_spec h
  have hp : 0 < k := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_pow hr.ne', mul_zero] at hk
    omega
  refine ⟨k, hp, hk, ?_⟩
  change N * k^r ≤ 2^r * L
  by_cases h1 : k = 1
  · rw [h1, one_pow, mul_one]
    exact (Nat.le_self_pow (by omega) _ : N ≤ N^r).trans
      ((Nat.le_mul_of_pos_left _ (show 0 < 2 * r by omega)).trans
        (Nat.le_mul_of_pos_left _ (by positivity)))
  have prev : N * (k-1)^r < L := lt_of_not_ge (Nat.find_min h (show k-1 < k by omega))
  calc
    _ ≤ N * (2 * (k-1))^r := Nat.mul_le_mul_left N (Nat.pow_le_pow_left (by omega) _)
    _ = 2^r * (N * (k-1)^r) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ prev.le

private lemma force_degree {r k N m A d : ℕ} (hr : 0 < r) (hn : 0 < N)
    (hu : N * k^r ≤ 2^r * (2*r*N^r)) (hm : factor r * A * m ≤ N)
    (h : N < 4*r*k*d) : 0 < d ∧ A*m ≤ d^r := by
  have hd : 0 < d := Nat.pos_of_mul_pos_left (hn.trans h)
  refine ⟨hd, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < factor r * N^r by unfold factor; positivity)
  calc
    _ = (factor r * A * m) * N^r := by ring
    _ ≤ N * N^r := Nat.mul_le_mul_right _ hm
    _ ≤ N * (4*r*k*d)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _)
    _ = (4*r)^r * (N * k^r) * d^r := by rw [mul_pow, mul_pow (4*r)]; ring
    _ ≤ (4*r)^r * (2^r * (2*r*N^r)) * d^r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
    _ = _ := by unfold factor; ring

end Ramsey567

namespace Ramsey567
open SimpleGraph Erdos567 Finset

/-- Sufficient local restriction on the forbidden pattern. -/
theorem dense_reduction {U : Type} [Fintype U] (F : SimpleGraph U) (r A : ℕ)
    (hr : 0 < r)
    (hf : ∀ {V : Type} {G : SimpleGraph V}, ¬F.IsContained G → Thin G r) :
    IsRamseySizeLinear F ↔ DenseTest F r A := by
  classical
  refine ⟨test_of_linear, ?_⟩
  rintro ⟨c, hc, test⟩
  let C := 8 + 2*c + factor r * A
  refine (linear_iff F).mpr ⟨C, by unfold C; omega, ?_⟩
  intro n H i hd G free
  let m := H.edgeSet.ncard
  let N := C * m
  have hn : n ≤ 2 * m := by simpa [m] using order_le hd
  by_cases hm : m = 0
  · have hn0 : n = 0 := by omega
    subst n
    exact ⟨⟨⟨Fin.elim0, fun {x} => Fin.elim0 x⟩, fun {x} => Fin.elim0 x⟩⟩
  have hp : 0 < N := by unfold N C; positivity
  have h8 : 8 * m ≤ N := Nat.mul_le_mul_right m (by unfold C; omega)
  have hc' : 2*c * m ≤ N := Nat.mul_le_mul_right m (by unfold C; omega)
  have ha : factor r * A * m ≤ N := Nat.mul_le_mul_right m (by unfold C; omega)
  obtain ⟨k, hk, hl, hu⟩ := choose_scale hr hp
  obtain ⟨s, hs, small⟩ := trim (hf free) hr (k := k) (by rw [Fintype.card_fin]; exact hl) hk
  rw [Fintype.card_fin] at hs
  change N ≤ 2*s.card at hs
  let B := G.comap (fun x : ↥s => x.val)
  have hB := comap_mono G (f := fun x : ↥s => x.val) Subtype.val_injective
  letI : Nonempty ↥s := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < s.card by omega)
    exact ⟨⟨x,hx⟩⟩
  have bd (x : ↥s) : B.degree x ≤ r*k := by
    let f : SimpleGraph.Copy B G := ⟨⟨fun x => x.val, fun h => h⟩, Subtype.val_injective⟩
    exact (f.degree_le x).trans (small _ x.property).le
  by_contra fail
  have failB : ¬ H.IsContained Bᶜ := fun e => fail (e.trans hB.2)
  obtain ⟨t, no, _, low, _⟩ := critical failB bd
  obtain ⟨K, j, he, miss, deg⟩ := restrict_target no
  have high (x : Fin t.card) : 0 < K.degree x ∧ A*K.edgeSet.ncard ≤ K.degree x ^ r := by
    obtain ⟨v, hv, hle⟩ := deg x
    have hh := low v hv
    rw [Fintype.card_coe] at hh
    have ht := card_le_univ t
    rw [Fintype.card_fin] at ht
    have hb := Nat.mul_le_mul_right (r*k) hle
    apply force_degree hr hp hu ((Nat.mul_le_mul_left _ he).trans ha)
    rw [show 4*r*k*K.degree x = 4*(K.degree x * (r*k)) by ring]
    omega
  apply miss
  refine test _ K (fun x => (high x).1) (fun x => by simpa using (high x).2) _ B ?_
    (fun h => free (h.trans hB.1))
  rw [Fintype.card_coe]
  apply (Nat.mul_le_mul_left c he).trans
  rw [mul_assoc] at hc'
  change c * m ≤ _
  omega

theorem K33_reduction (A : ℕ) : IsRamseySizeLinear K33 ↔ DenseTest K33 3 A :=
  dense_reduction K33 3 A (by decide) thin33

theorem Q3_reduction (A : ℕ) : IsRamseySizeLinear Q3 ↔ DenseTest Q3 4 A :=
  dense_reduction Q3 4 A (by decide) thinCube

end Ramsey567

/-! ## Edge counts across two sets -/

namespace Ramsey567.Rect
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def nbr (b : Finset V) (x : V) := b.filter (G.Adj x)
def deg (b : Finset V) (x : V) := (nbr G b x).card
def count (a b : Finset V) := ∑ x ∈ a, deg G b x

@[simp] lemma mem {x y : V} {b : Finset V} : y ∈ nbr G b x ↔ y ∈ b ∧ G.Adj x y :=
  mem_filter

lemma flip (a b : Finset V) : count G a b = count G b a := by
  simp only [count, deg, nbr, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.adj_comm y x]

lemma add {x : V} {a : Finset V} (h : x ∉ a) (b : Finset V) :
    count G (insert x a) b = deg G b x + count G a b := sum_insert h

lemma remove {x : V} {a : Finset V} (h : x ∈ a) (b : Finset V) :
    count G a b = deg G b x + count G (a.erase x) b := by
  simpa [insert_erase h] using add G (notMem_erase x a) b

lemma cut (s : Finset V) : ∃ a b : Finset V, Disjoint a b ∧ a ∪ b = s ∧
    count G s s ≤ 4 * count G a b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp,by simp,by simp [count]⟩
  | @insert x s hn ih =>
    obtain ⟨a,b,hd,rfl,h⟩ := ih
    obtain ⟨ha,hb⟩ := not_or.mp (mt mem_union.mpr hn)
    have hsum : deg G (a ∪ b) x = deg G a x + deg G b x := by
      unfold deg nbr
      rw [filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]
    have hself : deg G (insert x (a ∪ b)) x = deg G (a ∪ b) x := by
      simp [deg, nbr, filter_insert]
    rw [add G hn, hself, flip G _ (insert _ _), add G hn]
    by_cases hle : deg G a x ≤ deg G b x
    · refine ⟨insert x a, b, by simp [hd, hb], by simp, ?_⟩
      rw [add G ha]
      omega
    · refine ⟨a, insert x b, by simp [hd, ha], by simp, ?_⟩
      rw [flip G a (insert x b), add G hb, flip G b a]
      omega

/-- Deletion to two simultaneous minimum degree conditions. -/
lemma prune {a b : Finset V} {p q : ℕ} (h : p*a.card + q*b.card < count G a b) :
    ∃ s ⊆ a, ∃ t ⊆ b, s.Nonempty ∧ t.Nonempty ∧
      (∀ x ∈ s, p < deg G t x) ∧ (∀ y ∈ t, q < deg G s y) ∧
      count G a b ≤ count G s t + (p*a.card + q*b.card) := by
  classical
  let L := (a.powerset ×ˢ b.powerset).filter fun z =>
    count G a b + (p*z.1.card + q*z.2.card) ≤ count G z.1 z.2 + (p*a.card + q*b.card)
  have he : (a,b) ∈ L := by simp [L]
  obtain ⟨⟨s,t⟩, hst, hmin⟩ := exists_min_image L (fun z => z.1.card + z.2.card) ⟨_,he⟩
  obtain ⟨hab, heq⟩ := mem_filter.mp hst
  obtain ⟨hs,ht⟩ := mem_product.mp hab
  have sa := mem_powerset.mp hs
  have tb := mem_powerset.mp ht
  change count G a b + (p*s.card + q*t.card) ≤ count G s t + (p*a.card + q*b.card) at heq
  have pos : 0 < count G s t := by omega
  have sne : s.Nonempty := by
    by_contra! h
    simp [h, count] at pos
  have tne : t.Nonempty := by
    by_contra! h
    rw [flip] at pos
    simp [h, count] at pos
  refine ⟨s, sa, t, tb, sne, tne, ?_, ?_, by omega⟩
  · intro x hx
    by_contra! hx'
    have hsmall : (s.erase x, t) ∈ L := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr ((erase_subset x s).trans sa), ht⟩, ?_⟩
      rw [remove G hx t] at heq
      have hh := congrArg (p * ·) (card_erase_add_one hx)
      rw [Nat.mul_add, Nat.mul_one] at hh
      dsimp
      omega
    exact (Nat.add_lt_add_right (card_erase_lt_of_mem hx) t.card).not_ge (hmin _ hsmall)
  · intro y hy
    by_contra! hy'
    have hsmall : (s, t.erase y) ∈ L := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hs, mem_powerset.mpr ((erase_subset y t).trans tb)⟩, ?_⟩
      rw [flip G s t, remove G hy s, flip G (t.erase y) s] at heq
      have hh := congrArg (q * ·) (card_erase_add_one hy)
      rw [Nat.mul_add, Nat.mul_one] at hh
      dsimp
      omega
    exact (Nat.add_lt_add_left (card_erase_lt_of_mem hy) s.card).not_ge (hmin _ hsmall)

end Ramsey567.Rect

namespace Ramsey567.Rect
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b : Finset V}

def NoFan (G : SimpleGraph V) (a b : Finset V) :=
  ∀ x ∈ a, ∀ y ∈ a, ∀ z ∈ a, ∀ u ∈ b, ∀ v ∈ b,
    x ≠ y → x ≠ z → y ≠ z → u ≠ v →
    G.Adj x u → G.Adj y u → G.Adj y v → G.Adj z v → False

def NoHex (G : SimpleGraph V) (a b : Finset V) :=
  ∀ x ∈ a, ∀ y ∈ a, ∀ z ∈ a, ∀ u ∈ b, ∀ v ∈ b, ∀ w ∈ b,
    x ≠ y → x ≠ z → y ≠ z → u ≠ v → u ≠ w → v ≠ w →
    G.Adj x u → G.Adj y u → G.Adj y v → G.Adj z v → G.Adj z w → G.Adj x w → False

lemma avoid_two {s : Finset V} (hs : 2 < s.card) (x y : V) :
    ∃ z ∈ s, x ≠ z ∧ y ≠ z := by
  have h : ({x,y} : Finset V).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  obtain ⟨z, hz, he⟩ := exists_mem_notMem_of_card_lt_card (h.trans_lt hs)
  exact ⟨z, hz, fun e => he (by simp [e]), fun e => he (by simp [e])⟩

lemma fan_bound (h : NoFan G a b) : count G a b ≤ a.card + 2*b.card := by
  let t := b.filter (fun u => 2 < deg G a u)
  have st : t ⊆ b := filter_subset _ _
  have small (y) (hy : y ∈ a) : deg G t y ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu,hyu⟩ := (mem G).mp hu
    obtain ⟨hv,hyv⟩ := (mem G).mp hv
    obtain ⟨hu,hdu⟩ := mem_filter.mp hu
    obtain ⟨hv,hdv⟩ := mem_filter.mp hv
    obtain ⟨x, hx, hx', _⟩ := avoid_two hdu y y
    obtain ⟨z, hz, hxz, hyz⟩ := avoid_two hdv x y
    obtain ⟨hx, hux⟩ := (mem G).mp hx
    obtain ⟨hz, hvz⟩ := (mem G).mp hz
    exact Classical.byContradiction (fun he => h x hx y hy z hz u hu v hv hx'.symm hxz hyz he
      hux.symm hyu hyv hvz.symm)
  have upper : count G a t ≤ a.card := by
    simpa [count] using sum_le_sum (s := a) small
  have rest : count G (b \ t) a ≤ 2*b.card := by
    have low (x) (hx : x ∈ b \ t) : deg G a x ≤ 2 := by
      obtain ⟨hb,hn⟩ := mem_sdiff.mp hx
      exact le_of_not_gt fun he => hn (mem_filter.mpr ⟨hb,he⟩)
    calc
      _ ≤ ∑ _x ∈ b \ t, 2 := sum_le_sum low
      _ = 2 * (b \ t).card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card sdiff_subset)
  rw [flip G a b]
  rw [flip G a t] at upper
  have he : count G (b \ t) a + count G t a = count G b a :=
    sum_sdiff st
  omega

end Ramsey567.Rect

namespace Ramsey567.Rect
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b : Finset V}

lemma degree_lower {p : ℕ} (h : ∀ x ∈ a, p < deg G b x) :
    a.card * (p+1) ≤ count G a b := by
  calc
    _ = ∑ _x ∈ a, (p+1) := by simp
    _ ≤ _ := sum_le_sum h

lemma hex_layers (h : NoHex G a b) {r : V} (hr : r ∈ a) {p q : ℕ}
    (hp : ∀ x ∈ a, p < deg G b x) (hq : ∀ u ∈ b, q < deg G a u)
    (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) : p*p*q ≤ 16*b.card := by
  classical
  let U := nbr G b r
  let C := (a.erase r).filter fun x => ∃ u ∈ U, G.Adj x u
  let D := b \ U
  have su : U ⊆ b := filter_subset _ _
  have sub (x) (hx : x ∈ C) := mem_erase.mp (mem_filter.mp hx).1
  have par (x) (hx : x ∈ C) := (mem_filter.mp hx).2
  have first : NoFan G U C := by
    intro u hu v hv w hw x hx y hy huv huw hvw hxy hux hvx hvy hwy
    exact h x (sub x hx).2 y (sub y hy).2 r hr v (su hv) w (su hw) u (su hu)
      hxy (sub x hx).1 (sub y hy).1 hvw huv.symm huw.symm
      hvx.symm hvy.symm hwy.symm ((mem G).mp hw).2 ((mem G).mp hu).2 hux.symm
  have second : NoFan G C D := by
    intro x hx y hy z hz u hu v hv hxy hxz hyz huv hxu hyu hyv hzv
    obtain ⟨w, hw, hyw⟩ := par y hy
    have force (l) (hl : l ∈ C) (hly : l ≠ y) (i) (hi : i ∈ D)
        (hli : G.Adj l i) (hyi : G.Adj y i) : G.Adj l w := by
      obtain ⟨j,hj,hlj⟩ := par l hl
      by_cases hjw : j = w
      · exact hjw ▸ hlj
      obtain ⟨hib, hin⟩ := mem_sdiff.mp hi
      exact (h l (sub l hl).2 y (sub y hy).2 r hr i hib w (su hw) j (su hj)
        hly (sub l hl).1 (sub y hy).1 (fun e => hin (e.symm ▸ hw))
        (fun e => hin (e.symm ▸ hj)) (Ne.symm hjw) hli hyi hyw
        ((mem G).mp hw).2 ((mem G).mp hj).2 hlj).elim
    exact h x (sub x hx).2 y (sub y hy).2 z (sub z hz).2
      u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 w (su hw)
      hxy hxz hyz huv (fun e => (mem_sdiff.mp hu).2 (e.symm ▸ hw))
      (fun e => (mem_sdiff.mp hv).2 (e.symm ▸ hw)) hxu hyu hyv hzv
      (force z hz hyz.symm v hv hzv hyv) (force x hx hxy u hu hxu hyu)
  have size : p < U.card := hp r hr
  have lo : U.card * q ≤ count G U C := by
    have per (u) (hu : u ∈ U) : q ≤ deg G C u := by
      have sub' : (nbr G a u).erase r ⊆ nbr G C u := by
        intro x hx
        obtain ⟨hn,hx⟩ := mem_erase.mp hx
        obtain ⟨hx,he⟩ := (mem G).mp hx
        exact (mem G).mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hn,hx⟩, u, hu, he.symm⟩,he⟩
      have hle := card_le_card sub'
      rw [card_erase_of_mem ((mem G).mpr ⟨hr, ((mem G).mp hu).2.symm⟩)] at hle
      have hq' := hq u (su hu)
      unfold deg at *
      omega
    simpa [count] using sum_le_sum (s := U) per
  have lo' := degree_lower (a := C) (p := p) (fun x hx => hp x (sub x hx).2)
  have split : count G C b = count G U C + count G C D := by
    rw [flip G U C]
    unfold count
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    unfold deg nbr
    rw [show b.filter (G.Adj x) = U.filter (G.Adj x) ∪ D.filter (G.Adj x) by
      rw [← filter_union]; simp [D, union_sdiff_of_subset su]]
    exact card_union_of_disjoint ((show Disjoint U D from Finset.disjoint_left.mpr fun _ h h2 => (mem_sdiff.mp h2).2 h).mono
      (filter_subset _ _) (filter_subset _ _))
  have up := fan_bound first
  have up' := fan_bound second
  have td : D.card ≤ b.card := card_le_card sdiff_subset
  have h1 : p*q ≤ 4*C.card := by
    have h2 := Nat.mul_le_mul_left U.card hq4
    have h3 := Nat.mul_le_mul_right q size.le
    omega
  have h2 : C.card * p ≤ 4*b.card := by
    rw [Nat.mul_add, Nat.mul_one] at lo'
    have h3 := Nat.mul_le_mul_left C.card hp4
    have h4 := Nat.mul_le_mul_left U.card hq4
    have h5 : U.card + D.card = b.card := by unfold D; rw [card_sdiff_of_subset su]; omega
    omega
  calc
    _ = p*q*p := by ring
    _ ≤ 4*C.card*p := Nat.mul_le_mul_right _ h1
    _ ≤ _ := by rw [mul_assoc]; omega

end Ramsey567.Rect

namespace Ramsey567.Rect
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b : Finset V}

lemma hex_cubic (h : NoHex G a b) :
    count G a b ≤ 16*(a.card + b.card) ∨ (count G a b)^3 ≤ 8192 * (a.card*b.card)^2 := by
  by_cases low : count G a b ≤ 16*(a.card + b.card)
  · exact Or.inl low
  right
  have ha : 0 < a.card := by
    by_contra! h
    simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero h), count] at low
  have hb : 0 < b.card := by
    by_contra! h
    rw [flip] at low
    simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero h), count] at low
  let e := count G a b
  let p := e / (4*a.card)
  let q := e / (4*b.card)
  have cut_scale (m : ℕ) (hm : 0 < m) (h : 16*m < e) :
      4 ≤ e/(4*m) ∧ 4*(e/(4*m)*m) ≤ e ∧ e ≤ 8*m*(e/(4*m)) := by
    have le := Nat.div_mul_le_self e (4*m)
    have lt := Nat.mod_lt e (show 0 < 4*m by omega)
    have eq := Nat.mod_add_div e (4*m)
    have hn : 4 ≤ e/(4*m) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    rw [Nat.mul_left_comm] at le
    rw [mul_assoc] at eq
    have hp := Nat.mul_le_mul_left m hn
    rw [mul_comm (e/(4*m)) m] at le ⊢
    rw [mul_assoc 8]
    omega
  obtain ⟨hp, h1, h2⟩ := cut_scale a.card ha (by unfold e; omega)
  obtain ⟨hq, h3, h4⟩ := cut_scale b.card hb (by unfold e; omega)
  obtain ⟨s,hs,t,ht,⟨r,hr⟩,_,ma,mb,_⟩ := prune (G := G) (a := a) (b := b) (p := p) (q := q)
    (by change p*a.card + q*b.card < e; unfold p q; omega)
  have hh : NoHex G s t := fun x hx y hy z hz u hu v hv w hw =>
    h x (hs hx) y (hs hy) z (hs hz) u (ht hu) v (ht hv) w (ht hw)
  have h5 := (hex_layers hh hr ma mb hp hq).trans (Nat.mul_le_mul_left 16 (card_le_card ht))
  calc
    _ = e * e * e := by ring
    _ ≤ (8*a.card*p) * (8*a.card*p) * (8*b.card*q) := Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h4
    _ = (512*a.card^2*b.card)*(p*p*q) := by ring
    _ ≤ (512*a.card^2*b.card)*(16*b.card) := Nat.mul_le_mul_left _ h5
    _ = _ := by ring

lemma hex_bound (h : NoHex G a b) (k : ℕ) :
    k^2 * count G a b ≤ 16*k^2*(a.card+b.card) + 32*(k^6 + a.card*b.card) := by
  rcases hex_cubic h with l|u
  · have hh := Nat.mul_le_mul_left (k^2) l
    rw [← mul_assoc, mul_comm _ 16] at hh
    omega
  apply le_trans _ (Nat.le_add_left _ _)
  let t := a.card*b.card
  have hh : (k^2 * count G a b)^3 ≤ (32*(k^6 + t))^3 := by
    calc
      _ = k^6 * (count G a b)^3 := by ring
      _ ≤ k^6 * (8192*t^2) := Nat.mul_le_mul_left _ u
      _ = 8192 * (k^6*t*t) := by ring
      _ ≤ 32768 * ((k^6+t)*(k^6+t)*(k^6+t)) :=
        Nat.mul_le_mul (by decide) (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (Nat.le_add_left _ _))
      _ = _ := by ring
  exact le_of_not_gt fun he => hh.not_gt (Nat.pow_lt_pow_left he (by decide))

end Ramsey567.Rect

namespace Ramsey567.Rect
open Finset SimpleGraph Erdos567
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b : Finset V}

private def four (a b c d : V) : Fin 4 → V
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private lemma four_inj {x y z w : V} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w)
    (h4 : y ≠ z) (h5 : y ≠ w) (h6 : z ≠ w) : Function.Injective (four x y z w) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [four, h1, h2, h3, h4, h5, h6,
    Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]

theorem local_hex (free : ¬Q3.IsContained G) (dis : Disjoint a b)
    {p q : V} (hp : p ∈ a) (hq : q ∈ b) :
    NoHex G ((nbr G a q).erase p) ((nbr G b p).erase q) := by
  intro x hx y hy z hz u hu v hv w hw hxy hxz hyz huv huw hvw hxu hyu hyv hzv hzw hxw
  simp only [mem_erase, mem] at hx hy hz hu hv hw
  let f := four p x y z
  let g := four q v w u
  have hf : Function.Injective f := four_inj hx.1.symm hy.1.symm hz.1.symm hxy hxz hyz
  have hg : Function.Injective g := four_inj hv.1.symm hw.1.symm hu.1.symm hvw huv.symm huw.symm
  have fa (i) : f i ∈ a := by
    fin_cases i <;> first | exact hp | exact hx.2.1 | exact hy.2.1 | exact hz.2.1
  have gb (i) : g i ∈ b := by
    fin_cases i <;> first | exact hq | exact hu.2.1 | exact hv.2.1 | exact hw.2.1
  have ne (i j) : f i ≠ g j := fun he => disjoint_left.mp dis (fa i) (he.symm ▸ gb j)
  apply free
  refine cube_iff.mpr ⟨Sum.elim f g, ?_, ?_⟩
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (hf he)
    · exact (ne i j he).elim
    · exact (ne j i he.symm).elim
    · exact congrArg Sum.inr (hg he)
  · intro i j hij
    change G.Adj (f i) (g j)
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hu.2.2 | exact hv.2.2 | exact hw.2.2
            | exact hx.2.2.symm | exact hy.2.2.symm | exact hz.2.2.symm
            | exact hxu | exact hyu | exact hyv | exact hzv | exact hzw | exact hxw

lemma one_loss (x : V) (a b : Finset V) :
    count G a b ≤ count G (a.erase x) b + b.card := by
  by_cases hx : x ∈ a
  · rw [remove G hx b, add_comm]
    exact Nat.add_le_add_left (card_le_card (filter_subset _ _)) _
  · rw [erase_eq_of_notMem hx]
    omega

lemma local_bound (free : ¬Q3.IsContained G) (dis : Disjoint a b)
    {x y : V} (hx : x ∈ a) (hy : y ∈ b) (k : ℕ) :
    k^2 * count G (nbr G b x) (nbr G a y) ≤
      17*k^2*(deg G b x + deg G a y) + 32*(k^6 + deg G b x * deg G a y) := by
  let s := nbr G a y
  let t := nbr G b x
  have loss : count G t s ≤ count G (s.erase x) (t.erase y) + (t.card + s.card) := by
    have h1 := one_loss (G := G) y t s
    rw [flip G (t.erase y) s] at h1
    have h2 := one_loss (G := G) x s (t.erase y)
    have h3 := card_le_card (erase_subset y t)
    omega
  have h := hex_bound (local_hex free dis hx hy) k
  have hs := card_le_card (erase_subset x s)
  have ht := card_le_card (erase_subset y t)
  calc
    _ ≤ k^2 * (count G (s.erase x) (t.erase y) + (t.card + s.card)) :=
      Nat.mul_le_mul_left _ loss
    _ ≤ (16*k^2*(s.card+t.card) + 32*(k^6 + s.card*t.card)) + k^2*(t.card+s.card) := by
      rw [mul_add]
      apply Nat.add_le_add_right
      exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hs ht))
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul hs ht) _)))
    _ = _ := by unfold deg s t; ring

end Ramsey567.Rect

namespace Ramsey567.Rect
open Finset SimpleGraph Erdos567
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def walks (a b : Finset V) :=
  ∑ x ∈ a, ∑ y ∈ b, count G (nbr G b x) (nbr G a y)

private lemma swap4 (a b : Finset V) (f : V → V → V → V → ℕ) :
    (∑ x ∈ a, ∑ y ∈ b, ∑ u ∈ b, ∑ v ∈ a, f x y u v) =
    ∑ u ∈ b, ∑ v ∈ a, ∑ x ∈ a, ∑ y ∈ b, f x y u v := by
  calc
    _ = ∑ x ∈ a, ∑ u ∈ b, ∑ y ∈ b, ∑ v ∈ a, f x y u v :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ u ∈ b, ∑ x ∈ a, ∑ y ∈ b, ∑ v ∈ a, f x y u v := sum_comm
    _ = ∑ u ∈ b, ∑ x ∈ a, ∑ v ∈ a, ∑ y ∈ b, f x y u v :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

lemma walks_eq (a b : Finset V) :
    walks G a b = ∑ u ∈ b, ∑ v ∈ nbr G a u, deg G a u * deg G b v := by
  let f (x y u v : V) := if G.Adj u v then
    (if G.Adj u x then 1 else 0 : ℕ) * (if G.Adj v y then 1 else 0) else 0
  calc
    _ = ∑ x ∈ a, ∑ y ∈ b, ∑ u ∈ b, ∑ v ∈ a, f x y u v := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      unfold count deg nbr
      rw [sum_filter]
      refine sum_congr rfl fun u _ => ?_
      rw [card_filter, sum_filter]
      by_cases h : G.Adj x u
      · rw [ite_eq_left h]
        refine sum_congr rfl fun v _ => ?_
        simp only [f, G.adj_comm u x, G.adj_comm v y, h, ↓reduceIte]
        split_ifs <;> simp
      · simp [f, h, G.adj_comm u x]
    _ = _ := by
      rw [swap4]
      refine sum_congr rfl fun u _ => ?_
      unfold nbr
      rw [sum_filter]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : G.Adj u v
      · simp only [f, h, ↓reduceIte, deg, nbr, card_filter]
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
      · simp [f, h]

end Ramsey567.Rect

namespace Ramsey567.Rect
open Finset SimpleGraph Erdos567
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b : Finset V}

lemma walks_lower {d : ℕ} (ha : ∀ x ∈ a, d < deg G b x) (hb : ∀ y ∈ b, d < deg G a y) :
    count G a b * d^2 ≤ walks G a b := by
  rw [walks_eq, flip G a b]
  unfold count
  rw [sum_mul]
  apply sum_le_sum
  intro u hu
  calc
    _ = ∑ _v ∈ nbr G a u, d^2 := by simp [deg]
    _ ≤ _ := sum_le_sum fun v hv => by
      rw [pow_two]
      exact Nat.mul_le_mul (hb u hu).le (ha v ((mem G).mp hv).1).le

lemma walks_upper (free : ¬Q3.IsContained G) (dis : Disjoint a b) (k : ℕ) :
    k^2 * walks G a b ≤
      17*k^2*((a.card+b.card)*count G a b) +
      32*(a.card*b.card*k^6 + count G a b ^ 2) := by
  let e := count G a b
  have he : ∑ y ∈ b, deg G a y = e := flip G b a
  have he' : ∑ x ∈ a, deg G b x = e := rfl
  unfold walks
  rw [mul_sum]
  calc
    _ ≤ ∑ x ∈ a, (17*k^2*(b.card*deg G b x + e) + 32*(b.card*k^6 + deg G b x * e)) := by
      apply sum_le_sum
      intro x hx
      rw [mul_sum]
      apply (sum_le_sum (fun y hy => local_bound free dis hx hy k)).trans
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib,
        ← mul_sum, he]
      simp
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib,
        ← mul_sum, ← sum_mul a (deg G b) e, he']
      simp only [sum_const, smul_eq_mul, e]
      ring

end Ramsey567.Rect

namespace Ramsey567.Rect
open Finset SimpleGraph Erdos567

private lemma walk_arith {n k d e x y w : ℕ} (hk : 0 < k) (hn : n ≤ k^5)
    (hx : x ≤ n) (hy : y ≤ n) (he : 0 < e) (h1 : n*d ≤ e) (h2 : e ≤ 8*n*d)
    (hd : 1024*k^3 ≤ d) (low : e*d^2 ≤ w)
    (up : k^2*w ≤ 17*k^2*((x+y)*e) + 32*(x*y*k^6 + e^2)) : False := by
  have kd : k^3 ≤ d := by omega
  have k2 : k^2 ≤ d := (Nat.pow_le_pow_right hk (show 2 ≤ 3 by decide)).trans kd
  have a : x*y*k^6 ≤ e^2 := by
    calc
      _ = (x*k^3)*(y*k^3) := by ring
      _ ≤ e*e := Nat.mul_le_mul ((Nat.mul_le_mul hx kd).trans h1) ((Nat.mul_le_mul hy kd).trans h1)
      _ = _ := by ring
  have b : 17*k^2*((x+y)*e) ≤ 34*n*d*e := by
    calc
      _ ≤ 17*d*((n+n)*e) := Nat.mul_le_mul (Nat.mul_le_mul_left _ k2)
        (Nat.mul_le_mul_right _ (Nat.add_le_add hx hy))
      _ = _ := by ring
  have c : e^2 ≤ 8*n*d*e := by rw [pow_two]; exact Nat.mul_le_mul_right _ h2
  have t : k^2*d ≤ 546*n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < d * e by
      have dp : 0 < d := lt_of_lt_of_le (by positivity) kd
      positivity)
    calc
      _ = k^2*(e*d^2) := by ring
      _ ≤ k^2*w := Nat.mul_le_mul_left _ low
      _ ≤ 34*n*d*e + 32*(8*n*d*e + 8*n*d*e) :=
        up.trans (Nat.add_le_add b (Nat.mul_le_mul_left _ (Nat.add_le_add (a.trans c) c)))
      _ = _ := by ring
  have f : 1024*k^5 ≤ 546*n := by
    rw [show 1024*k^5 = k^2*(1024*k^3) by ring]
    exact (Nat.mul_le_mul_left _ hd).trans t
  have kp : 0 < k^5 := by positivity
  omega

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b : Finset V}

lemma cube_rect (free : ¬Q3.IsContained G) (dis : Disjoint a b)
    {n k : ℕ} (ha : a.card ≤ n) (hb : b.card ≤ n) (hn : 0 < n)
    (hk : 0 < k) (hkn : n ≤ k^5) : count G a b ≤ 4096*n*k^3 := by
  by_contra! h
  let d := count G a b / (4*n)
  have hd : 1024*k^3 ≤ d := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [show 1024*k^3*(4*n) = 4096*n*k^3 by ring]
    exact h.le
  have hd' : 0 < d := lt_of_lt_of_le (by positivity) hd
  have low : 4*(n*d) ≤ count G a b := by
    rw [← mul_assoc, mul_comm]
    exact Nat.div_mul_le_self _ _
  have high : count G a b ≤ 8*n*d := by
    have e : count G a b % (4*n) + 4*n*d = count G a b := Nat.mod_add_div _ _
    have ht := Nat.mod_lt (count G a b) (show 0 < 4*n by omega)
    have hg := Nat.le_mul_of_pos_right n hd'
    rw [mul_assoc] at e ⊢
    omega
  have s1 := Nat.mul_le_mul_left d ha
  have s2 := Nat.mul_le_mul_left d hb
  rw [mul_comm d n] at s1 s2
  obtain ⟨s,hs,t,ht,_,_,hp,hq,keep⟩ :=
    prune (G := G) (a := a) (b := b) (p := d) (q := d) (by omega)
  have le : count G s t ≤ count G a b := by
    calc
      _ ≤ ∑ x ∈ s, deg G b x := sum_le_sum fun x _ =>
        card_le_card (filter_subset_filter _ ht)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  exact walk_arith hk hkn ((card_le_card hs).trans ha) ((card_le_card ht).trans hb)
    (by omega) (by omega) (le.trans high) hd (walks_lower hp hq)
    (walks_upper free (dis.mono hs ht) k)

end Ramsey567.Rect

namespace Ramsey567.Rect
open Finset SimpleGraph Erdos567

theorem cube_trim {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (free : ¬Q3.IsContained G) {k : ℕ} (hk : 0 < k)
    (hn : 0 < Fintype.card V) (hkn : Fintype.card V ≤ k^5) :
    ∃ s : Finset V, Fintype.card V ≤ 2*s.card ∧ ∀ x ∈ s, G.degree x < 32768*k^3 := by
  obtain ⟨a,b,hd,_,hs⟩ := cut G univ
  have up := cube_rect free hd (card_le_univ a) (card_le_univ b) hn hk hkn
  let d := 32768*k^3
  let t := univ.filter (fun x => d ≤ G.degree x)
  have dp : 0 < d := by unfold d; positivity
  have total : t.card*d ≤ count G univ univ := by
    calc
      _ = ∑ _x ∈ t, d := by simp
      _ ≤ ∑ x ∈ t, deg G univ x := by
        apply sum_le_sum
        intro x hx
        have h : nbr G univ x = G.neighborFinset x := by ext; simp
        rw [deg, h]
        exact (mem_filter.mp hx).2
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have small : 2*t.card ≤ Fintype.card V := by
    apply Nat.le_of_mul_le_mul_right _ dp
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 2 (total.trans (hs.trans (Nat.mul_le_mul_left 4 up)))).trans
      (by unfold d; exact le_of_eq (by ring))
  refine ⟨univ \ t, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  · intro x hx
    exact lt_of_not_ge (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, h⟩))

end Ramsey567.Rect

namespace Ramsey567
open SimpleGraph Erdos567 Finset

private def cubeFactor : ℕ := (4*32768)^5 * 32^3

private lemma cube_scale {N : ℕ} (hn : 0 < N) : ∃ k : ℕ, 0 < k ∧ N ≤ k^5 ∧ k^5 ≤ 32*N := by
  have h : ∃ k : ℕ, N ≤ k^5 := ⟨N, Nat.le_self_pow (by decide) _⟩
  let k := Nat.find h
  have hk : N ≤ k^5 := Nat.find_spec h
  have hp : 0 < k := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_pow (by decide : 5 ≠ 0)] at hk
    omega
  refine ⟨k, hp, hk, ?_⟩
  by_cases he : k = 1
  · rw [he, one_pow]; omega
  have prev : (k-1)^5 < N := lt_of_not_ge (Nat.find_min h (show k-1 < k by omega))
  calc
    _ ≤ (2 * (k-1))^5 := Nat.pow_le_pow_left (by omega) _
    _ = 32 * (k-1)^5 := by rw [mul_pow]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ prev.le

private lemma cube_force {k N m A d : ℕ} (hn : 0 < N)
    (hu : k^5 ≤ 32*N) (hm : cubeFactor * A * m ≤ N)
    (h : N < 4*32768*k^3*d) : 0 < d ∧ A*m^2 ≤ d^5 := by
  have hd : 0 < d := Nat.pos_of_mul_pos_left (hn.trans h)
  refine ⟨hd, ?_⟩
  have hp : 0 < cubeFactor := by unfold cubeFactor; positivity
  have hm' : A*m^2*cubeFactor ≤ N^2 := by
    by_cases hz : A = 0
    · simp [hz]
    have hle : m ≤ N := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hp (by omega))).trans hm
    rw [show A*m^2*cubeFactor = (cubeFactor*A*m)*m by ring, pow_two]
    exact Nat.mul_le_mul hm hle
  apply Nat.le_of_mul_le_mul_right _ (show 0 < cubeFactor*N^3 by positivity)
  calc
    _ = A*m^2*cubeFactor*N^3 := by ring
    _ ≤ N^2*N^3 := Nat.mul_le_mul_right _ hm'
    _ = N^5 := by ring
    _ ≤ (4*32768*k^3*d)^5 := Nat.pow_le_pow_left h.le _
    _ = d^5 * ((4*32768)^5 * (k^5)^3) := by ring
    _ ≤ d^5 * ((4*32768)^5 * (32*N)^3) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))
    _ = _ := by unfold cubeFactor; ring

/-- It suffices to prove a linear bound for targets with minimum degree
at least an arbitrarily large constant times the two-fifths power of their size. -/
theorem cube_dense (A : ℕ) : IsRamseySizeLinear Q3 ↔ DenseTest Q3 5 A 2 := by
  classical
  refine ⟨test_of_linear, ?_⟩
  rintro ⟨c, hc, test⟩
  let C := 8 + 2*c + cubeFactor * A
  refine (linear_iff Q3).mpr ⟨C, by unfold C; omega, ?_⟩
  intro n H i hd G free
  let m := H.edgeSet.ncard
  let N := C * m
  have hn : n ≤ 2 * m := by simpa [m] using order_le hd
  by_cases hm : m = 0
  · have hn0 : n = 0 := by omega
    subst n
    exact ⟨⟨⟨Fin.elim0, fun {x} => Fin.elim0 x⟩, fun {x} => Fin.elim0 x⟩⟩
  have hp : 0 < N := by unfold N C; positivity
  have h8 : 8 * m ≤ N := Nat.mul_le_mul_right m (by unfold C; omega)
  have hc' : 2*c * m ≤ N := Nat.mul_le_mul_right m (by unfold C; omega)
  have ha : cubeFactor * A * m ≤ N := Nat.mul_le_mul_right m (by unfold C; omega)
  obtain ⟨k, hk, hl, hu⟩ := cube_scale hp
  obtain ⟨s, hs, small⟩ := Rect.cube_trim free hk (by rw [Fintype.card_fin]; exact hp) (by rw [Fintype.card_fin]; exact hl)
  rw [Fintype.card_fin] at hs
  change N ≤ 2*s.card at hs
  let B := G.comap (fun x : ↥s => x.val)
  have hB := comap_mono G (f := fun x : ↥s => x.val) Subtype.val_injective
  letI : Nonempty ↥s := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < s.card by omega)
    exact ⟨⟨x,hx⟩⟩
  have bd (x : ↥s) : B.degree x ≤ 32768*k^3 := by
    let f : SimpleGraph.Copy B G := ⟨⟨fun x => x.val, fun h => h⟩, Subtype.val_injective⟩
    exact (f.degree_le x).trans (small _ x.property).le
  by_contra fail
  have failB : ¬ H.IsContained Bᶜ := fun e => fail (e.trans hB.2)
  obtain ⟨t, no, _, low, _⟩ := critical failB bd
  obtain ⟨K, j, he, miss, deg⟩ := restrict_target no
  have high (x : Fin t.card) : 0 < K.degree x ∧ A*K.edgeSet.ncard^2 ≤ K.degree x ^ 5 := by
    obtain ⟨v, hv, hle⟩ := deg x
    have hh := low v hv
    rw [Fintype.card_coe] at hh
    have ht := card_le_univ t
    rw [Fintype.card_fin] at ht
    have hb := Nat.mul_le_mul_right (32768*k^3) hle
    apply cube_force hp hu ((Nat.mul_le_mul_left _ he).trans ha)
    rw [show 4*32768*k^3*K.degree x = 4*(K.degree x * (32768*k^3)) by ring]
    omega
  apply miss
  refine test _ K (fun x => (high x).1) (fun x => (high x).2) _ B ?_
    (fun h => free (h.trans hB.1))
  rw [Fintype.card_coe]
  apply (Nat.mul_le_mul_left c he).trans
  rw [mul_assoc] at hc'
  change c * m ≤ _
  omega

end Ramsey567

/-! ## Orthogonality construction on four-dimensional cones -/

namespace Ramsey567.Cone
open SimpleGraph Erdos567 LinearMap Module Submodule Finset

variable {V E K : Type} [Field K] [AddCommGroup E] [Module K E]

/-- Every hyperplane section away from zero has no three collinear points. -/
def SectionCap (K : Type) [Field K] [Module K E] (p : V → E) :=
  ∀ (f : Fin 3 → V), Function.Injective f → ∀ L : E →ₗ[K] K,
    (∀ i, L (p (f i)) = 1) → LinearIndependent K (p ∘ f)

theorem bilinear_free [FiniteDimensional K E] {G : SimpleGraph V} (p : V → E)
    (cap : SectionCap K p) (dim : finrank K E ≤ 4)
    (B : LinearMap.BilinForm K E) (nd : B.Nondegenerate)
    (h : ∀ x y, G.Adj x y → B (p x) (p y) = 1) : ¬K33.IsContained G := by
  intro hc
  obtain ⟨a,b,ha,hb,he⟩ := k33_iff.mp hc
  have eq (i j) := h _ _ (he i j)
  have ia := cap a ha (B.flip (p (b 0))) (fun i => eq i 0)
  have ib := cap b hb (B (p (a 0))) (fun j => eq 0 j)
  let X := Submodule.span K (Set.range (p ∘ a))
  let Y := Submodule.span K (Set.range (p ∘ b))
  let Z := Submodule.span K ({p (b 0)} : Set E)
  have dx : finrank K X = 3 := (finrank_span_eq_card ia).trans (Fintype.card_fin _)
  have dy : finrank K Y = 3 := (finrank_span_eq_card ib).trans (Fintype.card_fin _)
  have dz : finrank K Z ≤ 1 := by
    exact (finrank_span_le_ncard _ (Set.finite_singleton _)).trans (by simp)
  have sub : Y ≤ B.orthogonal X ⊔ Z := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    refine Submodule.mem_sup.mpr ⟨p (b j) - p (b 0), ?_, p (b 0),
      Submodule.subset_span (Set.mem_singleton _), sub_add_cancel _ _⟩
    have ker : X ≤ LinearMap.ker (B.flip (p (b j) - p (b 0))) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      change B (p (a i)) (p (b j) - p (b 0)) = 0
      rw [map_sub, eq, eq, sub_self]
    exact fun _ hx => ker hx
  have hlo := Submodule.finrank_mono sub
  have hhi := Submodule.finrank_sup_add_finrank_inf_eq (B.orthogonal X) Z
  rw [LinearMap.BilinForm.finrank_orthogonal nd X] at hhi
  omega

end Ramsey567.Cone

namespace Ramsey567.Cone
open SimpleGraph Erdos567 LinearMap Module Submodule Finset
variable {V E K : Type} [Field K] [AddCommGroup E] [Module K E]

/-- A quadratic cone works if independent generators are not mutually polar.
The incidence form used for the edges may be unrelated to this form. -/
theorem quadratic_cap (p : V → E) (inj : Function.Injective p)
    (Q : LinearMap.BilinForm K E) (sing : ∀ x, Q (p x) (p x) = 0)
    (sep : ∀ x y, Q (p x) (p y) + Q (p y) (p x) = 0 →
      ∃ c : K, p y = c • p x) : SectionCap K p := by
  intro f hf L h
  have neq (i j : Fin 3) (hne : i ≠ j) :
      Q (p (f i)) (p (f j)) + Q (p (f j)) (p (f i)) ≠ 0 := by
    intro he
    obtain ⟨c,hc⟩ := sep _ _ he
    have hc1 := congrArg L hc
    rw [map_smul, h, h, smul_eq_mul, mul_one] at hc1
    rw [← hc1, one_smul] at hc
    exact hne (hf (inj hc.symm))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  simp only [Function.comp_apply] at hc
  have mass := congrArg L hc
  rw [map_add, map_add, map_smul, map_smul, map_smul, h, h, h, map_zero] at mass
  simp only [smul_eq_mul, mul_one] at mass
  have isolate (i j k : Fin 3) (hij : i ≠ j)
      (e : c i • p (f i) + c j • p (f j) + c k • p (f k) = 0) : c i * c j = 0 := by
    have eq := eq_neg_of_add_eq_zero_left e
    have sq := congrArg (fun z => Q z z) eq
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_neg,
      LinearMap.neg_apply, neg_neg, smul_eq_mul, sing, mul_zero] at sq
    apply (mul_eq_zero.mp (show c i * c j *
      (Q (p (f i)) (p (f j)) + Q (p (f j)) (p (f i))) = 0 from ?_)).resolve_right (neq i j hij)
    convert sq using 1 <;> ring
  have h01 := mul_eq_zero.mp (isolate 0 1 2 (by decide) hc)
  have h02 := mul_eq_zero.mp (isolate 0 2 1 (by decide) (by rwa [add_right_comm]))
  have h12 := mul_eq_zero.mp (isolate 1 2 0 (by decide) (by rw [add_comm, ← add_assoc]; exact hc))
  intro i
  fin_cases i <;> rcases h01 with h01|h01 <;>
    rcases h02 with h02|h02 <;> rcases h12 with h12|h12 <;> simp_all

end Ramsey567.Cone

/-! ## Non-clique lower bounds by covering injections with ordered pairs -/

namespace Ramsey567
open SimpleGraph Finset
variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}

open Classical in
noncomputable def safe {k : ℕ} (G : SimpleGraph V) (f : Fin k → V) : Finset (Fin k × Fin k) :=
  univ.filter fun ij => ¬G.Adj (f ij.1) (f ij.2)

/-- A finite counting bound, with loops and repeated pairs allowed in the sample. -/
theorem hit_all {k m b : ℕ}
    (dense : ∀ f : Fin k → V, Function.Injective f → (safe G f).card ≤ b)
    (room : Fintype.card V ^ k * b^m < (k*k)^m) :
    ∃ w : Fin m → Fin k × Fin k, ∀ f : Fin k → V, Function.Injective f →
      ∃ i, G.Adj (f (w i).1) (f (w i).2) := by
  classical
  let I := univ.filter (fun f : Fin k → V => Function.Injective f)
  let bad (f : Fin k → V) := univ.filter (fun w : Fin m → Fin k × Fin k =>
    ∀ i, w i ∈ safe G f)
  have size (f) (hf : f ∈ I) : (bad f).card ≤ b^m := by
    let enc : ↥(bad f) → (Fin m → ↥(safe G f)) :=
      fun w i => ⟨w.val i, (mem_filter.mp w.property).2 i⟩
    have inj : Function.Injective enc := by
      intro w z e
      exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
    have h := Fintype.card_le_of_injective enc inj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h
    exact h.trans (Nat.pow_le_pow_left (dense f (mem_filter.mp hf).2) m)
  have few : (I.biUnion bad).card < (univ : Finset (Fin m → Fin k × Fin k)).card := by
    calc
      _ ≤ ∑ f ∈ I, (bad f).card := card_biUnion_le
      _ ≤ ∑ _f ∈ I, b^m := sum_le_sum size
      _ = I.card * b^m := by simp
      _ ≤ Fintype.card (Fin k → V) * b^m := Nat.mul_le_mul_right _ (card_le_univ I)
      _ < _ := by simpa using room
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨w, fun f hf => ?_⟩
  by_contra! h
  exact hw (mem_biUnion.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hf⟩,
    mem_filter.mpr ⟨mem_univ _, fun i => mem_filter.mpr ⟨mem_univ _, h i⟩⟩⟩)

theorem sparse_target {k m b : ℕ} (hk : 2 ≤ k)
    (dense : ∀ f : Fin k → V, Function.Injective f → (safe G f).card ≤ b)
    (room : Fintype.card V ^ k * b^m < (k*k)^m) :
    ∃ (H : SimpleGraph (Fin k)) (_ : DecidableRel H.Adj),
      (∀ v, 0 < H.degree v) ∧ H.edgeSet.ncard ≤ m + k ∧ ¬H.IsContained Gᶜ := by
  classical
  obtain ⟨w, hw⟩ := hit_all dense room
  let a : Fin k := ⟨0, by omega⟩
  let z : Fin k := ⟨1, by omega⟩
  let p (v : Fin k) := if v = a then z else a
  have hp (v) : v ≠ p v := by
    by_cases h : v = a
    · simp [p, h, a, z, Fin.ext_iff]
    · simp [p, h]
  let X := univ.image fun i => s((w i).1,(w i).2)
  let Y := univ.image fun v => s(v,p v)
  let H := fromEdgeSet (↑(X ∪ Y) : Set (Sym2 (Fin k)))
  letI : DecidableRel H.Adj := Classical.decRel _
  refine ⟨H, inferInstance, ?_, ?_, ?_⟩
  · intro v
    exact (H.degree_pos_iff_exists_adj v).mpr ⟨p v, (fromEdgeSet_adj _).mpr
      ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ v)), hp v⟩⟩
  · calc
      _ ≤ (↑(X ∪ Y) : Set (Sym2 (Fin k))).ncard := by
        unfold H
        rw [edgeSet_fromEdgeSet]
        exact Set.ncard_le_ncard Set.sdiff_subset
      _ = (X ∪ Y).card := Set.ncard_coe_finset _
      _ ≤ X.card + Y.card := card_union_le _ _
      _ ≤ m + k := Nat.add_le_add (by simpa using (card_image_le (s := univ)
          (f := fun i => s((w i).1,(w i).2)))) (by simpa using
          (card_image_le (s := univ) (f := fun v => s(v,p v))))
  · rintro ⟨f⟩
    obtain ⟨i, hi⟩ := hw f f.injective
    have e : H.Adj (w i).1 (w i).2 := (fromEdgeSet_adj _).mpr
      ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ i)),
       fun he => hi.ne (congrArg (fun x => f x) he)⟩
    exact (f.toHom.map_rel' e).2 hi

/-- A sufficient condition for disproof. There is no assumption on a
clique Ramsey number, only a finite density test at one order per scale. -/
theorem density_disproof (F : SimpleGraph U)
    (h : ∀ c : ℕ, 0 < c → ∃ N k m b : ℕ, ∃ G : SimpleGraph (Fin N),
      ¬F.IsContained G ∧ 2 ≤ k ∧ c * (m+k) ≤ N ∧
      (∀ f : Fin k → Fin N, Function.Injective f → (safe G f).card ≤ b) ∧
      N^k * b^m < (k*k)^m) : ¬IsRamseySizeLinear F := by
  intro hl
  obtain ⟨c,hc,li⟩ := (linear_iff F).mp hl
  obtain ⟨N,k,m,b,G,free,hk,sz,den,room⟩ := h c hc
  obtain ⟨H,i,pos,edges,miss⟩ := sparse_target (m := m) hk den (by simpa using room)
  have hr := (threshold F H).mpr
    (fun C => or_iff_not_imp_left.mpr (li k H pos C))
  have le : graphRamsey F H ≤ N := hr.trans ((Nat.mul_le_mul_left c edges).trans sz)
  exact miss (((threshold F H).mp le G).resolve_left free)

end Ramsey567

/-! ## Affine slices of a twisted cone -/

namespace Ramsey567.Cone
open Polynomial Finset Module
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

private noncomputable def quartic (a b c d e : K) : K[X] :=
  C a * X^0 + C b * X^1 + C c * X^2 + C d * X^3 + C e * X^4

private theorem deg4 (a b c d e : K) : (quartic a b c d e).natDegree ≤ 4 := by
  unfold quartic
  repeat' first | apply (natDegree_add_le _ _).trans; apply max_le
                | exact (natDegree_C_mul_X_pow_le _ _).trans (by decide)

private theorem few_roots [Fintype K] [DecidableEq K] {p : K[X]} (hp : p.natDegree ≤ 4)
    (hn : p ≠ 0) : (univ.filter fun t => p.eval t = 0).card ≤ 4 := by
  have sub : (univ.filter fun t => p.eval t = 0) ⊆ p.roots.toFinset :=
    fun t ht => Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (mem_filter.mp ht).2)
  exact (card_le_card sub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hp))

/-- The diagonal of a bilinear form along a quadratic curve. -/
private noncomputable def along (P : LinearMap.BilinForm K E) (x y z : E) :=
  quartic (P x x) (P x y + P y x) (P y y + P x z + P z x)
    (P y z + P z y) (P z z)

private lemma eval_along (P : LinearMap.BilinForm K E) (x y z : E) (t : K) :
    (along P x y z).eval t =
    P (x + t • y + t^2 • z) (x + t • y + t^2 • z) := by
  simp only [along, quartic, eval_add, eval_mul, eval_C, eval_pow, eval_X, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma all_zero [Fintype K] (hq : 4 < Fintype.card K)
    (P : LinearMap.BilinForm K E) (x y z : E)
    (hz : ∀ t : K, P (x+t • y+t^2 • z) (x+t • y+t^2 • z) = 0) :
    P x x = 0 ∧ P x y + P y x = 0 ∧ P y y + P x z + P z x = 0 ∧
      P y z + P z y = 0 ∧ P z z = 0 := by
  classical
  have hp : along P x y z = 0 := by
    exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := id) Function.injective_id (fun t => (eval_along P x y z t).trans (hz t))
      ((deg4 _ _ _ _ _).trans_lt hq)
  have hc (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) hp
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [along, quartic, coeff_C_mul_X_pow, -map_add] using hc 0
  · simpa [along, quartic, coeff_C_mul_X_pow, -map_add] using hc 1
  · simpa [along, quartic, coeff_C_mul_X_pow, -map_add] using hc 2
  · simpa [along, quartic, coeff_C_mul_X_pow, -map_add] using hc 3
  · simpa [along, quartic, coeff_C_mul_X_pow, -map_add] using hc 4

end Ramsey567.Cone

namespace Ramsey567.Cone
open Polynomial Finset Module
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

def chart (u v a b : E) (d x y : K) := u + (x • a + y • b) + (x^2 - d*y^2) • v

/-- A quadratic equation on an elliptic cone that vanishes throughout the
affine chart is necessarily proportional to the defining equation. -/
theorem determine [Fintype K] (hq : 4 < Fintype.card K)
    (u v a b : E) (d : K) (aniso : ∀ x y, x^2 - d*y^2 = 0 → x = 0 ∧ y = 0)
    (P : LinearMap.BilinForm K E)
    (hz : ∀ x y, P (chart u v a b d x y) (chart u v a b d x y) = 0) :
    ∀ r s x y : K, let w := r • u + (x • a + y • b) + s • v
                   P w w = (P u v + P v u) * (r*s - (x^2 - d*y^2)) := by
  have line (x y : K) := all_zero hq P u (x • a + y • b) ((x^2 - d*y^2) • v)
    (fun t => by
      have ex : chart u v a b d (t*x) (t*y) =
          u + t • (x • a + y • b) + t^2 • (x^2 - d*y^2) • v := by
        unfold chart
        rw [smul_add, smul_smul, smul_smul, smul_smul]
        congr 2
        ring
      rw [← ex]
      exact hz _ _)
  have hv : P v v = 0 := by simpa using (line 1 0).2.2.2.2
  intro r s x y
  let w := x • a + y • b
  let n := x^2 - d*y^2
  obtain ⟨hu,hw,hh,ht,_⟩ := line x y
  change P u w + P w u = 0 at hw
  change P w w + P u (n • v) + P (n • v) u = 0 at hh
  change P w (n • v) + P (n • v) w = 0 at ht
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hh ht
  have hvw : P w v + P v w = 0 := by
    by_cases hn : n = 0
    · obtain ⟨h1,h2⟩ := aniso x y hn
      simp [w,h1,h2]
    · rw [← mul_add] at ht
      exact (mul_eq_zero.mp ht).resolve_left hn
  change P (r • u + w + s • v) (r • u + w + s • v) = (P u v + P v u) * (r*s - n)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hu, hv]
  rw [eq_neg_of_add_eq_zero_left hw, eq_neg_of_add_eq_zero_left hvw,
    show P w w = -(n * P u v) - n * P v u from by
      rw [add_assoc] at hh; rw [eq_neg_of_add_eq_zero_left hh]; ring]
  ring

open Classical in
theorem exceptional [Fintype K] (u v a b : E) (d : K) (P : LinearMap.BilinForm K E)
    {r s : K} (h : P (chart u v a b d r s) (chart u v a b d r s) ≠ 0) :
    (univ.filter fun p : K × K => P (chart u v a b d p.1 p.2)
      (chart u v a b d p.1 p.2) = 0).card ≤ 8*Fintype.card K := by
  let bad (x y) := P (chart u v a b d x y) (chart u v a b d x y) = 0
  let S := univ.filter (bad r)
  have vert (y) : chart u v a b d r y =
      (u + r • a + r^2 • v) + y • b + y^2 • ((-d) • v) := by
    unfold chart
    rw [smul_smul, mul_comm (y^2), neg_mul, neg_smul, sub_smul]
    abel
  have horiz (y x) : chart u v a b d x y =
      (u + y • b - (d*y^2) • v) + x • a + x^2 • v := by
    unfold chart
    rw [sub_smul]
    abel
  have small : S.card ≤ 4 := by
    let p := along P (u + r • a + r^2 • v) b ((-d) • v)
    have he (y) : bad r y ↔ p.eval y = 0 := by unfold bad p; rw [eval_along, vert]
    have hn : p ≠ 0 := fun e => h ((he s).mpr (by simp [e]))
    unfold S
    simp_rw [he]
    exact few_roots (deg4 _ _ _ _ _) hn
  let row (y) := (univ.filter fun x => bad x y).image (fun x => (x,y))
  have per (y : K) : (row y).card ≤ 4 + if y ∈ S then Fintype.card K else 0 := by
    by_cases hy : y ∈ S
    · rw [ite_eq_left hy]
      exact card_image_le.trans ((card_le_univ _).trans (Nat.le_add_left _ _))
    rw [ite_eq_right hy, add_zero]
    let p := along P (u + y • b - (d*y^2) • v) a v
    have he (x) : bad x y ↔ p.eval x = 0 := by unfold bad p; rw [eval_along, horiz]
    have hn : p ≠ 0 := fun e => hy (mem_filter.mpr ⟨mem_univ _, (he r).mpr (by simp [e])⟩)
    apply card_image_le.trans
    simp_rw [he]
    exact few_roots (deg4 _ _ _ _ _) hn
  have sub : (univ.filter fun p : K × K => bad p.1 p.2) ⊆ univ.biUnion row := by
    rintro ⟨x,y⟩ hp
    exact mem_biUnion.mpr ⟨y, mem_univ _, mem_image.mpr
      ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := univ) (fun y _ => per y)).trans
  rw [sum_add_distrib, ← sum_filter]
  simp only [sum_const, smul_eq_mul, card_univ, filter_mem_eq_inter, univ_inter]
  have hs := Nat.mul_le_mul_right (Fintype.card K) small
  omega

end Ramsey567.Cone

namespace Ramsey567.Cone
open Finset Module
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

/-- A rank one change cannot turn T into a square root of any scalar
if the original square has no eigenvalue in the ground field. -/
theorem rank_one [FiniteDimensional K E] (hd : 2 < finrank K E) (T R : E →ₗ[K] E)
    (L : E →ₗ[K] K) (hr : ∀ x, L x = 0 → R x = T x)
    (ht : ∀ x, x ≠ 0 → ∀ c : K, T (T x) ≠ c • x) (c : K) :
    ¬∀ x, R (R x) = c • x := by
  intro h
  let f := L.prod (L.comp T)
  have hn := LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simp [finrank_prod, hd])
  obtain ⟨x, hx, ne⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hn)
  have hh : (L x, L (T x)) = (0,0) := hx
  have h1 := congrArg Prod.fst hh
  have h2 := congrArg Prod.snd hh
  have he := h x
  rw [hr x h1, hr (T x) h2] at he
  exact ht x ne c he

theorem polar_rigid (Q : LinearMap.BilinForm K E) (R : E →ₗ[K] E) (c : K)
    (sym : ∀ x y, Q x y = Q y x) (sep : ∀ x, (∀ y, Q x y = 0) → x = 0)
    (adj : ∀ x y, Q (R x) y = Q x (R y)) (odd : (2 : K) ≠ 0)
    (eq : ∀ x, Q (R x) (R x) = c * Q x x) : ∀ x, R (R x) = c • x := by
  intro x
  apply sub_eq_zero.mp
  apply sep
  intro y
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, adj]
  have h := eq (x+y)
  simp only [map_add, LinearMap.add_apply, eq x, eq y, sym (R y) (R x), sym y x] at h
  apply mul_left_cancel₀ odd
  rw [mul_zero]
  linear_combination h

end Ramsey567.Cone

namespace Ramsey567.Cone
open Finset Module
variable {K E : Type} [Field K] [Fintype K] [AddCommGroup E] [Module K E]

open Classical in
/-- At most eight field orders of affine directions have a tangent (or zero)
row after a self-adjoint rank-one perturbation. -/
theorem twisted_exceptional [FiniteDimensional K E]
    (hd : 2 < finrank K E) (hq : 4 < Fintype.card K) (odd : (2 : K) ≠ 0)
    (u v a b : E) (d : K) (aniso : ∀ x y, x^2 - d*y^2 = 0 → x = 0 ∧ y = 0)
    (Q P : LinearMap.BilinForm K E) (T R : E →ₗ[K] E) (L : E →ₗ[K] K)
    (basis : ∀ z : E, ∃ r s x y : K, z = r • u + (x • a + y • b) + s • v)
    (form : ∀ r s x y : K, let w := r • u + (x • a + y • b) + s • v
                           Q w w = r*s - (x^2 - d*y^2))
    (sym : ∀ x y, Q x y = Q y x) (sep : ∀ x, (∀ y, Q x y = 0) → x = 0)
    (adj : ∀ x y, Q (R x) y = Q x (R y)) (pull : ∀ x, P x x = Q (R x) (R x))
    (hr : ∀ x, L x = 0 → R x = T x)
    (ht : ∀ x, x ≠ 0 → ∀ c : K, T (T x) ≠ c • x) :
    (univ.filter fun p : K × K => P (chart u v a b d p.1 p.2)
      (chart u v a b d p.1 p.2) = 0).card ≤ 8*Fintype.card K := by
  by_cases hz : ∀ x y, P (chart u v a b d x y) (chart u v a b d x y) = 0
  · have same := determine hq u v a b d aniso P hz
    exfalso
    apply rank_one hd T R L hr ht (P u v + P v u)
    apply polar_rigid Q R _ sym sep adj odd
    intro w
    obtain ⟨r,s,x,y,rfl⟩ := basis w
    rw [← pull]
    have h := form r s x y
    dsimp only at h
    rw [h]
    exact same r s x y
  · push Not at hz
    obtain ⟨r,s,hn⟩ := hz
    exact exceptional u v a b d P hn

end Ramsey567.Cone

/-! ## Pairing columns in the orthogonal plane -/

namespace Ramsey567.Strip
open Finset SimpleGraph

/-- Two columns related by doubling about a point. The admissible heights
in the first column can be an arbitrary set of density about one half.
At least a twentieth of the field supplies a point in the required strip,
using the first column or its partner. -/
theorem paired_window (q : ℕ) (hq : 200 ≤ q) (l : ℕ) (hl : l = q/10)
    (A : Finset ℕ) (ha : A ⊆ range q) (hm : q/2 ≤ A.card + 3)
    (p : ℕ → ℕ) (hp : (range q).image p = range q)
    (step : ∀ s ∈ Ico l (5*l), p (s+2*l) = p s + 4*l ∨ p (s+2*l) + q = p s + 4*l) :
    q/20 ≤ (A.filter fun s => s ∈ Ico l (5*l) ∨ p s ∈ Ico l (5*l)).card := by
  let I := Ico l (5*l)
  let J := (range q).filter fun s => p s ∈ I
  have ir : I ⊆ range q := by
    intro x h
    obtain ⟨_, hx⟩ := mem_Ico.mp h
    exact mem_range.mpr (by omega)
  have jr : J ⊆ range q := filter_subset _ _
  have ic : I.card = 4*l := by simp only [I, Nat.card_Ico]; omega
  have jc : 4*l ≤ J.card := by
    have sub : I ⊆ J.image p := by
      intro y hy
      have hy' := ir hy
      rw [← hp] at hy'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx,hy⟩, rfl⟩
    exact ic ▸ (card_le_card sub).trans card_image_le
  let f (s : ℕ) := if s < 3*l then s else s-2*l
  have bad (s : ℕ) (hs : s ∈ I ∩ J) (ht : s+2*l ∈ I ∩ J) : False := by
    have h := step s (mem_inter.mp hs).1
    have h1 := mem_Ico.mp (mem_filter.mp (mem_inter.mp hs).2).2
    have h2 := mem_Ico.mp (mem_filter.mp (mem_inter.mp ht).2).2
    omega
  have small : (I ∩ J).card ≤ 2*l := by
    have hf : Set.InjOn f (↑(I ∩ J) : Set ℕ) := by
      intro s hs t ht he
      have h1 := mem_Ico.mp (mem_inter.mp hs).1
      have h2 := mem_Ico.mp (mem_inter.mp ht).1
      have h3 : s+2*l ≠ t := fun h => bad s hs (h.symm ▸ ht)
      have h4 : t+2*l ≠ s := fun h => bad t ht (h.symm ▸ hs)
      unfold f at he
      split_ifs at he <;> omega
    have hs : (I ∩ J).image f ⊆ Ico l (3*l) := by
      intro x hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      have h := mem_Ico.mp (mem_inter.mp hs).1
      apply mem_Ico.mpr
      unfold f
      split <;> omega
    rw [← card_image_of_injOn hf]
    exact (card_le_card hs).trans (by rw [Nat.card_Ico]; omega)
  have hc := card_union_add_card_inter I J
  have hd := card_union_add_card_inter A (I ∪ J)
  have hu := card_le_card (union_subset ha (union_subset ir jr))
  rw [card_range] at hu
  have hsub : A ∩ (I ∪ J) ⊆ A.filter fun s => s ∈ I ∨ p s ∈ I := by
    intro s hs
    obtain ⟨h1,h2⟩ := mem_inter.mp hs
    exact mem_filter.mpr ⟨h1,(mem_union.mp h2).imp_right fun (h : s ∈ J) => (mem_filter.mp h).2⟩
  exact le_trans (by omega : q/20 ≤ (A ∩ (I ∪ J)).card) (card_le_card hsub)

end Ramsey567.Strip

namespace Ramsey567.Strip
open Finset SimpleGraph

def eligible (q : ℕ) (p : ℕ → ℕ) (A : Finset ℕ) :=
  A.filter fun s => s ∈ Ico (q/10) (5*(q/10)) ∨ p s ∈ Ico (q/10) (5*(q/10))

def col (q i s : ℕ) : ℕ :=
  if s ∈ Ico (q/10) (5*(q/10)) then 2*i+1 else 4*i+2

def row (q : ℕ) (p : ℕ → ℕ) (s : ℕ) : ℕ :=
  if s ∈ Ico (q/10) (5*(q/10)) then s else p s

lemma row_ok {q s : ℕ} {p : ℕ → ℕ} {A : Finset ℕ} (h : s ∈ eligible q p A) :
    row q p s ∈ Ico (q/10) (5*(q/10)) := by
  have hh := (mem_filter.mp h).2
  unfold row
  split <;> tauto

/-- An abstract coordinate certificate. In the application, the p in
the data is s ↦ 2s−h modulo q and each block uses columns 2i+1 and 4i+2.
All coordinates are represented as naturals. -/
structure Plane {V : Type} (G : SimpleGraph V) (q r : ℕ) where
  p : ℕ → ℕ
  A : Fin r → Finset ℕ
  v : Fin r → ℕ → V
  onto : (range q).image p = range q
  step : ∀ s ∈ Ico (q/10) (5*(q/10)),
    p (s+2*(q/10)) = p s + 4*(q/10) ∨ p (s+2*(q/10)) + q = p s + 4*(q/10)
  sub : ∀ i, A i ⊆ range q
  size : ∀ i, q/2 ≤ (A i).card + 3
  inj : ∀ i s, s ∈ eligible q p (A i) → ∀ j t, t ∈ eligible q p (A j) →
    v i s = v j t → i = j ∧ s = t
  incidence : ∀ i s, s ∈ eligible q p (A i) → ∀ j t, t ∈ eligible q p (A j) →
    G.Adj (v i s) (v j t) →
    (row q p s + row q p t) % q = (col q i.val s * col q j.val t) % q

variable {V : Type} {G : SimpleGraph V} {q r : ℕ}

theorem rank_pack (P : Plane G q r) (hq : 200 ≤ q)
    {n : ℕ} (H : SimpleGraph (Fin n)) (hn : n ≤ r * (q/20))
    (small : ∀ i j, H.Adj i j → 160 * (i.val / (q/20) + 1) * (j.val / (q/20) + 1) < q) :
    H.IsContained Gᶜ := by
  classical
  let b := q/20
  have hb : 0 < b := by unfold b; omega
  have many (i : Fin r) : b ≤ (eligible q P.p (P.A i)).card :=
    paired_window q hq _ rfl _ (P.sub i) (P.size i) P.p P.onto P.step
  have emb (i : Fin r) : Nonempty (Fin b ↪ ↥(eligible q P.p (P.A i))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using many i)
  let e (i : Fin r) := Classical.choice (emb i)
  let a (i : Fin n) : Fin r := ⟨i.val / b, (Nat.div_lt_iff_lt_mul hb).mpr (i.isLt.trans_le hn)⟩
  let z (i : Fin n) : Fin b := ⟨i.val % b, Nat.mod_lt _ hb⟩
  let s (i : Fin n) := (e (a i) (z i)).val
  have he (i) : s i ∈ eligible q P.p (P.A (a i)) := (e _ _).property
  let f (i : Fin n) := P.v (a i) (s i)
  have hi : Function.Injective f := by
    intro i j h
    obtain ⟨h1,h2⟩ := P.inj _ _ (he i) _ _ (he j) h
    unfold s at h2
    rw [h1] at h2
    have hz := congrArg Fin.val ((e (a j)).injective (Subtype.ext h2))
    have ha := congrArg Fin.val h1
    change i.val % b = j.val % b at hz
    change i.val / b = j.val / b at ha
    apply Fin.ext
    calc
      i.val = i.val % b + b * (i.val / b) := (Nat.mod_add_div _ _).symm
      _ = j.val := by rw [hz, ha, Nat.mod_add_div]
  refine ⟨⟨⟨f, fun {i j} h => ⟨hi.ne h.ne, fun bad => ?_⟩⟩, hi⟩⟩
  have hh := P.incidence _ _ (he i) _ _ (he j) bad
  have h1 := mem_Ico.mp (row_ok (he i))
  have h2 := mem_Ico.mp (row_ok (he j))
  have hc (i : Fin n) : col q (a i).val (s i) ≤ 4*((a i).val+1) := by
    unfold col
    split <;> omega
  have hu : 10*(col q (a i).val (s i) * col q (a j).val (s j)) < q := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Nat.mul_le_mul (hc i) (hc j)))
    rw [show 10 * (4*((a i).val+1) * (4*((a j).val+1))) =
      160 * ((a i).val+1) * ((a j).val+1) by ring]
    exact small i j h
  rw [Nat.mod_eq_of_lt (by omega : row q P.p (s i) + row q P.p (s j) < q),
    Nat.mod_eq_of_lt (by omega : col q (a i).val (s i) * col q (a j).val (s j) < q)] at hh
  omega

end Ramsey567.Strip

/-! ## Rectangles at different scales and arbitrary targets -/

namespace Ramsey567.Scales
open SimpleGraph Finset
variable {W V : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]

def level (H : SimpleGraph W) [DecidableRel H.Adj] (x : W) : ℕ := Nat.log 2 (H.degree x)

def pop (H : SimpleGraph W) [DecidableRel H.Adj] (j : ℕ) : ℕ :=
  (univ.filter fun x => j ≤ level H x).card

lemma pop_mono {i j : ℕ} (h : i ≤ j) : pop H j ≤ pop H i :=
  card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hx).2⟩)

private lemma geo (t : ℕ) : (∑ j ∈ range t, 2^j : ℕ) + 1 = 2^t := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, pow_succ]; omega

/-- Charging the cost of all cutoffs to the sum of degrees, without a logarithm. -/
theorem budget (h : ∀ x, 0 < H.degree x) (t : ℕ) :
    ∑ j ∈ range t, pop H j * 2^(j+1) ≤ 8 * H.edgeSet.ncard := by
  have one (x : W) : ∑ j ∈ range t, (if j ≤ level H x then 2^(j+1) else 0 : ℕ)
      ≤ 4 * H.degree x := by
    have sub : (range t).filter (fun j => j ≤ level H x) ⊆ range (level H x + 1) :=
      fun j hj => mem_range.mpr (Nat.lt_succ.mpr (mem_filter.mp hj).2)
    rw [← sum_filter]
    refine le_trans (sum_le_sum_of_subset sub) ?_
    simp only [pow_succ, ← sum_mul]
    have g := geo (level H x + 1)
    rw [pow_succ] at g
    have hi : 2^level H x ≤ H.degree x := Nat.pow_log_le_self _ (h x).ne'
    omega
  calc
    _ = ∑ j ∈ range t, ∑ x, (if j ≤ level H x then 2^(j+1) else 0 : ℕ) := by
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      rfl
    _ = ∑ x, ∑ j ∈ range t, (if j ≤ level H x then 2^(j+1) else 0 : ℕ) := sum_comm
    _ ≤ ∑ x, 4 * H.degree x := sum_le_sum fun x _ => one x
    _ = _ := by rw [← mul_sum, degree_mass]; ring

variable {G : SimpleGraph V} [DecidableRel G.Adj]

def nbr (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  S.filter (G.Adj x)

def cross (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (nbr G B x).card

/-- S need not be nested. Cross counts are ordered, including when i = j. -/
def Sparse (G : SimpleGraph V) [DecidableRel G.Adj] (n P : ℕ) (S : ℕ → Finset V) : Prop :=
  (∀ i, 0 < i → i ≤ n → 4*i ≤ (S i).card) ∧
  ∀ i j, 0 < i → i ≤ j → j ≤ n → P * cross G (S i) (S j) ≤ i*j*j

variable {P n : ℕ} {S : ℕ → Finset V}

def bad (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (d k : ℕ) :=
  A.filter fun x => k < (nbr G B x).card * d

lemma few (hs : Sparse G n P S) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ n) (d : ℕ) :
    P * (bad G (S i) (S j) d j).card ≤ i * (j*d) := by
  let T := bad G (S i) (S j) d j
  have hm : T.card * j ≤ cross G (S i) (S j) * d := by
    unfold cross
    rw [sum_mul]
    calc
      _ = ∑ _x ∈ T, j := by simp
      _ ≤ ∑ x ∈ T, (nbr G (S j) x).card * d :=
        sum_le_sum fun x hx => (mem_filter.mp hx).2.le
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  apply le_of_mul_le_mul_right _ (hi.trans_le hij)
  calc
    _ = P * (T.card*j) := Nat.mul_assoc _ _ _
    _ ≤ P * (cross G (S i) (S j) * d) := Nat.mul_le_mul_left _ hm
    _ = P * cross G (S i) (S j) * d := (Nat.mul_assoc _ _ _).symm
    _ ≤ i*j*j*d := Nat.mul_le_mul_right d (hs.2 i j hi hij hj)
    _ = i * (j*d) * j := by ring

def allowed (H : SimpleGraph W) [DecidableRel H.Adj] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : ℕ → Finset V) (x : W) (v : V) :=
  v ∈ S (pop H (level H x)) ∧ ∀ j ≤ level H x,
    (nbr G (S (pop H j)) v).card * 2^(j+1) ≤ pop H j

theorem plenty (hs : Sparse G (Fintype.card W) P S) (hp : 0 < P)
    (h : ∀ x, 0 < H.degree x) (hm : 8 * H.edgeSet.ncard ≤ P) (x : W) :
    ∃ U : Finset V, 3 * pop H (level H x) ≤ U.card ∧ ∀ v ∈ U, allowed H G S x v := by
  classical
  let i := pop H (level H x)
  have hi : 0 < i := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
  let T (j : ℕ) := bad G (S i) (S (pop H j)) (2^(j+1)) (pop H j)
  let J := range (level H x + 1)
  have bound : (J.biUnion T).card ≤ i := by
    apply le_of_mul_le_mul_left _ hp
    calc
      _ ≤ P * ∑ j ∈ J, (T j).card := Nat.mul_le_mul_left P card_biUnion_le
      _ = ∑ j ∈ J, P * (T j).card := mul_sum _ _ _
      _ ≤ ∑ j ∈ J, i * (pop H j * 2^(j+1)) :=
        sum_le_sum fun j hj => few hs hi (pop_mono (Nat.le_of_lt_succ (mem_range.mp hj)))
          (card_le_univ _) _
      _ = i * ∑ j ∈ J, pop H j * 2^(j+1) := (mul_sum _ _ _).symm
      _ ≤ i * P := Nat.mul_le_mul_left i ((budget h _).trans hm)
      _ = P * i := Nat.mul_comm _ _
  refine ⟨S i \ J.biUnion T, ?_, ?_⟩
  · have hh := hs.1 i hi (card_le_univ _)
    have sub : J.biUnion T ⊆ S i := by
      intro v hv
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp hj).1
    rw [card_sdiff_of_subset sub]
    change 3 * i ≤ _
    omega
  · intro v hv
    obtain ⟨hv, hv'⟩ := mem_sdiff.mp hv
    refine ⟨hv, fun j hj => le_of_not_gt fun hbad => hv' ?_⟩
    exact mem_biUnion.mpr ⟨j, mem_range.mpr (Nat.lt_succ.mpr hj), mem_filter.mpr ⟨hv,hbad⟩⟩

end Ramsey567.Scales

namespace Ramsey567.Scales
open SimpleGraph Finset
variable {W V : Type} [Fintype W] [Fintype V] [Nonempty V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ℕ} {S : ℕ → Finset V}

/-- One sparse collection suffices for every target in the budget. -/
theorem multiscale_pack (hs : Sparse G (Fintype.card W) P S) (hp : 0 < P)
    (h : ∀ x, 0 < H.degree x) (hm : 8 * H.edgeSet.ncard ≤ P) :
    H.IsContained Gᶜ := by
  classical
  let R (s : Finset W) := ∃ f : W → V, Set.InjOn f s ∧
    (∀ x ∈ s, allowed H G S x (f x)) ∧ ∀ x ∈ s, ∀ y ∈ s, H.Adj x y → ¬G.Adj (f x) (f y)
  by_contra fail
  let B := univ.filter (fun t : Finset W => ¬R t)
  have nofull : ¬R univ := by
    rintro ⟨f,hi,_,hf⟩
    exact fail (fits_top.mp ⟨f, hi, hf⟩)
  obtain ⟨s, hs', hmin⟩ := exists_min_image B Finset.card
    ⟨univ, mem_filter.mpr ⟨mem_univ _, nofull⟩⟩
  have no := (mem_filter.mp hs').2
  have ne : s.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at no
    exact no ⟨fun _ => Classical.arbitrary V, by simp, by simp, by simp⟩
  obtain ⟨x,hx,lo⟩ := exists_min_image s (level H) ne
  let t := s.erase x
  have ht : R t := by
    by_contra hn
    exact (card_erase_lt_of_mem hx).not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _, hn⟩))
  obtain ⟨f,hi,ha,hf⟩ := ht
  let j := level H x
  let k := pop H j
  have ks : s.card ≤ k := card_le_card (fun y hy => mem_filter.mpr ⟨mem_univ _, lo _ hy⟩)
  have kt : t.card < k := (card_erase_lt_of_mem hx).trans_le ks
  have hxt : x ∉ t := notMem_erase _ _
  let Y := H.neighborFinset x ∩ t
  let D (y : W) := nbr G (S k) (f y)
  have yb : Y.card ≤ 2^(j+1) :=
    (card_le_card (inter_subset_left)).trans (show H.degree x ≤ _ from
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (H.degree x)).le)
  have ub : (Y.biUnion D).card ≤ k := by
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(j+1) by positivity)
    calc
      _ ≤ (∑ y ∈ Y, (D y).card) * 2^(j+1) := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ y ∈ Y, (D y).card * 2^(j+1) := sum_mul _ _ _
      _ ≤ ∑ _y ∈ Y, k := by
        refine sum_le_sum fun y hy => ?_
        have hyt := (mem_inter.mp hy).2
        exact (ha y hyt).2 j (lo y (mem_of_mem_erase hyt))
      _ = Y.card * k := by simp
      _ ≤ 2^(j+1) * k := Nat.mul_le_mul_right k yb
      _ = k * 2^(j+1) := Nat.mul_comm _ _
  obtain ⟨U,hu,hgood⟩ := plenty hs hp h hm x
  change 3*k ≤ U.card at hu
  obtain ⟨z,hz,hfree⟩ := exists_mem_notMem_of_card_lt_card
    (show (t.image f ∪ Y.biUnion D).card < U.card from
      lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add card_image_le ub)) (by omega))
  have zn (y : W) (hy : y ∈ t) : z ≠ f y := fun he =>
    hfree (mem_union_left _ (mem_image.mpr ⟨y,hy,he.symm⟩))
  have za (y : W) (hy : y ∈ t) (hxy : H.Adj x y) : ¬G.Adj z (f y) := fun he =>
    hfree (mem_union_right _ (mem_biUnion.mpr ⟨y, mem_inter.mpr
      ⟨(H.mem_neighborFinset x y).mpr hxy,hy⟩,
      mem_filter.mpr ⟨(hgood z hz).1, he.symm⟩⟩))
  let g (y : W) := if y = x then z else f y
  have gx : g x = z := ite_eq_left rfl
  have gy (y) (hy : y ∈ t) : g y = f y := ite_eq_right (by rintro rfl; contradiction)
  have ex : insert x t = s := insert_erase hx
  apply no
  rw [← ex]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro u hu v hv he
    rcases mem_insert.mp hu with eu|hu1 <;> rcases mem_insert.mp hv with ev|hv1
    · exact eu.trans ev.symm
    · subst u
      rw [gx, gy _ hv1] at he
      exact (zn _ hv1 he).elim
    · subst v
      rw [gy _ hu1, gx] at he
      exact (zn _ hu1 he.symm).elim
    · rw [gy _ hu1, gy _ hv1] at he
      exact hi hu1 hv1 he
  · intro u hu
    rcases mem_insert.mp hu with eu|hu1
    · rw [eu,gx]
      exact hgood z hz
    · rw [gy _ hu1]
      exact ha _ hu1
  · intro u hu v hv huv
    rcases mem_insert.mp hu with eu|hu1 <;> rcases mem_insert.mp hv with ev|hv1
    · exact (huv.ne (eu.trans ev.symm)).elim
    · subst u
      rw [gx, gy _ hv1]
      exact za _ hv1 huv
    · subst v
      rw [gy _ hu1, gx]
      exact fun he => za _ hu1 huv.symm he.symm
    · rw [gy _ hu1, gy _ hv1]
      exact hf _ hu1 _ hv1 huv

end Ramsey567.Scales

namespace Ramsey567.Scales
open SimpleGraph Finset

private lemma first_two (a d n : ℕ) :
    a^(n+1) + (n+1)*d*a^n ≤ (a+d)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (a^(n+1) + (n+1)*d*a^n)*a + a^(n+1)*d := by ring
      _ ≤ (a+d)^(n+1)*a + (a+d)^(n+1)*d :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by ring

private lemma amplify (a d k u : ℕ) (hk : 0 < k) (h : a+d ≤ k*d) :
    2^u * a^(k*u) ≤ (a+d)^(k*u) := by
  rw [pow_mul, pow_mul, ← mul_pow]
  apply Nat.pow_le_pow_left
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have ha : a ≤ (n+1)*d := (Nat.le_add_right a d).trans h
  calc
    _ = a^(n+1) + a*a^n := by rw [Nat.succ_eq_add_one]; ring
    _ ≤ a^(n+1) + (n+1)*d*a^n := Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ ha)
    _ ≤ _ := first_two _ _ _

/-- A word avoids no large forbidden subset from a prescribed list of <2^u.
This is the counting step used with a different alphabet at each scale. -/
theorem probes {α R : Type} [Fintype α] [Nonempty α] [Fintype R]
    (red : R → Finset α) {k u : ℕ} (hk : 0 < k) (hr : Fintype.card R < 2^u) :
    ∃ w : Fin (k*u) → α, ∀ r, (∀ i, w i ∉ red r) → k * (red r).card < Fintype.card α := by
  classical
  let I := univ.filter (fun r => Fintype.card α ≤ k * (red r).card)
  let bad (r) := univ.filter (fun w : Fin (k*u) → α => ∀ i, w i ∉ red r)
  have size (r) (h : r ∈ I) : 2^u * (bad r).card ≤ Fintype.card α ^ (k*u) := by
    let A := univ \ red r
    let enc : ↥(bad r) → (Fin (k*u) → ↥A) :=
      fun w i => ⟨w.val i, mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp w.property).2 i⟩⟩
    have inj : Function.Injective enc := by
      intro w z e
      exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
    have hc := Fintype.card_le_of_injective enc inj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hc
    have eq : A.card + (red r).card = Fintype.card α := by
      unfold A
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Nat.sub_add_cancel (card_le_univ _)]
    refine (Nat.mul_le_mul_left _ hc).trans ?_
    have he := amplify A.card (red r).card k u hk (eq.trans_le (mem_filter.mp h).2)
    rwa [eq] at he
  have few : (I.biUnion bad).card < (univ : Finset (Fin (k*u) → α)).card := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℕ)^u by omega)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    calc
      _ ≤ 2^u * ∑ r ∈ I, (bad r).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ r ∈ I, 2^u * (bad r).card := mul_sum _ _ _
      _ ≤ ∑ _r ∈ I, Fintype.card α ^ (k*u) := sum_le_sum size
      _ = I.card * Fintype.card α ^ (k*u) := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right ((card_le_univ I).trans_lt hr)
        (pow_pos Fintype.card_pos _)
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨w, fun r h => lt_of_not_ge fun hn => hw ?_⟩
  exact mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_univ _,hn⟩, mem_filter.mpr ⟨mem_univ _,h⟩⟩

end Ramsey567.Scales

namespace Ramsey567.Scales
open SimpleGraph Finset
variable {U V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- A fixed list of ordered tests detects too many edges between the images
of A and B. Only the two restrictions of the map matter. -/
theorem rectangles (A B : Finset U) (ha : A.Nonempty) (hb : B.Nonempty)
    {k u : ℕ} (hk : 0 < k) (hu : Fintype.card V ^ (A.card + B.card) < 2^u) :
    ∃ X : Finset (U × U), X.card ≤ k*u ∧
      ∀ f : U → V, Function.Injective f → (∀ p ∈ X, ¬G.Adj (f p.1) (f p.2)) →
      k * cross G (A.image f) (B.image f) < A.card * B.card := by
  classical
  let R := (↥A → V) × (↥B → V)
  let red (r : R) := univ.filter (fun z : ↥A × ↥B => G.Adj (r.1 z.1) (r.2 z.2))
  have hr : Fintype.card R < 2^u := by
    simpa [R,Fintype.card_prod,Fintype.card_fun,pow_add] using hu
  letI : Nonempty ↥A := ha.to_subtype
  letI : Nonempty ↥B := hb.to_subtype
  obtain ⟨w, hw⟩ := probes red hk hr
  let X := univ.image fun i => ((w i).1.val, (w i).2.val)
  refine ⟨X, by simpa using (card_image_le (s := univ)
    (f := fun i => ((w i).1.val, (w i).2.val))), ?_⟩
  intro f hf no
  let r : R := (fun x => f x.val, fun y => f y.val)
  have miss (i) : w i ∉ red r := fun hi =>
    no _ (mem_image_of_mem _ (mem_univ i)) (mem_filter.mp hi).2
  have hh := hw r miss
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hh
  have eq : (red r).card = cross G (A.image f) (B.image f) := by
    unfold red cross
    rw [card_filter, Fintype.sum_prod_type, sum_image hf.injOn]
    change (∑ x ∈ A.attach, ∑ y ∈ B.attach,
      if G.Adj (f x.val) (f y.val) then 1 else 0) = _
    rw [← sum_attach A (fun x => (nbr G (B.image f) (f x)).card)]
    refine sum_congr rfl fun x _ => ?_
    unfold nbr
    rw [card_filter, sum_image hf.injOn]
    exact sum_attach B (fun y => if G.Adj (f x.val) (f y) then (1:ℕ) else 0)
  rwa [eq] at hh

end Ramsey567.Scales

namespace Ramsey567.Scales
open SimpleGraph Finset
variable {U V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
theorem dyadic_pair {T D i j : ℕ} (hN : Fintype.card V < 2^D)
    (hi : i ≤ T) (hj : j ≤ T) (A B : Finset U)
    (ha : A.card = 4*2^i) (hb : B.card = 4*2^j) :
    ∃ X : Finset (U × U), X.card ≤ 1024*2^T*D ∧
      ∀ f : U → V, Function.Injective f → (∀ p ∈ X, ¬G.Adj (f p.1) (f p.2)) → i ≤ j →
      8 * 2^T * cross G (A.image f) (B.image f) ≤ 2^i * 2^j * 2^j := by
  classical
  by_cases hij : i ≤ j
  · let k := 128 * 2^(T-j)
    let u := 8 * 2^j * D
    have mul : k * 2^j = 128 * 2^T := by
      unfold k
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    have hu : Fintype.card V ^ (A.card + B.card) < 2^u := by
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hij
      calc
        _ < (2^D)^(A.card+B.card) := Nat.pow_lt_pow_left hN (by rw [ha,hb]; positivity)
        _ = 2^((A.card+B.card)*D) := by rw [← pow_mul, mul_comm D]
        _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.mul_le_mul_right D (by rw [ha,hb]; omega))
    obtain ⟨X,hx,hf⟩ := rectangles G A B (card_pos.mp (by rw [ha]; positivity))
      (card_pos.mp (by rw [hb]; positivity)) (show 0 < k by unfold k; positivity) hu
    refine ⟨X, hx.trans ?_, fun f finj h _ => ?_⟩
    · unfold u
      rw [show k * (8*2^j*D) = 8*(k*2^j)*D by ring, mul]
      exact le_of_eq (by ring)
    · have h1 := Nat.mul_le_mul_right (2^j) (hf f finj h).le
      rw [ha,hb,mul_right_comm k, mul] at h1
      apply le_of_mul_le_mul_left _ (by decide : 0 < 16)
      convert h1 using 1 <;> ring
  · exact ⟨∅, by simp, fun _ _ _ h => (hij h).elim⟩

private lemma roundup (i : ℕ) (hi : 0 < i) : 2^Nat.clog 2 i ≤ 2*i := by
  by_cases h : 1 < i
  · have hh := Nat.clog_pos (by decide : 1 < 2) h
    have hl := Nat.pow_pred_clog_lt_self 2 h
    rw [Nat.pred_eq_sub_one] at hl
    conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ]
    rw [mul_comm 2 i]
    exact Nat.mul_le_mul_right 2 hl.le
  · have e : i = 1 := by omega
    simp [e]

theorem interpolate {T : ℕ} (A : Fin (T+1) → Finset V)
    (ha : ∀ i, (A i).card = 4*2^i.val)
    (hh : ∀ i j : Fin (T+1), i.val ≤ j.val →
      8 * 2^T * cross G (A i) (A j) ≤ 2^i.val * 2^j.val * 2^j.val) :
    ∃ S, Sparse G (2^T) (2^T) S := by
  let a (i) : Fin (T+1) := ⟨min T (Nat.clog 2 i), Nat.lt_succ.mpr (min_le_left _ _)⟩
  have ea (i : ℕ) (hi : i ≤ 2^T) : (a i).val = Nat.clog 2 i :=
    min_eq_right (Nat.clog_le_of_le_pow hi)
  refine ⟨fun i => A (a i), fun i _ hi => ?_, fun i j hp hij hj => ?_⟩
  · rw [ha, ea i hi]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  · have hi := hij.trans hj
    have h := hh (a i) (a j) (by rw [ea i hi, ea j hj]; exact Nat.clog_mono_right 2 hij)
    rw [ea i hi,ea j hj] at h
    have h1 := roundup i hp
    have h2 := roundup j (hp.trans_le hij)
    apply le_of_mul_le_mul_left _ (by decide : 0 < 8)
    rw [← mul_assoc]
    exact h.trans ((Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2).trans (le_of_eq (by ring)))

end Ramsey567.Scales

namespace Ramsey567.Scales
open SimpleGraph Finset
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At each dyadic size one test graph is enough. Its choice may depend on G.
Every complement embedding of this test supplies all the sparse rectangles
needed at that size and below. -/
theorem test_graph (T D : ℕ) (hN : Fintype.card V < 2^D) :
    ∃ (H : SimpleGraph (Fin (4*2^T))) (_ : DecidableRel H.Adj),
      (∀ v, 0 < H.degree v) ∧
      H.edgeSet.ncard ≤ (T+1)^2 * (1024*2^T*D) + 4*2^T ∧
      (H.IsContained Gᶜ → ∃ S, Sparse G (2^T) (2^T) S) := by
  classical
  let L := 4 * 2^T
  let I := Fin (T+1)
  have size (i : I) : ∃ A : Finset (Fin L), A.card = 4*2^i.val := by
    have le : 4*2^i.val ≤ L :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ i.isLt))
    let g : Fin (4*2^i.val) → Fin L := Fin.castLE le
    have inj : Function.Injective g := fun _ _ he => Fin.ext (congrArg (fun x : Fin L => x.val) he)
    exact ⟨univ.image g, by rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]⟩
  choose A ha using size
  have pair (z : I × I) := dyadic_pair G hN (Nat.le_of_lt_succ z.1.isLt)
    (Nat.le_of_lt_succ z.2.isLt) _ _ (ha z.1) (ha z.2)
  choose X hx using pair
  let tests := univ.biUnion X
  have many : tests.card ≤ (T+1)^2 * (1024*2^T*D) := by
    refine card_biUnion_le.trans ((sum_le_sum (s := univ)
      (fun z _ => (hx z).1)).trans ?_)
    simp [I,pow_two]
  have hl : 2 ≤ L := by
    have hh : 0 < (2:ℕ)^T := by positivity
    unfold L
    omega
  let a : Fin L := ⟨0, by omega⟩
  let z : Fin L := ⟨1, by omega⟩
  let p (v : Fin L) := if v = a then z else a
  have hp (v) : v ≠ p v := by
    by_cases h : v = a
    · rw [h]
      change a ≠ if a = a then z else a
      rw [if_pos rfl]
      exact fun he => Nat.zero_ne_one (congrArg (fun x : Fin L => x.val) he)
    · unfold p; rw [if_neg h]; exact h
  let E := tests.image fun v => s(v.1,v.2)
  let Y := univ.image fun v => s(v,p v)
  let H := fromEdgeSet (↑(E ∪ Y) : Set (Sym2 (Fin L)))
  letI : DecidableRel H.Adj := Classical.decRel _
  refine ⟨H, inferInstance, ?_, ?_, ?_⟩
  · intro v
    exact (H.degree_pos_iff_exists_adj v).mpr ⟨p v, (fromEdgeSet_adj _).mpr
      ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ v)), hp v⟩⟩
  · calc
      _ ≤ (↑(E ∪ Y) : Set (Sym2 (Fin L))).ncard := by
        unfold H
        rw [edgeSet_fromEdgeSet]
        exact Set.ncard_le_ncard Set.sdiff_subset
      _ = (E ∪ Y).card := Set.ncard_coe_finset _
      _ ≤ E.card + Y.card := card_union_le _ _
      _ ≤ _ := Nat.add_le_add (card_image_le.trans many)
        (by simpa [L] using (card_image_le (s := univ) (f := fun v => s(v,p v))))
  · rintro ⟨f⟩
    have no (v) (hv : v ∈ tests) : ¬G.Adj (f v.1) (f v.2) := by
      intro h
      have e : H.Adj v.1 v.2 := (fromEdgeSet_adj _).mpr
        ⟨mem_union_left _ (mem_image_of_mem _ hv), fun he => h.ne (congrArg (fun x => f x) he)⟩
      exact (f.toHom.map_rel' e).2 h
    apply interpolate G (fun i => (A i).image f)
    · intro i
      rw [card_image_of_injective _ (show Function.Injective (fun x => f x) from f.injective),ha]
    · intro i j hij
      exact (hx (i,j)).2 f f.injective (fun v hv =>
        no v (mem_biUnion.mpr ⟨(i,j),mem_univ _,hv⟩)) hij

end Ramsey567.Scales

namespace Ramsey567.Scales
open SimpleGraph Finset
variable {U : Type} [Fintype U] (F : SimpleGraph U)

/-- A sufficient condition for either of the two positive statements. -/
theorem positive (c : ℕ) (hc : 0 < c)
    (h : ∀ m : ℕ, 0 < m → ∀ G : SimpleGraph (Fin (c*m)), ∀ [DecidableRel G.Adj],
      ¬F.IsContained G → ∃ S, Sparse G (2*m) (8*m) S) :
    IsRamseySizeLinear F := by
  classical
  refine (linear_iff F).mpr ⟨c, hc, fun n H i hd G free => ?_⟩
  have hn := order_le hd
  rw [Fintype.card_fin] at hn
  by_cases hm : 0 < H.edgeSet.ncard
  · haveI : Nonempty (Fin (c * H.edgeSet.ncard)) :=
      ⟨⟨0, Nat.mul_pos hc hm⟩⟩
    obtain ⟨S,hs⟩ := h _ hm G free
    have le : Fintype.card (Fin n) ≤ 2*H.edgeSet.ncard := by simpa
    exact multiscale_pack (G := G) (S := S) (P := 8*H.edgeSet.ncard)
      ⟨fun i hi hj => hs.1 i hi (hj.trans le), fun i j hi hij hj =>
        hs.2 i j hi hij (hj.trans le)⟩ (by positivity) hd le_rfl
  · have hz : n = 0 := by omega
    subst n
    exact ⟨⟨⟨Fin.elim0, fun {x} => Fin.elim0 x⟩, fun {x} => Fin.elim0 x⟩⟩

/-- Failure of the rectangle test at sufficiently large ratios gives a
negative answer. All parameters use integer arithmetic. -/
theorem negative
    (h : ∀ c : ℕ, 0 < c → ∃ N T D : ℕ, ∃ G : SimpleGraph (Fin N),
      ∃ _ : DecidableRel G.Adj, ¬F.IsContained G ∧ N < 2^D ∧
        c * ((T+1)^2 * (1024*2^T*D) + 4*2^T) ≤ N ∧ ¬∃ S, Sparse G (2^T) (2^T) S) :
    ¬IsRamseySizeLinear F := by
  intro hl
  obtain ⟨c,hc,li⟩ := (linear_iff F).mp hl
  obtain ⟨N,T,D,G,i,free,hN,sz,fail⟩ := h c hc
  obtain ⟨H,j,pos,edges,emb⟩ := test_graph G T D (by simpa using hN)
  have hr := (threshold F H).mpr
    (fun C => or_iff_not_imp_left.mpr (li _ H pos C))
  have le : graphRamsey F H ≤ N := hr.trans ((Nat.mul_le_mul_left c edges).trans sz)
  exact fail (emb (((threshold F H).mp le G).resolve_left free))

end Ramsey567.Scales

/-! ## A two-family cover of sampled norm graphs -/

namespace Ramsey567.Sheets
open SimpleGraph Finset
variable {E : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E)

def fixed : Finset E := univ.filter fun x => σ x = x

lemma mem_fixed (x : E) : x ∈ fixed σ ↔ σ x = x := by simp [fixed]

lemma fixed_pos : 0 < (fixed σ).card := card_pos.mpr ⟨0, (mem_fixed σ _).mpr (map_zero σ)⟩

lemma norm_mul (x y : E) : nm σ (x*y) = nm σ x * nm σ y := by
  simp only [nm,map_mul]
  ring

omit [Fintype E] [DecidableEq E] in
lemma norm_ne {x : E} (h : x ≠ 0) : nm σ x ≠ 0 := mul_ne_zero h ((map_ne_zero σ).mpr h)

lemma norm_fixed (hσ : ∀ x, σ (σ x) = x) (x : E) : nm σ x ∈ fixed σ := by
  rw [mem_fixed]
  simp [nm,hσ,mul_comm]

lemma unit_circle (hσ : ∀ x, σ (σ x) = x) {z : E} (hz : σ z ≠ z) :
    ∃ B : Finset E, B.card = (fixed σ).card + 1 ∧ ∀ b ∈ B, nm σ b = 1 := by
  let g (t : E) := (t+z)/(t+σ z)
  have dn (t) (ht : t ∈ fixed σ) : t+σ z ≠ 0 := by
    intro he
    have h := congrArg σ he
    rw [map_add, map_zero, hσ, (mem_fixed σ _).mp ht] at h
    exact hz (add_left_cancel (he.trans h.symm))
  have num (t) (ht : t ∈ fixed σ) : t+z ≠ 0 := by
    intro he
    apply dn t ht
    simpa only [map_add,map_zero,(mem_fixed σ _).mp ht] using congrArg σ he
  have inj : Set.InjOn g (↑(fixed σ) : Set E) := by
    intro t ht u hu he
    have eq := (div_eq_div_iff (dn t ht) (dn u hu)).mp he
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (sub_ne_zero.mpr hz)
    rw [zero_mul]
    linear_combination eq
  have hn : 1 ∉ (fixed σ).image g := by
    intro he
    obtain ⟨t,ht,he⟩ := mem_image.mp he
    exact hz (add_left_cancel ((div_eq_one_iff_eq (dn t ht)).mp he)).symm
  refine ⟨insert 1 ((fixed σ).image g), by rw [card_insert_of_notMem hn,card_image_of_injOn inj], ?_⟩
  intro b hb
  rcases mem_insert.mp hb with rfl | hb
  · simp [nm]
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
  unfold nm g
  rw [map_div₀,map_add,map_add,hσ,(mem_fixed σ _).mp ht,div_mul_div_comm,mul_comm (t+σ z)]
  exact div_self (mul_ne_zero (num t ht) (dn t ht))

private lemma two_roots (A B : Finset E) (n s : E) (f : E → E)
    (fa : ∀ r ∈ A, r ≠ 0 ∧ f r = r+n/r)
    (fb : ∀ r ∈ B, r ≠ 0 ∧ f r = r+n/r)
    (both : ∀ r ∈ A, r ∈ B → n = r*r) :
    (A.filter fun r => f r = s).card + (B.filter fun r => f r = s).card ≤ 2 := by
  let C := A.filter fun r => f r = s
  let D := B.filter fun r => f r = s
  have info (r) (hr : r ∈ C ∪ D) : r ≠ 0 ∧ s*r = r*r+n := by
    have hh : r ≠ 0 ∧ s = r+n/r := by
      rcases mem_union.mp hr with hc|hd
      · obtain ⟨ha,e⟩ := mem_filter.mp hc
        exact ⟨(fa r ha).1, e.symm.trans (fa r ha).2⟩
      · obtain ⟨hb,e⟩ := mem_filter.mp hd
        exact ⟨(fb r hb).1, e.symm.trans (fb r hb).2⟩
    exact ⟨hh.1, by rw [hh.2,add_mul,div_mul_cancel₀ _ hh.1]⟩
  have sub (r) (hr : r ∈ C ∪ D) : C ∪ D ⊆ {r, s-r} := by
    intro y hy
    have he : (y-r)*(y-(s-r)) = 0 := by
      linear_combination (info r hr).2 - (info y hy).2
    rcases mul_eq_zero.mp he with he | he
    · exact mem_insert.mpr (.inl (sub_eq_zero.mp he))
    exact mem_insert.mpr (.inr (mem_singleton.mpr (sub_eq_zero.mp he)))
  change C.card + D.card ≤ 2
  by_cases hd : Disjoint C D
  · rw [← card_union_of_disjoint hd]
    by_cases h : (C ∪ D).Nonempty
    · obtain ⟨r,hr⟩ := h
      exact (card_le_card (sub _ hr)).trans (by simpa using card_insert_le r {s-r})
    · simp [not_nonempty_iff_eq_empty.mp h]
  · obtain ⟨r,hc,hd⟩ := not_disjoint_iff.mp hd
    have hn := both r (mem_filter.mp hc).1 (mem_filter.mp hd).1
    have hr := mem_union_left D hc
    have he : s-r = r := by
      apply mul_right_cancel₀ (info r hr).1
      rw [sub_mul,(info r hr).2,hn,add_sub_cancel_right]
    have hs := sub _ hr
    rw [he,pair_eq_singleton] at hs
    have h1 := card_le_card ((subset_union_left (s₁ := C) (s₂ := D)).trans hs)
    have h2 := card_le_card ((subset_union_right (s₁ := C) (s₂ := D)).trans hs)
    rw [card_singleton] at h1 h2
    omega

end Ramsey567.Sheets

namespace Ramsey567.Sheets
open SimpleGraph Finset
variable {E : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E)

/-- The labels of an arbitrary induced subgraph are covered by 2q sheets.
This proof only counts the two roots that a quadratic can have. -/
theorem cover (hσ : ∀ x, σ (σ x) = x)
    (B : Finset E) (hb : B.card = (fixed σ).card + 1) (hu : ∀ b ∈ B, nm σ b = 1)
    (x a : E) (ha : a ∈ fixed σ) (hn : a ≠ 0) :
    (∃ c ∈ (fixed σ).erase 0, c * a = 1 + nm σ (c*x)) ∨
    (∃ b ∈ B, a = b*x + σ (b*x)) := by
  let A := (fixed σ).erase 0
  by_cases hx : x = 0
  · have hc : a⁻¹ ∈ A := mem_erase.mpr ⟨inv_ne_zero hn,
      (mem_fixed σ _).mpr (by rw [map_inv₀,(mem_fixed σ _).mp ha])⟩
    exact .inl ⟨a⁻¹,hc,by simp [hx,nm,hn]⟩
  let D := B.image (fun b => b*x)
  have hc : D.card = B.card :=
    card_image_of_injective _ fun _ _ he => mul_right_cancel₀ hx he
  let n := nm σ x
  let f (r : E) := r + n/r
  have fa (r) (hr : r ∈ A) : r ≠ 0 ∧ f r = r+n/r := ⟨(mem_erase.mp hr).1,rfl⟩
  have nd (r) (hr : r ∈ D) : nm σ r = n := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
    rw [norm_mul,hu b hb,one_mul]
  have fb (r) (hr : r ∈ D) : r ≠ 0 ∧ f r = r+n/r := by
    refine ⟨?_,rfl⟩
    intro he
    have hh := nd r hr
    rw [he] at hh
    exact norm_ne σ hx (by simpa [nm,n] using hh.symm)
  have both (r) (hr : r ∈ A) (hs : r ∈ D) : n = r*r := by
    rw [← nd r hs]
    exact congrArg (r*·) ((mem_fixed σ r).mp (mem_erase.mp hr).2)
  have tr (r) (hr : r ∈ D) : f r = r + σ r := by
    have e : n / r = σ r := (div_eq_iff (fb r hr).1).mpr
      (by rw [mul_comm]; exact (nd r hr).symm)
    exact congrArg (r+·) e
  by_contra! no
  let T := (fixed σ).erase a
  have mapsA (r) (hr : r ∈ A) : f r ∈ T := by
    have hne := (fa r hr).1
    have hfix := (mem_fixed σ _).mp (mem_erase.mp hr).2
    have nn : σ n = n := (mem_fixed σ _).mp (norm_fixed σ hσ x)
    refine mem_erase.mpr ⟨?_,(mem_fixed σ _).mpr ?_⟩
    · intro he
      apply no.1 r⁻¹ (mem_erase.mpr ⟨inv_ne_zero hne,(mem_fixed σ _).mpr
        (by rw [map_inv₀,hfix])⟩)
      rw [← he,norm_mul]
      have hni : nm σ r⁻¹ = r⁻¹*r⁻¹ := by simp [nm,hfix]
      rw [hni]
      change r⁻¹ * (r + n/r) = 1 + r⁻¹*r⁻¹*n
      rw [mul_add,inv_mul_cancel₀ hne,div_eq_mul_inv]
      ring
    · unfold f
      rw [map_add,map_div₀,hfix,nn]
  have mapsD (r) (hr : r ∈ D) : f r ∈ T := by
    rw [tr r hr]
    refine mem_erase.mpr ⟨?_, (mem_fixed σ _).mpr (by rw [map_add,hσ,add_comm])⟩
    intro he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
    exact no.2 b hb he.symm
  have bound (X : Finset E) (h : ∀ r ∈ X, f r ∈ T) :
      X.card ≤ ∑ y ∈ T, (X.filter fun r => f r = y).card := by
    have sub : X ⊆ T.biUnion (fun y => X.filter fun r => f r = y) :=
      fun r hr => mem_biUnion.mpr ⟨f r,h r hr,mem_filter.mpr ⟨hr,rfl⟩⟩
    exact (card_le_card sub).trans card_biUnion_le
  have le : A.card + D.card ≤ T.card * 2 := by
    refine (Nat.add_le_add (bound A mapsA) (bound D mapsD)).trans ?_
    rw [← sum_add_distrib]
    exact (sum_le_sum (s := T) (fun y _ => two_roots A D n y f fa fb both)).trans (by simp)
  have hz : (0:E) ∈ fixed σ := by simp [mem_fixed]
  have hpos := fixed_pos σ
  unfold A T at le
  rw [card_erase_of_mem hz,card_erase_of_mem ha,hc,hb] at le
  omega

end Ramsey567.Sheets

namespace Ramsey567.Sheets
open SimpleGraph Finset
variable {E V : Type} [Field E] (σ : E ≃+* E)

lemma trace_identity (hσ : ∀ x, σ (σ x) = x) (x y : E) :
    nm σ (x+y) - (x+σ x)*(y+σ y) = nm σ (x - σ y) := by
  simp only [nm,map_add,map_sub,hσ]
  ring

variable [Fintype V] [Nonempty V] {G : SimpleGraph V} (p a : V → E)
    (inj : Function.Injective (fun v => (p v, a v)))
    (adj : ∀ x y, G.Adj x y → nm σ (p x + p y) = a x * a y)

include inj adj in
theorem trace_sheet (hσ : ∀ x, σ (σ x) = x) (s : Finset V)
    (hs : ∀ x ∈ s, a x = p x + σ (p x)) :
    ∃ t : Finset V, Gᶜ.IsClique t ∧ s.card ≤ 2 * t.card := by
  have key (x) (hx : x ∈ s) (y) (hy : y ∈ s) (he : G.Adj x y) :
      p x = σ (p y) := by
    have e := trace_identity σ hσ (p x) (p y)
    rw [adj x y he, hs x hx, hs y hy, sub_self] at e
    apply sub_eq_zero.mp
    by_contra hn
    exact norm_ne σ hn e.symm
  apply half s
  intro x hx y hy z hz hxy hxz
  have e := σ.injective ((key x hx y hy hxy).symm.trans (key x hx z hz hxz))
  apply inj
  exact Prod.ext e (by change a y = a z; rw [hs y hy, hs z hz, e])

variable [Fintype E] [DecidableEq E]

include inj adj in
theorem hereditary (hσ : ∀ x, σ (σ x) = x) {z : E} (hz : σ z ≠ z)
    (ha : ∀ v, a v ∈ fixed σ) (hn : ∀ v, a v ≠ 0) :
    ∃ t : Finset V, Gᶜ.IsClique t ∧ Fintype.card V ≤ 4 * (fixed σ).card * t.card := by
  classical
  obtain ⟨B,hb,hu⟩ := unit_circle σ hσ hz
  let A := (fixed σ).erase 0
  let L (c : E) := univ.filter fun v => c * a v = 1 + nm σ (c*p v)
  let R (b : E) := univ.filter fun v => a v = b*p v + σ (b*p v)
  let I := univ.filter fun t : Finset V => Gᶜ.IsClique t
  have he : ∅ ∈ I := mem_filter.mpr ⟨mem_univ _, by simp⟩
  obtain ⟨t,ht,htm⟩ := exists_max_image I Finset.card ⟨_,he⟩
  have l (c) (hc : c ∈ A) : (L c).card ≤ 2*t.card := by
    have hne := (mem_erase.mp hc).1
    have hfix := (mem_fixed σ _).mp (mem_erase.mp hc).2
    have hi : Function.Injective (fun x => (c*p x, c*a x)) := by
      intro x y he
      exact inj (Prod.ext (mul_left_cancel₀ hne (congrArg Prod.fst he))
        (mul_left_cancel₀ hne (congrArg Prod.snd he)))
    have hh (x y) (h : G.Adj x y) : nm σ (c*p x + c*p y) = (c*a x)*(c*a y) := by
      rw [← mul_add,norm_mul,adj x y h]
      unfold nm
      rw [hfix]
      ring
    obtain ⟨u,hcu,hl⟩ := sheet σ (fun v => c*p v) (fun v => c*a v) hi hh hσ
      (L c) (fun v hv => (mem_filter.mp hv).2)
    exact hl.trans (Nat.mul_le_mul_left 2 (htm u (mem_filter.mpr ⟨mem_univ _,hcu⟩)))
  have r (b) (h : b ∈ B) : (R b).card ≤ 2*t.card := by
    have hne : b ≠ 0 := by
      intro he
      have hh := hu b h
      rw [he] at hh
      simp [nm] at hh
    have hi : Function.Injective (fun x => (b*p x, a x)) := by
      intro x y he
      exact inj (Prod.ext (mul_left_cancel₀ hne (congrArg Prod.fst he)) (show a x = a y from congrArg Prod.snd he))
    have hh (x y) (had : G.Adj x y) : nm σ (b*p x + b*p y) = a x * a y := by
      rw [← mul_add,norm_mul,hu b h,one_mul,adj x y had]
    obtain ⟨u,hcu,hl⟩ := trace_sheet σ (fun v => b*p v) a hi hh hσ
      (R b) (fun v hv => (mem_filter.mp hv).2)
    exact hl.trans (Nat.mul_le_mul_left 2 (htm u (mem_filter.mpr ⟨mem_univ _,hcu⟩)))
  have sub : univ ⊆ A.biUnion L ∪ B.biUnion R := by
    intro v _
    rcases cover σ hσ B hb hu (p v) (a v) (ha v) (hn v) with ⟨c,hc,he⟩|⟨b,hb,he⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  have hc : A.card + B.card = 2*(fixed σ).card := by
    have h0 := fixed_pos σ
    unfold A
    rw [card_erase_of_mem (by simp [mem_fixed] : (0:E) ∈ fixed σ),hb]
    omega
  refine ⟨t, (mem_filter.mp ht).2, ?_⟩
  calc
    _ = (univ : Finset V).card := card_univ.symm
    _ ≤ _ := card_le_card sub
    _ ≤ (A.biUnion L).card + (B.biUnion R).card := card_union_le _ _
    _ ≤ (∑ _c ∈ A, 2*t.card) + ∑ _b ∈ B, 2*t.card :=
      Nat.add_le_add (card_biUnion_le.trans (sum_le_sum l)) (card_biUnion_le.trans (sum_le_sum r))
    _ = (A.card + B.card)*(2*t.card) := by simp [add_mul]
    _ = _ := by rw [hc]; ring

end Ramsey567.Sheets

namespace Ramsey567.Sheets
open SimpleGraph Finset
variable {E : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E)

/-- Upper bound on every nonempty norm fiber, by a fractional linear parametrization. -/
theorem circle_bound (hσ : ∀ x, σ (σ x) = x) {z : E} (hz : σ z ≠ z)
    (S : Finset E) (n : E) (hn : n ≠ 0) (hs : ∀ x ∈ S, nm σ x = n) :
    S.card ≤ (fixed σ).card + 1 := by
  by_cases hem : S.Nonempty
  · obtain ⟨x,hx⟩ := hem
    have hne : x ≠ 0 := by
      intro he
      have hh := hs x hx
      rw [he] at hh
      exact hn (by simpa [nm] using hh.symm)
    let g (t : E) := (t+z)/(t+σ z)
    let f (y : E) := y/x
    have inj : Function.Injective f := fun _ _ he => (div_left_inj' hne).mp he
    have sub : S.image f ⊆ insert 1 ((fixed σ).image g) := by
      intro b hb
      have norm : b * σ b = 1 := by
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
        unfold f
        rw [map_div₀,div_mul_div_comm]
        change nm σ y / nm σ x = 1
        rw [hs y hy, hs x hx,div_self hn]
      by_cases he : b = 1
      · exact mem_insert.mpr (.inl he)
      let t := (z - b * σ z) / (b-1)
      have hd := sub_ne_zero.mpr he
      have hf : t ∈ fixed σ := by
        rw [mem_fixed]
        unfold t
        rw [map_div₀,map_sub,map_mul,hσ,div_eq_div_iff (map_ne_zero σ |>.mpr hd) hd,
          map_sub,map_one]
        linear_combination (σ z-z)*norm
      have hu : t + σ z ≠ 0 := by
        intro h
        have h1 := congrArg σ h
        rw [map_add,map_zero,hσ,(mem_fixed σ _).mp hf] at h1
        exact hz (add_left_cancel (h.trans h1.symm))
      refine mem_insert.mpr (.inr (mem_image.mpr ⟨t,hf, (div_eq_iff hu).mpr ?_⟩))
      have ht : t*(b-1) = z-b*σ z := div_mul_cancel₀ _ hd
      linear_combination -ht
    rw [← card_image_of_injective S inj]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right card_image_le 1))
  · simp [not_nonempty_iff_eq_empty.mp hem]

def ambient := (univ : Finset E) ×ˢ ((fixed σ).erase 0)

def block (x a : E) := (ambient σ).filter fun z => nm σ (x+z.1) = a*z.2

lemma universe_size (q : ℕ) (hq : (fixed σ).card = q) (he : Fintype.card E = q^2) :
    (ambient σ).card + q^2 = q^3 := by
  unfold ambient
  rw [card_product,card_univ,card_erase_of_mem (by simp [mem_fixed] : (0:E) ∈ fixed σ),hq,he]
  have hp := fixed_pos σ
  rw [hq] at hp
  rw [← mul_add_one, show q-1+1 = q by omega]
  ring

lemma block_info {x a : E} {w : E × E} (hw : w ∈ block σ x a) :
    w.2 ≠ 0 ∧ nm σ (x+w.1) = a*w.2 :=
  ⟨(mem_erase.mp (mem_product.mp (mem_filter.mp hw).1).2).1,(mem_filter.mp hw).2⟩

lemma block_size (hσ : ∀ x, σ (σ x) = x) (x a : E) (ha : a ∈ fixed σ) (hn : a ≠ 0) :
    (block σ x a).card + 1 = Fintype.card E := by
  have inj : Set.InjOn Prod.fst (↑(block σ x a) : Set (E × E)) := by
    intro w hw z hz he
    have eq := (block_info σ hw).2
    rw [he] at eq
    exact Prod.ext he (mul_left_cancel₀ hn (eq.symm.trans (block_info σ hz).2))
  have eq : (block σ x a).image Prod.fst = univ.erase (-x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      refine mem_erase.mpr ⟨fun h => ?_,mem_univ _⟩
      obtain ⟨hnw,e⟩ := block_info σ hw
      rw [h,add_neg_cancel] at e
      exact (mul_ne_zero hn hnw) (by simpa [nm] using e.symm)
    · intro hy
      have he : x+y ≠ 0 := fun h => (mem_erase.mp hy).1 (eq_neg_of_add_eq_zero_right h)
      let b := nm σ (x+y)/a
      have hb : b ∈ (fixed σ).erase 0 := by
        apply mem_erase.mpr
        exact ⟨div_ne_zero (norm_ne σ he) hn, (mem_fixed σ _).mpr
          (by unfold b; rw [map_div₀, (mem_fixed σ _).mp (norm_fixed σ hσ _),
            (mem_fixed σ _).mp ha])⟩
      exact mem_image.mpr ⟨(y,b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ y,hb⟩,
        (mul_div_cancel₀ _ hn).symm⟩, rfl⟩
  rw [← card_image_of_injOn inj,eq,card_erase_add_one (mem_univ _),card_univ]

theorem block_inter (hσ : ∀ x, σ (σ x) = x) {z : E} (hz : σ z ≠ z)
    (x a y b : E) (ha : a ≠ 0) (hb : b ≠ 0) (hne : (x,a) ≠ (y,b)) :
    (block σ x a ∩ block σ y b).card ≤ (fixed σ).card + 1 := by
  let S := block σ x a ∩ block σ y b
  let f (w : E × E) := (x+w.1)/(y+w.1)
  have dn (w) (hw : w ∈ S) : y+w.1 ≠ 0 := by
    obtain ⟨hc,he⟩ := block_info σ (mem_inter.mp hw).2
    intro h
    rw [h] at he
    exact mul_ne_zero hb hc (by simpa [nm] using he.symm)
  have inj : Set.InjOn f (↑S : Set (E × E)) := by
    intro w hw t ht e
    obtain ⟨hc,hu⟩ := block_info σ (mem_inter.mp hw).1
    have hxy : x ≠ y := by
      intro he
      rw [he] at hu
      exact hne (Prod.ext he (mul_right_cancel₀ hc
        (hu.symm.trans (block_info σ (mem_inter.mp hw).2).2)))
    have eq := (div_eq_div_iff (dn w hw) (dn t ht)).mp e
    have hf : w.1 = t.1 := by
      apply sub_eq_zero.mp
      apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
      rw [zero_mul]
      linear_combination -eq
    rw [hf] at hu
    exact Prod.ext hf (mul_left_cancel₀ ha
      (hu.symm.trans (block_info σ (mem_inter.mp ht).1).2))
  change S.card ≤ _
  rw [← card_image_of_injOn inj]
  refine circle_bound σ hσ hz _ (a/b) (div_ne_zero ha hb) ?_
  intro r hr
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hr
  obtain ⟨hc,h1⟩ := block_info σ (mem_inter.mp hw).1
  have h2 := (block_info σ (mem_inter.mp hw).2).2
  unfold nm f
  rw [map_div₀,div_mul_div_comm]
  change nm σ (x+w.1) / nm σ (y+w.1) = _
  rw [h1,h2,mul_div_mul_right _ _ hc]

end Ramsey567.Sheets

namespace Ramsey567.Incidence
open SimpleGraph Finset
variable {V Y : Type} [Fintype V] [DecidableEq Y]

def load (B : V → Finset Y) (y : Y) := (univ.filter fun v => y ∈ B v).card

lemma swap (B : V → Finset Y) (A : Finset Y) (w : Y → ℕ) :
    ∑ y ∈ A, load B y * w y = ∑ v, ∑ y ∈ A ∩ B v, w y := by
  simp only [load,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter]
  congr 1

lemma mass (B : V → Finset Y) (A : Finset Y) {d : ℕ}
    (inside : ∀ i, B i ⊆ A) (size : ∀ i, (B i).card + 1 = d) :
    (∑ y ∈ A, load B y) + Fintype.card V = Fintype.card V * d := by
  have eq := swap B A (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul,inter_eq_right.mpr (inside _)] at eq
  rw [eq]
  calc
    _ = ∑ i, ((B i).card + 1) := by simp [sum_add_distrib]
    _ = ∑ _i : V, d := sum_congr rfl (fun i _ => size i)
    _ = _ := by simp

lemma moment (B : V → Finset Y) (A : Finset Y) {q : ℕ}
    (inside : ∀ i, B i ⊆ A) (size : ∀ i, (B i).card + 1 = q^2)
    (pair : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ q+1) :
    ∑ y ∈ A, (load B y)^2 ≤ Fintype.card V * q^2 + (Fintype.card V)^2 * (q+1) := by
  classical
  have one (i) : ∑ y ∈ B i, load B y ≤ q^2 + Fintype.card V * (q+1) := by
    have eq := swap B (B i) (fun _ => 1)
    simp only [mul_one,sum_const,smul_eq_mul] at eq
    rw [eq]
    calc
      _ ≤ ∑ j : V, ((if j = i then q^2 else 0) + (q+1)) := by
        refine sum_le_sum fun j _ => ?_
        by_cases h : j = i
        · rw [h, if_pos rfl, inter_self]
          have he := size i
          omega
        · rw [if_neg h,zero_add]
          exact pair i j (Ne.symm h)
      _ = _ := by simp [sum_add_distrib]
  simp_rw [pow_two (load B _)]
  rw [swap B A (load B)]
  have he (v) : A ∩ B v = B v := inter_eq_right.mpr (inside v)
  simp_rw [he]
  refine (sum_le_sum (s := univ) (fun i _ => one i)).trans ?_
  simp only [sum_const,card_univ,smul_eq_mul]
  exact le_of_eq (by ring)

private lemma products (x y : ℕ) : 2*x*y ≤ x^2 + y^2 := by
  rcases le_total x y with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

private lemma algebra {q n a m d e : ℕ}
    (hq : 0 < q) (ha : a+q^2 = q^3) (hd : d+n = n*q^2)
    (hm : m ≤ n*q^2 + n^2*(q+1)) (hn : q^2 ≤ n)
    (he : 2*q*n*d + 2*q^3*e ≤ q^2*m + a*n^2 + n*(2*n*q^2 + q^4)) :
    q*e ≤ 3*n^2 := by
  have h1 := Nat.mul_le_mul_left (q^2) hm
  have h2 := Nat.mul_le_mul_right (n^2) ha.le
  have h3 := Nat.mul_le_mul_left (2*q*n) hd.symm.le
  have h4 := Nat.mul_le_mul_left (2*q^2*n) hn
  have h5 := Nat.mul_le_mul_right (2*n^2) (Nat.le_self_pow (by decide : 2 ≠ 0) q)
  apply le_of_mul_le_mul_left _ (show 0 < 2*q^2 by positivity)
  linarith only [he,h1,h2,h3,h4,h5]

end Ramsey567.Incidence

namespace Ramsey567.Incidence
open SimpleGraph Finset
variable {V Y : Type} [Fintype V] [DecidableEq Y]

/-- A second-moment bound for samples of a symmetric block relation.
The blocks live in the full ambient set, the graph only on selected labels. -/
theorem sample (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : V → Finset Y) (A : Finset Y) (p : V → Y) {q : ℕ}
    (hq : 0 < q) (ha : A.card+q^2 = q^3)
    (inj : Function.Injective p) (sub : ∀ i, p i ∈ A)
    (adj : ∀ i j, G.Adj i j → p j ∈ B i)
    (inside : ∀ i, B i ⊆ A) (size : ∀ i, (B i).card + 1 = q^2)
    (pair : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ q+1)
    (hn : q^2 ≤ Fintype.card V) :
    q * (∑ i, G.degree i) ≤ 3 * (Fintype.card V)^2 := by
  classical
  let S := univ.image p
  let n := Fintype.card V
  have sc : S.card = n := by unfold S n; rw [card_image_of_injective _ inj,card_univ]
  have sf : A.filter (· ∈ S) = S := by
    ext y
    rw [mem_filter,and_iff_right_iff_imp]
    intro hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact sub i
  have ed : (∑ i, G.degree i) ≤ ∑ y ∈ S, load B y := by
    unfold S
    rw [sum_image inj.injOn]
    refine sum_le_sum fun i _ => card_le_card ?_
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,adj j i ((G.mem_neighborFinset i j).mp hj).symm⟩
  have point (y : Y) :
      2*q*n*load B y + (if y ∈ S then 2*q^3*load B y else 0) ≤
        q^2 * (load B y)^2 + n^2 + (if y ∈ S then 2*n*q^2 + q^4 else 0) := by
    by_cases h : y ∈ S
    · rw [if_pos h,if_pos h]
      convert products (q*load B y) (n+q^2) using 1 <;> ring
    · rw [if_neg h,if_neg h]
      convert products (q*load B y) n using 1 <;> ring
  have h := sum_le_sum (s := A) (fun y _ => point y)
  simp only [sum_add_distrib,← sum_filter,sf,← mul_sum,sum_const,smul_eq_mul,sc] at h
  rw [show 2*n*(n*q^2) + n*q^4 = n*(2*n*q^2 + q^4) by ring] at h
  exact (Nat.mul_le_mul_left q ed).trans (algebra hq ha (mass B A inside size)
    (moment B A inside size pair) hn h)

end Ramsey567.Incidence

namespace Ramsey567.Incidence
open SimpleGraph Finset
variable {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]

theorem trim_mass {a b : ℕ} (hn : 0 < Fintype.card V) (hb : 0 < b)
    (bound : a * (∑ x, G.degree x) ≤ b * (Fintype.card V)^2) :
    ∃ S : Finset V, Fintype.card V ≤ 2*S.card ∧
      ∀ x ∈ S, a * G.degree x ≤ 2*b*Fintype.card V := by
  classical
  let n := Fintype.card V
  let T := univ.filter (fun v => 2*b*n < a*G.degree v)
  have he : T.card * (2*b*n) ≤ b*n^2 := by
    calc
      _ = ∑ _v ∈ T, 2*b*n := by simp
      _ ≤ ∑ v ∈ T, a*G.degree v := sum_le_sum (fun v hv => (mem_filter.mp hv).2.le)
      _ ≤ ∑ v, a*G.degree v := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ _ := by rwa [← mul_sum]
  have hl : 2*T.card ≤ n := by
    apply le_of_mul_le_mul_right _ (show 0 < b*n from Nat.mul_pos hb hn)
    convert he using 1 <;> ring
  refine ⟨univ \ T, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ]
    unfold n at hl
    omega
  · intro x hx
    exact le_of_not_gt (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, h⟩))

/-- If every large sample has independence ratio at least 1/a and
the host has average degree at most bN/a, then all sufficiently cheap targets pack. -/
theorem ratio_pack {a b : ℕ} (hn : 0 < Fintype.card V) (ha : 0 < a) (hb : 0 < b)
    (bound : a * (∑ x, G.degree x) ≤ b * (Fintype.card V)^2)
    (ind : ∀ S : Finset V, Fintype.card V ≤ 2*S.card →
      ∃ t : Finset ↥S, (G.comap (fun x : ↥S => x.val))ᶜ.IsClique t ∧ S.card ≤ a*t.card)
    (h : ∀ v, 0 < H.degree v) (hm : (16*b+4)*H.edgeSet.ncard ≤ Fintype.card V) :
    H.IsContained Gᶜ := by
  classical
  obtain ⟨S,hs,small⟩ := trim_mass hn hb bound
  obtain ⟨t,ht,htc⟩ := ind S hs
  let B := G.comap (fun x : ↥S => x.val)
  have hB := comap_mono G (f := fun x : ↥S => x.val) Subtype.val_injective
  letI : Nonempty ↥S := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨⟨x,hx⟩⟩
  have hd (x : ↥S) : B.degree x ≤ 4*b*t.card := by
    let f : SimpleGraph.Copy B G := ⟨⟨fun x => x.val, fun h => h⟩, Subtype.val_injective⟩
    apply le_of_mul_le_mul_left _ ha
    calc
      _ ≤ a * G.degree x.val := Nat.mul_le_mul_left a (f.degree_le x)
      _ ≤ 2*b*Fintype.card V := small _ x.property
      _ ≤ 2*b*(2*(a*t.card)) := Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_left _ htc))
      _ = _ := by ring
  apply IsContained.trans _ hB.2
  apply pack h hd ht
  rw [Fintype.card_coe]
  have hl : 8*b*H.edgeSet.ncard < S.card + 1 - 2*H.edgeSet.ncard := by
    have he : 8*b*H.edgeSet.ncard + 2*H.edgeSet.ncard ≤ S.card := by linarith only [hm,hs]
    omega
  calc
    _ = t.card * (8*b*H.edgeSet.ncard) := by ring
    _ ≤ (t.card + 1) * (8*b*H.edgeSet.ncard) := Nat.mul_le_mul_right _ (by omega)
    _ < _ := Nat.mul_lt_mul_of_pos_left hl (by omega)

end Ramsey567.Incidence

namespace Ramsey567.Sheets
open SimpleGraph Finset
variable {E V W : Type} [Field E] [Fintype E] [DecidableEq E] (σ : E ≃+* E)
  [Fintype V] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
  {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Every sample of at least q² vertices of the projective norm graph
also has a linear packing bound, even after arbitrary edge deletion. -/
theorem sample_pack (hσ : ∀ x, σ (σ x) = x) {z : E} (hz : σ z ≠ z)
    (q : ℕ) (hq : (fixed σ).card = q) (he : Fintype.card E = q^2)
    (p a : V → E) (inj : Function.Injective (fun v => (p v, a v)))
    (adj : ∀ x y, G.Adj x y → nm σ (p x + p y) = a x * a y)
    (ha : ∀ v, a v ∈ fixed σ) (hn : ∀ v, a v ≠ 0)
    (size : q^2 ≤ Fintype.card V)
    (h : ∀ v, 0 < H.degree v) (hm : 196*H.edgeSet.ncard ≤ Fintype.card V) :
    H.IsContained Gᶜ := by
  classical
  have hp := fixed_pos σ
  rw [hq] at hp
  have nv : 0 < Fintype.card V := (show 0 < q^2 by positivity).trans_le size
  have sub (i : V) : (p i,a i) ∈ ambient σ :=
    mem_product.mpr ⟨mem_univ _,mem_erase.mpr ⟨hn i,ha i⟩⟩
  have pair (i j : V) (ne : i ≠ j) :
      (block σ (p i) (a i) ∩ block σ (p j) (a j)).card ≤ q+1 := by
    rw [← hq]
    exact block_inter σ hσ hz _ _ _ _ (hn i) (hn j) (inj.ne ne)
  have bd := Incidence.sample G (fun i => block σ (p i) (a i)) (ambient σ)
    (fun i => (p i,a i)) hp (universe_size σ q hq he) inj sub
    (fun i j hij => mem_filter.mpr ⟨sub j,adj i j hij⟩)
    (fun _ => filter_subset _ _)
    (fun i => (block_size σ hσ _ _ (ha i) (hn i)).trans he) pair size
  refine Incidence.ratio_pack (G := G) (a := 4*q) (b := 12) nv (by positivity)
    (by decide) ?_ ?_ h hm
  · rw [mul_assoc]
    exact (Nat.mul_le_mul_left 4 bd).trans (le_of_eq (by ring))
  · intro S hs
    letI : Nonempty ↥S := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨⟨x,hx⟩⟩
    obtain ⟨t,ht,htc⟩ := hereditary σ (G := G.comap (fun x : ↥S => x.val))
      (fun x => p x.val) (fun x => a x.val)
      (inj.comp Subtype.val_injective) (fun x y h => adj _ _ h) hσ hz
      (fun x => ha _) (fun x => hn _)
    rw [Fintype.card_coe,hq] at htc
    exact ⟨t,ht,htc⟩

end Ramsey567.Sheets

/-! ## A sufficient condition involving only average degree and independence -/

namespace Ramsey567.Scales
open SimpleGraph Finset
variable {U W V : Type} [Fintype W] [Fintype V] {F : SimpleGraph U}
  {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]

def Ratio (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (c : ℕ) :=
  ∃ t : Finset V, Gᶜ.IsClique t ∧ (∑ v, G.degree v) ≤ c*t.card*Fintype.card V

private lemma trim_bucket {c N d k : ℕ}
    (hn : 0 < N) (size : Fintype.card V ≤ N) (h : Ratio G c)
    (tiny : ∀ t : Finset V, Gᶜ.IsClique t → t.card < k) :
    ∃ S : Finset V, Fintype.card V ≤ S.card + 4*c*(k*d) ∧ ∀ x ∈ S, G.degree x*(4*d) < N := by
  classical
  obtain ⟨t,ht,hm⟩ := h
  let T := univ.filter (fun v => N ≤ G.degree v*(4*d))
  have small : T.card ≤ 4*c*(k*d) := by
    apply le_of_mul_le_mul_right _ hn
    calc
      _ = ∑ _v ∈ T, N := by simp
      _ ≤ ∑ v ∈ T, G.degree v*(4*d) := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ ≤ ∑ v, G.degree v*(4*d) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = (∑ v, G.degree v)*(4*d) := (sum_mul _ _ _).symm
      _ ≤ c*k*N*(4*d) := Nat.mul_le_mul_right _ (hm.trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (tiny t ht).le) size))
      _ = _ := by ring
  refine ⟨univ \ T, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  · intro x hx
    exact lt_of_not_ge (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩))

private lemma shrink {N j : ℕ} (hn : 0 < N) (size : N ≤ 2*Fintype.card V)
    (hm : 8 * H.edgeSet.ncard ≤ N) (h : ∀ x, 0 < H.degree x)
    (fail : ¬ H.IsContained Gᶜ)
    (hd : ∀ v, G.degree v*(4*2^j) < N) :
    ∀ t : Finset V, Gᶜ.IsClique t → t.card < pop H j := by
  classical
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let D := (N-1)/(4*2^j)
  have bd (v) : G.degree v ≤ D :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by have := hd v; omega)
  obtain ⟨s,no,_,low,_⟩ := critical fail bd
  have sm := (card_le_univ s).trans (order_le h)
  have sub : s ⊆ univ.filter (fun x => j ≤ level H x) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,(Nat.le_log_iff_pow_le (by decide : 1 < 2) (h x).ne').mpr ?_⟩
    by_contra! hsmall
    have le : (H.neighborFinset x ∩ s).card ≤ 2^j :=
      (card_le_card inter_subset_left).trans hsmall.le
    have h1 := Nat.mul_le_mul_right D le
    have h2 : (4*2^j)*D ≤ N-1 := Nat.mul_div_le _ _
    have h3 := low x hx
    rw [mul_assoc] at h2
    omega
  intro t ht
  exact lt_of_lt_of_le (lt_of_not_ge (fun he => no (fits_independent ht he))) (card_le_card sub)

/-- It suffices to control the average degree by a constant times the
independence number on all F-free samples of size between N/2 and N.
The losses of successive trims are charged to disjoint degree ranges. -/
theorem ratio_at_scale {c N : ℕ} (hn : 0 < N)
    (test : ∀ (X : Type) [Fintype X] (B : SimpleGraph X) [DecidableRel B.Adj],
      Fintype.card X ≤ N → N ≤ 2*Fintype.card X → ¬ F.IsContained B → ¬H.IsContained Bᶜ → Ratio B c)
    (size : Fintype.card V = N) (free : ¬ F.IsContained G)
    (h : ∀ x, 0 < H.degree x) (hm : (64*c+8)*H.edgeSet.ncard ≤ N) :
    H.IsContained Gᶜ := by
  classical
  by_contra fail
  let cost (j : ℕ) := 4*c*(∑ i ∈ range j, pop H i * 2^(i+1))
  have halfN (j : ℕ) : 2*cost j ≤ N := by
    unfold cost
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (4*c) (budget h j))).trans
      ((show 2*(4*c*(8*H.edgeSet.ncard)) ≤ (64*c+8)*H.edgeSet.ncard by nlinarith).trans hm)
  have hm' : 8*H.edgeSet.ncard ≤ N := (Nat.mul_le_mul_right _ (by omega : 8 ≤ 64*c+8)).trans hm
  have stages (j : ℕ) :
      ∃ (X : Type) (_ : Fintype X) (B : SimpleGraph X) (_ : DecidableRel B.Adj),
      Fintype.card X ≤ N ∧ N ≤ Fintype.card X + cost j ∧
        ¬F.IsContained B ∧ ¬H.IsContained Bᶜ ∧
        ∀ t : Finset X, Bᶜ.IsClique t → t.card < pop H j := by
    induction j with
    | zero =>
      letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      refine ⟨V, inferInstance, G, inferInstance, size.le, by omega, free, fail, ?_⟩
      intro t ht
      by_contra! he
      simp only [pop, Nat.zero_le,filter_true] at he
      exact fail (fits_top.mp (fits_independent ht he))
    | succ j ih =>
      obtain ⟨X,i,B,b,sz,loss,hf,hb,small⟩ := ih
      have hh := halfN j
      obtain ⟨S,hs,bd⟩ := trim_bucket (d := 2^(j+1)) hn sz
        (test X B sz (by omega) hf hb) small
      let C := B.comap (fun x : ↥S => x.val)
      have hc := comap_mono B (f := fun x : ↥S => x.val) Subtype.val_injective
      have hc1 : ¬F.IsContained C := fun e => hf (e.trans hc.1)
      have hc2 : ¬H.IsContained Cᶜ := fun e => hb (e.trans hc.2)
      have newloss : N ≤ Fintype.card ↥S + cost (j+1) := by
        have eq : cost (j+1) = cost j + 4*c*(pop H j * 2^(j+1)) := by
          unfold cost
          rw [sum_range_succ,mul_add]
        rw [Fintype.card_coe,eq]
        omega
      refine ⟨↥S, inferInstance, C, inferInstance, by simpa using (card_le_univ S).trans sz,
        newloss, hc1, hc2, ?_⟩
      have hh' := halfN (j+1)
      apply shrink hn (by omega) hm' h hc2
      intro v
      let f : SimpleGraph.Copy C B := ⟨⟨fun x => x.val, fun h => h⟩, Subtype.val_injective⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (f.degree_le v)) (bd _ v.property)
  obtain ⟨X,i,B,b,_,_,_,_,small⟩ := stages (Fintype.card W)
  have hz : pop H (Fintype.card W) = 0 := by
    unfold pop
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x _ => ?_)
    exact not_le.mpr ((Nat.log_le_self _ _).trans_lt (H.degree_lt_card_verts x))
  have he := small ∅ (by simp)
  rw [hz] at he
  omega

theorem ratio_linear [Fintype U] (c : ℕ)
    (test : ∀ (X : Type) [Fintype X] (B : SimpleGraph X) [DecidableRel B.Adj],
      ¬F.IsContained B → Ratio B c) : IsRamseySizeLinear F := by
  classical
  refine (linear_iff F).mpr ⟨64*c+8,by omega,?_⟩
  intro n H i hd G free
  by_cases hm : H.edgeSet.ncard = 0
  · have hn := order_le hd
    rw [hm,Fintype.card_fin] at hn
    have hz : n = 0 := by omega
    subst n
    exact ⟨⟨⟨Fin.elim0, fun {x} => Fin.elim0 x⟩, fun {x} => Fin.elim0 x⟩⟩
  exact ratio_at_scale (c := c) (N := (64*c+8)*H.edgeSet.ncard) (by positivity)
    (fun X _ B _ _ _ hf _ => test X B hf) (Fintype.card_fin _) free hd le_rfl

end Ramsey567.Scales

namespace Ramsey567.Scales
open SimpleGraph Finset
variable {U V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem independence_average (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ t : Finset V, Gᶜ.IsClique t ∧
      (Fintype.card V)^2 ≤ (2*Fintype.card V + 4*(∑ x, G.degree x)) * t.card := by
  classical
  let n := Fintype.card V
  let d := ∑ x, G.degree x
  by_cases hn : n = 0
  · exact ⟨∅, by simp, by simp [show Fintype.card V = 0 from hn]⟩
  let B := univ.filter (fun v => 2*d < n * G.degree v)
  let S := univ \ B
  have large : n ≤ 2*S.card := by
    have le : B.card * (2*d+1) ≤ n*d := by
      calc
        _ = ∑ _v ∈ B, (2*d+1) := by simp
        _ ≤ ∑ v ∈ B, n * G.degree v := sum_le_sum fun v hv => (mem_filter.mp hv).2
        _ ≤ ∑ v, n * G.degree v := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = _ := (mul_sum _ _ _).symm
    have he : 2*B.card ≤ n := by
      apply le_of_mul_le_mul_right _ (show 0 < 2*d+1 by omega)
      linarith
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    change n ≤ 2*(n-B.card)
    omega
  let C := S.powerset.filter fun t : Finset V => Gᶜ.IsClique t
  have he : ∅ ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩
  obtain ⟨t,ht,hm⟩ := exists_max_image C Finset.card ⟨_,he⟩
  obtain ⟨hts,hc⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hts
  have dom : S ⊆ t ∪ t.biUnion (fun x => G.neighborFinset x) := by
    intro x hx
    by_cases h : x ∈ t
    · exact mem_union_left _ h
    apply mem_union_right
    by_contra he
    have hh : insert x t ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub), ?_⟩
      rw [coe_insert]
      exact hc.insert (fun y hy hxy => ⟨hxy, fun had => he (mem_biUnion.mpr
        ⟨y,hy,(G.mem_neighborFinset _ _).mpr had.symm⟩)⟩)
    exact (Nat.not_succ_le_self _) ((card_insert_of_notMem h) ▸ hm _ hh : t.card+1 ≤ t.card)
  have he : n * S.card ≤ n*t.card + t.card*(2*d) := by
    have hu : S.card ≤ t.card + ∑ x ∈ t, G.degree x :=
      (card_le_card dom).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_biUnion_le))
    refine (Nat.mul_le_mul_left n hu).trans ?_
    rw [mul_add,mul_sum]
    refine Nat.add_le_add le_rfl ?_
    calc
      _ ≤ ∑ _x ∈ t, 2*d := by
        exact sum_le_sum fun v hv => le_of_not_gt fun h =>
          (mem_sdiff.mp (sub hv)).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      _ = _ := by simp
  refine ⟨t,hc,?_⟩
  change n^2 ≤ (2*n+4*d)*t.card
  linarith only [Nat.mul_le_mul_left n large,he]

theorem ratio_from_edges {b : ℕ}
    (h : (∑ x, G.degree x)^2 ≤ b * (Fintype.card V)^3) : Ratio G (4*b+2) := by
  classical
  obtain ⟨t,hc,he⟩ := independence_average G
  let n := Fintype.card V
  let d := ∑ x, G.degree x
  have hd : d ≤ n^2 := by
    calc
      _ ≤ ∑ _v : V, n := sum_le_sum fun v _ => (G.degree_lt_card_verts v).le
      _ = _ := by simp [n,pow_two]
  refine ⟨t,hc,?_⟩
  change d ≤ (4*b+2)*t.card*n
  by_cases hn : n = 0
  · simp [hn] at hd
    omega
  change n^2 ≤ (2*n+4*d)*t.card at he
  change d^2 ≤ b*n^3 at h
  apply le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
  calc
    _ ≤ d*((2*n + 4*d)*t.card) := Nat.mul_le_mul_left _ he
    _ = (2*n*d + 4*d^2)*t.card := by ring
    _ ≤ (2*n*n^2 + 4*(b*n^3))*t.card := Nat.mul_le_mul_right _
      (Nat.add_le_add (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ h))
    _ = _ := by ring

/-- In particular, a quadratic bound on squared average degree implies
Ramsey size linearity. -/
theorem extremal_linear [Fintype U] {F : SimpleGraph U} (b : ℕ)
    (test : ∀ (X : Type) [Fintype X] (B : SimpleGraph X) [DecidableRel B.Adj],
      ¬F.IsContained B → (∑ v, B.degree v)^2 ≤ b * (Fintype.card X)^3) :
    IsRamseySizeLinear F :=
  ratio_linear (4*b+2) fun X _ B _ hf => ratio_from_edges (test X B hf)

end Ramsey567.Scales

namespace Ramsey567.Scales
open SimpleGraph Erdos567 Finset
variable {U : Type} [Fintype U] {F : SimpleGraph U}

/-- Restrict both the target degree profile and the host simultaneously. -/
def HardTest (F : SimpleGraph U) (r A s b : ℕ) :=
  ∃ c : ℕ, 0 < c ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    (∀ v, 0 < H.degree v) → (∀ v, A * H.edgeSet.ncard ^ s ≤ H.degree v ^ r) →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      c * H.edgeSet.ncard ≤ Fintype.card V → ¬ F.IsContained G →
      ¬Ratio G (4*b+2) → b * (Fintype.card V)^3 < (∑ x, G.degree x)^2 →
      H.IsContained Gᶜ

theorem hard_iff (r A s b : ℕ) : DenseTest F r A s ↔ HardTest F r A s b := by
  classical
  constructor
  · rintro ⟨c,hc,test⟩
    exact ⟨c,hc,fun n H _ h d V _ G _ sz free _ _ => test n H h d V G sz free⟩
  rintro ⟨c,hc,test⟩
  let L := 64*(4*b+2)+8
  let C := L+2*c
  refine ⟨C, by unfold C; omega, ?_⟩
  intro n H i h hd V vf G sz free
  let m := H.edgeSet.ncard
  by_cases hm : m = 0
  · have hn := order_le h
    change Fintype.card (Fin n) ≤ 2*m at hn
    rw [hm,Fintype.card_fin] at hn
    have hz : n = 0 := by omega
    subst n
    exact ⟨⟨⟨Fin.elim0, fun {x} => Fin.elim0 x⟩, fun {x} => Fin.elim0 x⟩⟩
  have hn : 0 < Fintype.card V :=
    lt_of_lt_of_le (Nat.mul_pos (by unfold C; omega) (Nat.pos_of_ne_zero hm)) sz
  refine ratio_at_scale (c := 4*b+2) hn ?_ rfl free h
    ((Nat.mul_le_mul_right _ (show L ≤ C by unfold C; omega)).trans sz)
  intro X xf B bi _ hs hf fail
  by_contra hr
  have heavy : b * (Fintype.card X)^3 < (∑ x, B.degree x)^2 :=
    lt_of_not_ge (fun he => hr (ratio_from_edges he))
  have sz' := (Nat.mul_le_mul_right m (show 2*c ≤ C by unfold C; omega)).trans sz
  rw [mul_assoc] at sz'
  exact fail (test n H h hd X B (by change c*m ≤ _; omega) hf hr heavy)

theorem K33_hard (A b : ℕ) : IsRamseySizeLinear K33 ↔ HardTest K33 3 A 1 b :=
  (K33_reduction A).trans (hard_iff _ _ _ _)

theorem cube_hard (A b : ℕ) : IsRamseySizeLinear Q3 ↔ HardTest Q3 5 A 2 b :=
  (cube_dense A).trans (hard_iff _ _ _ _)

end Ramsey567.Scales

namespace Ramsey567.Scales
open SimpleGraph Finset
variable {U V : Type} [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Passing from average degree to minimum degree costs only a factor two. -/
theorem ratio_from_minimum (c : ℕ)
    (test : ∀ (X : Type) [Fintype X] [Nonempty X] (B : SimpleGraph X) [DecidableRel B.Adj],
      ¬F.IsContained B → ∃ t : Finset X, Bᶜ.IsClique t ∧ ∃ x, B.degree x ≤ c*t.card)
    (free : ¬F.IsContained G) : Ratio G (2*c) := by
  classical
  let I := univ.filter fun t : Finset V => Gᶜ.IsClique t
  have he : ∅ ∈ I := mem_filter.mpr ⟨mem_univ _, by simp⟩
  obtain ⟨T,hT,maximal⟩ := exists_max_image I Finset.card ⟨_,he⟩
  refine ⟨T,(mem_filter.mp hT).2,?_⟩
  by_contra! h
  let d := c*T.card
  have hh : d*(univ : Finset V).card + d*(univ : Finset V).card < Rect.count G univ univ := by
    have eq (x) : Rect.nbr G univ x = G.neighborFinset x := by ext; simp
    rw [card_univ]
    simp only [Rect.count,Rect.deg,eq]
    unfold d
    convert h using 1
    · ring
    · rfl
  obtain ⟨s,_,t,_,⟨v,hv⟩,_,left,right,_⟩ := Rect.prune G hh
  let A := s ∪ t
  let f (x : ↥A) := x.val
  let B := G.comap f
  letI : Nonempty ↥A := ⟨⟨v,mem_union_left _ hv⟩⟩
  have hi : Function.Injective f := Subtype.val_injective
  have hf : ¬ F.IsContained B := fun h => free (h.trans (comap_mono G hi).1)
  obtain ⟨J,hj,x,hx⟩ := test ↥A B hf
  have hcl : Gᶜ.IsClique (↑(J.image f) : Set V) := by
    intro a ha b hb ne
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    exact ⟨ne,(hj hy hz (fun h => ne (congrArg f h))).2⟩
  have hc := maximal (J.image f) (mem_filter.mpr ⟨mem_univ _,hcl⟩)
  rw [card_image_of_injective _ hi] at hc
  have low : d < Rect.deg G A (f x) := by
    rcases mem_union.mp x.property with hs|ht
    · exact lt_of_lt_of_le (left x.val hs) (card_le_card (filter_subset_filter _ subset_union_right))
    · exact lt_of_lt_of_le (right x.val ht) (card_le_card (filter_subset_filter _ subset_union_left))
  have sub : Rect.nbr G A (f x) ⊆ (B.neighborFinset x).image f := by
    intro y hy
    obtain ⟨hy,e⟩ := (Rect.mem G).mp hy
    exact mem_image.mpr ⟨⟨y,hy⟩,(B.mem_neighborFinset x _).mpr e,rfl⟩
  have high : Rect.deg G A (f x) ≤ B.degree x := (card_le_card sub).trans card_image_le
  exact low.not_ge (high.trans (hx.trans (Nat.mul_le_mul_left c hc)))

theorem minimum_linear [Fintype U] (c : ℕ)
    (test : ∀ (X : Type) [Fintype X] [Nonempty X] (B : SimpleGraph X) [DecidableRel B.Adj],
      ¬F.IsContained B → ∃ t : Finset X, Bᶜ.IsClique t ∧ ∃ x, B.degree x ≤ c*t.card) :
    IsRamseySizeLinear F :=
  ratio_linear (2*c) fun _ _ _ _ free => ratio_from_minimum c test free

end Ramsey567.Scales

namespace Ramsey567.Scales
open SimpleGraph Finset
variable {U V : Type} [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every set much larger than the independence number induces large average degree.
For vertex neighborhoods the count is twice the triangle count at the vertex. -/
theorem subset_dense {b : ℕ} (S : Finset V)
    (tiny : ∀ t : Finset V, Gᶜ.IsClique t → (4*b+2)*t.card < S.card) :
    b*S.card < cross G S S := by
  classical
  let f (x : ↥S) := x.val
  let B := G.comap f
  have hi : Function.Injective f := Subtype.val_injective
  obtain ⟨J,hj,he⟩ := independence_average B
  have hcl : Gᶜ.IsClique (↑(J.image f) : Set V) := by
    intro a ha b hb ne
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    exact ⟨ne,(hj hy hz (fun h => ne (congrArg f h))).2⟩
  have hc := tiny (J.image f) hcl
  rw [card_image_of_injective _ hi] at hc
  have degree (x : ↥S) : B.degree x = (nbr G S x.val).card := by
    have eq : B.neighborFinset x = univ.filter (fun y => B.Adj x y) := by ext; simp
    rw [← B.card_neighborFinset_eq_degree,eq,card_filter]
    unfold nbr
    rw [card_filter]
    exact sum_attach S (fun y => if G.Adj x.val y then (1:ℕ) else 0)
  rw [Fintype.card_coe] at he
  have sum : (∑ x, B.degree x) = cross G S S := by
    simp_rw [degree]
    exact sum_attach S (fun x => (nbr G S x).card)
  rw [sum] at he
  have hp := Nat.mul_lt_mul_of_pos_left hc (show 0 < S.card by omega)
  by_contra! h
  linarith only [he,hp,Nat.mul_le_mul_right J.card h]

private lemma core_graph {c : ℕ} (free : ¬F.IsContained G)
    (large : ¬Ratio G (4*(4*c+2)+2)) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (B : SimpleGraph X) (_ : DecidableRel B.Adj),
      ¬F.IsContained B ∧ ∀ x, c*Fintype.card X < B.degree x ^ 2 ∧
      ∀ t : Finset X, Bᶜ.IsClique t → (4*c+2)*t.card < B.degree x := by
  classical
  let n := Fintype.card V
  let D := ∑ x, G.degree x
  have hD : (4*c+2)*n^3 < D^2 := lt_of_not_ge fun h => large (ratio_from_edges h)
  have dn : 0 < D := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at hD
    simp at hD
  have nn : 0 < n := by
    by_contra! hz
    haveI : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
    simp [D] at dn
  let d := (D-1)/(2*n)
  have lo : d*(2*n) < D := lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  have hh : d*(univ : Finset V).card + d*(univ : Finset V).card < Rect.count G univ univ := by
    have eq (x) : Rect.nbr G univ x = G.neighborFinset x := by ext; simp
    rw [card_univ]
    simp only [Rect.count,Rect.deg,eq]
    change d*n+d*n < D
    linarith only [lo]
  obtain ⟨s,_,t,_,⟨v,hv⟩,_,left,right,_⟩ := Rect.prune G hh
  let A := s ∪ t
  let f (x : ↥A) := x.val
  let B := G.comap f
  letI : Nonempty ↥A := ⟨⟨v,mem_union_left _ hv⟩⟩
  have hi : Function.Injective f := Subtype.val_injective
  have hf : ¬ F.IsContained B := fun h => free (h.trans (comap_mono G hi).1)
  refine ⟨↥A,inferInstance,inferInstance,B,inferInstance,hf,fun x => ?_⟩
  have low : d < Rect.deg G A (f x) := by
    rcases mem_union.mp x.property with hs|ht
    · exact lt_of_lt_of_le (left x.val hs) (card_le_card (filter_subset_filter _ subset_union_right))
    · exact lt_of_lt_of_le (right x.val ht) (card_le_card (filter_subset_filter _ subset_union_left))
  have sub : Rect.nbr G A (f x) ⊆ (B.neighborFinset x).image f := by
    intro y hy
    obtain ⟨hy,e⟩ := (Rect.mem G).mp hy
    exact mem_image.mpr ⟨⟨y,hy⟩,(B.mem_neighborFinset x _).mpr e,rfl⟩
  have high : Rect.deg G A (f x) ≤ B.degree x := (card_le_card sub).trans card_image_le
  have lb : D ≤ B.degree x * (2*n) := by
    have he := (Nat.div_lt_iff_lt_mul (show 0 < 2*n by omega)).mp (low.trans_le high)
    omega
  constructor
  · rw [Fintype.card_coe]
    have ha : A.card ≤ n := card_le_univ _
    apply lt_of_le_of_lt (Nat.mul_le_mul_left c ha)
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 4*n^2 by omega)
    have h1 := Nat.pow_le_pow_left lb 2
    linarith only [h1,hD,Nat.zero_le (n^3)]
  · intro J hj
    have hcl : Gᶜ.IsClique (↑(J.image f) : Set V) := by
      intro a ha b hb ne
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
      exact ⟨ne,(hj hy hz (fun h => ne (congrArg f h))).2⟩
    have nope : (4*(4*c+2)+2)*(J.image f).card*n < D :=
      lt_of_not_ge fun h => large ⟨_,hcl,h⟩
    rw [card_image_of_injective _ hi] at nope
    by_contra! h
    linarith only [nope,lb,Nat.mul_le_mul_right n h,Nat.zero_le (J.card*n),
      Nat.zero_le (c*J.card*n)]

/-- Necessary simultaneous conditions on a forbidden-free graph if linearity
fails. All sufficiently large sets, in particular every neighborhood, are dense. -/
theorem obstruction [Fintype U] (h : ¬IsRamseySizeLinear F) (c : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (B : SimpleGraph X) (_ : DecidableRel B.Adj),
    ¬F.IsContained B ∧ ∀ x, c*Fintype.card X < B.degree x ^ 2 ∧
      (∀ t : Finset X, Bᶜ.IsClique t → (4*c+2)*t.card < B.degree x) ∧
      ∀ S : Finset X, B.degree x ≤ S.card → c*S.card < cross B S S := by
  classical
  have no := mt (ratio_linear (F := F) (4*(4*c+2)+2)) h
  push Not at no
  obtain ⟨V,i,G,j,free,large⟩ := no
  obtain ⟨X,xf,xn,B,bi,hf,loc⟩ := core_graph (F := F) (G := G) (fun ⟨x⟩ => free.false x) large
  refine ⟨X,xf,xn,B,bi,hf,fun x => ⟨(loc x).1,(loc x).2,?_⟩⟩
  intro S hs
  exact subset_dense S fun t ht => ((loc x).2 t ht).trans_le hs

end Ramsey567.Scales

/-! ## Additive lifts of affine caps -/

namespace Ramsey567.Additive
open SimpleGraph Erdos567 LinearMap Module Submodule
variable {K E V : Type} [Field K] [AddCommGroup E] [Module K E]

def Cap (K : Type) [Field K] [Module K E] (p : V → E) :=
  ∀ x y z, p x ≠ p y → p x ≠ p z → p y ≠ p z →
    LinearIndependent K ![p y - p x, p z - p x]

/-- An affine quadric which has no isotropic chord is a cap.
Multiple labels above the same base point are allowed. -/
theorem paraboloid (p : V → E) (Q : LinearMap.BilinForm K E) (L : E →ₗ[K] K)
    (onQ : ∀ x, Q (p x) (p x) = L (p x))
    (chord : ∀ x y, p x ≠ p y → Q (p y - p x) (p y - p x) ≠ 0) : Cap K p := by
  intro x y z hxy hxz hyz
  let u := p y - p x
  let v := p z - p x
  let D : E →ₗ[K] K := L - (Q (p x) + Q.flip (p x))
  have du (a : V) : D (p a - p x) = Q (p a - p x) (p a - p x) := by
    have flip (x y : E) : Q.flip x y = Q y x := rfl
    simp only [D,LinearMap.sub_apply,LinearMap.add_apply,flip,map_sub,onQ]
    abel
  have no (c : K) (h : v = c • u) : False := by
    have hu : D u = Q u u := du y
    have hv : D v = Q v v := du z
    simp only [h,map_smul,hu,LinearMap.smul_apply,smul_eq_mul] at hv
    have alt : c*(1-c) = 0 := by
      apply mul_right_cancel₀ (chord x y hxy)
      change c*(1-c)*Q u u = _
      rw [zero_mul]
      linear_combination hv
    rcases mul_eq_zero.mp alt with h0|h1
    · rw [h0,zero_smul] at h
      exact hxz (sub_eq_zero.mp h).symm
    · rw [← sub_eq_zero.mp h1,one_smul] at h
      exact hyz (sub_left_inj.mp h).symm
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  rw [Fin.sum_univ_two] at hf
  change f 0 • u + f 1 • v = 0 at hf
  by_cases h1 : f 1 = 0
  · rw [h1,zero_smul,add_zero] at hf
    have h0 := (smul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr hxy.symm)
    fin_cases i <;> assumption
  · have hv : f 1 • v = -(f 0 • u) := eq_neg_of_add_eq_zero_right hf
    exfalso
    apply no (-(f 1)⁻¹ * f 0)
    calc
      v = (f 1)⁻¹ • (f 1 • v) := (inv_smul_smul₀ h1 v).symm
      _ = _ := by rw [hv,mul_smul,neg_smul,smul_neg]

theorem free [FiniteDimensional K E] {G : SimpleGraph V} (p : V → E) (a : V → K)
    (inj : Function.Injective (fun x => (p x,a x))) (cap : Cap K p)
    (dim : finrank K E ≤ 3) (B : LinearMap.BilinForm K E) (nd : B.Nondegenerate)
    (edge : ∀ x y, G.Adj x y → B (p x) (p y) = a x + a y) :
    ¬ K33.IsContained G := by
  intro h
  obtain ⟨f,g,hf,hg,he⟩ := k33_iff.mp h
  have distinct (s : Fin 3 → V) (hs : Function.Injective s) (w)
      (hw : ∀ i, G.Adj (s i) w) {i j : Fin 3} (ne : i ≠ j) : p (s i) ≠ p (s j) := by
    intro eq
    have h1 := edge _ _ (hw i)
    rw [eq] at h1
    exact ne (hs (inj (Prod.ext eq (add_right_cancel (h1.symm.trans (edge _ _ (hw j)))))))
  let ds (s : Fin 3 → V) : Fin 2 → E :=
    ![p (s 1) - p (s 0), p (s 2) - p (s 0)]
  have li (s : Fin 3 → V) (hs : Function.Injective s) (w)
      (hw : ∀ i, G.Adj (s i) w) : LinearIndependent K (ds s) :=
    cap _ _ _ (distinct s hs w hw (by decide : (0:Fin 3) ≠ 1))
      (distinct s hs w hw (by decide : (0:Fin 3) ≠ 2))
      (distinct s hs w hw (by decide : (1:Fin 3) ≠ 2))
  have ei (i j) : B (p (f i) - p (f 0)) (p (g j) - p (g 0)) = 0 := by
    simp only [map_sub,LinearMap.sub_apply,edge _ _ (he _ _)]
    abel
  have orth (i j) : B (ds f i) (ds g j) = 0 := by
    fin_cases i <;> fin_cases j
    · exact ei 1 1
    · exact ei 1 2
    · exact ei 2 1
    · exact ei 2 2
  let X := Submodule.span K (Set.range (ds f))
  let Y := Submodule.span K (Set.range (ds g))
  have dx : finrank K X = 2 := (finrank_span_eq_card
    (li f hf (g 0) (fun i => he i 0))).trans (Fintype.card_fin _)
  have dy : finrank K Y = 2 := (finrank_span_eq_card
    (li g hg (f 0) (fun j => (he 0 j).symm))).trans (Fintype.card_fin _)
  have sub : Y ≤ B.orthogonal X := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    have ker : X ≤ LinearMap.ker (B.flip (ds g j)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact orth i j
    exact fun _ hx => ker hx
  have le := Submodule.finrank_mono sub
  rw [LinearMap.BilinForm.finrank_orthogonal nd X] at le
  omega

end Ramsey567.Additive

namespace Ramsey567.Additive
open SimpleGraph Finset
variable {E V W : Type} [Field E] [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj]

/-- For a similarity block one may scale the labels so that the bilinear
pairing has this form. Then the constant sheet induces at most a matching. -/
theorem constant_sheet (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (u p a : V → E) (inj : Function.Injective (fun x => (p x,a x)))
    (edge : ∀ x y, G.Adj x y →
      u x * σ (p y) + σ (u x) * p y + nm σ (u x)*nm σ (p y) = a x + a y)
    (S : Finset V) (w : E) (hw : w+w = -1) (hs : ∀ x ∈ S, a x = w) :
    ∃ t : Finset V, Gᶜ.IsClique t ∧ S.card ≤ 2*t.card := by
  have eq (x) (hx : x ∈ S) (y) (hy : y ∈ S) (h : G.Adj x y) :
      u x * σ (p y) = -1 := by
    have e := edge x y h
    rw [hs x hx,hs y hy,hw] at e
    unfold nm at e
    have he : nm σ (1 + u x * σ (p y)) = 0 := by
      simp only [nm,map_add,map_mul,map_one,hσ]
      linear_combination e
    have hh : 1 + u x * σ (p y) = 0 := by
      rcases mul_eq_zero.mp he with h|h
      · exact h
      · exact σ.injective (by rw [h,map_zero])
    exact eq_neg_of_add_eq_zero_right hh
  apply half S
  intro x hx y hy z hz hxy hxz
  have h1 := eq x hx y hy hxy
  have h2 := eq x hx z hz hxz
  have hu : u x ≠ 0 := by
    intro he
    rw [he,zero_mul] at h1
    exact neg_ne_zero.mpr one_ne_zero h1.symm
  have hp := σ.injective (mul_left_cancel₀ hu (h1.trans h2.symm))
  exact inj (Prod.ext hp ((hs y hy).trans (hs z hz).symm))

theorem similarity_pack (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (u p a : V → E) (inj : Function.Injective (fun x => (p x,a x)))
    (edge : ∀ x y, G.Adj x y →
      u x * σ (p y) + σ (u x) * p y + nm σ (u x)*nm σ (p y) = a x + a y)
    (S : Finset V) (w : E) (hw : w+w = -1) (hs : ∀ x ∈ S, a x = w)
    (d : ∀ v, G.degree v ≤ S.card)
    (pos : ∀ x, 0 < H.degree x) (cheap : 6*H.edgeSet.ncard ≤ Fintype.card V) :
    H.IsContained Gᶜ := by
  obtain ⟨t,ht,sz⟩ := constant_sheet (G := G) σ hσ u p a inj edge S w hw hs
  apply pack pos d ht
  have h : 4*H.edgeSet.ncard < Fintype.card V + 1 - 2*H.edgeSet.ncard := by omega
  calc
    _ ≤ 2*H.edgeSet.ncard*(2*t.card) := Nat.mul_le_mul_left _ sz
    _ = t.card * (4*H.edgeSet.ncard) := by ring
    _ ≤ (t.card+1) * (4*H.edgeSet.ncard) := Nat.mul_le_mul_right _ (by omega)
    _ < _ := Nat.mul_lt_mul_of_pos_left h (by omega)

end Ramsey567.Additive

/-! ## Converting uniform density into clique witnesses by sampling -/

namespace Ramsey567.Containers
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def Shrinks (G : SimpleGraph V) [DecidableRel G.Adj] (k d : ℕ) :=
  ∀ s : Finset V, k < s.card → ∃ x ∈ s,
    s.card ≤ d * (Scales.nbr G s x).card

private lemma branch (n r : ℕ) : n^(r+1) + n^r ≤ (n+1)^(r+1) := by
  calc
    _ = n^r*(n+1) := by ring
    _ ≤ (n+1)^r*(n+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := (pow_succ _ _).symm

/-- A deterministic independent-set cover. At most r high-degree queries
can return yes along a branch. No quasirandomness of the graph is required. -/
theorem cover {k d : ℕ} (hd : 0 < d) (dense : Shrinks G k d)
    (s : Finset V) (r : ℕ) (bound : s.card*(d-1)^r ≤ k*d^r) :
    ∃ C : Finset (Finset V), C.card ≤ (s.card+1)^r ∧
      (∀ U ∈ C, U.card ≤ k+r) ∧
      ∀ I : Finset V, I ⊆ s → Gᶜ.IsClique I → ∃ U ∈ C, I ⊆ U := by
  classical
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    by_cases small : s.card ≤ k
    · refine ⟨{s}, by rw [card_singleton]; exact Nat.succ_le_of_lt (by positivity), ?_, ?_⟩
      · intro U hU
        rw [mem_singleton.mp hU]
        omega
      · exact fun _ h _ => ⟨s,mem_singleton_self _,h⟩
    obtain ⟨x,hx,big⟩ := dense s (by omega)
    cases r with
    | zero => simp [small] at bound
    | succ r =>
      let N := Scales.nbr G s x
      let S := (s.erase x) \ N
      have hN : N ⊆ s.erase x := by
        intro y hy
        obtain ⟨hy,e⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨e.ne.symm,hy⟩
      have he : s.erase x ⊂ s := erase_ssubset hx
      have he' : S ⊂ s := Finset.ssubset_of_subset_of_ssubset sdiff_subset he
      have h1 := card_erase_lt_of_mem hx
      have h2 := card_lt_card he'
      have hs : S.card*d ≤ s.card*(d-1) := by
        have hcard : S.card + N.card + 1 = s.card := by
          unfold S
          rw [card_sdiff_of_subset hN, Nat.sub_add_cancel (card_le_card hN),card_erase_add_one hx]
        change s.card ≤ d*N.card at big
        have ht := Nat.mul_le_mul_right d hcard.le
        rw [Nat.mul_sub, mul_one]
        apply Nat.le_sub_of_add_le
        linarith only [ht,big,Nat.zero_le d]
      have hsmall : S.card*(d-1)^r ≤ k*d^r := by
        apply le_of_mul_le_mul_right _ hd
        calc
          _ = S.card*d*(d-1)^r := by ring
          _ ≤ s.card*(d-1)*(d-1)^r := Nat.mul_le_mul_right _ hs
          _ = s.card*(d-1)^(r+1) := by ring
          _ ≤ k*d^(r+1) := bound
          _ = _ := by ring
      obtain ⟨C,hC,sc,cc⟩ := ih _ he (r+1) ((Nat.mul_le_mul_right _ h1.le).trans bound)
      obtain ⟨D,hD,sd,cd⟩ := ih _ he' r hsmall
      refine ⟨C ∪ D.image (insert x), ?_, ?_, ?_⟩
      · exact (card_union_le _ _).trans ((Nat.add_le_add
          (hC.trans (Nat.pow_le_pow_left (by omega : (s.erase x).card+1 ≤ s.card) _))
          (card_image_le.trans (hD.trans
            (Nat.pow_le_pow_left (by omega : S.card+1 ≤ s.card) _)))).trans (branch _ _))
      · intro U hU
        rcases mem_union.mp hU with hc|hd'
        · exact sc U hc
        obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hd'
        exact (card_insert_le _ _).trans (by have := sd Z hZ; omega)
      · intro I his hi
        by_cases hit : x ∈ I
        · have sub : I.erase x ⊆ S := by
            intro y hy
            obtain ⟨hne,hy⟩ := mem_erase.mp hy
            exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,his hy⟩,fun h =>
              (hi hit hy hne.symm).2 (mem_filter.mp h).2⟩
          have hg : Gᶜ.IsClique (↑(I.erase x) : Set V) :=
            fun _ hy _ hz => hi (mem_of_mem_erase hy) (mem_of_mem_erase hz)
          obtain ⟨Z,hZ,hsub⟩ := cd _ sub hg
          refine ⟨insert x Z, mem_union_right _ (mem_image_of_mem _ hZ), ?_⟩
          exact fun y hy => mem_insert.mpr (or_iff_not_imp_left.mpr
            fun he => hsub (mem_erase.mpr ⟨he,hy⟩))
        · have sub : I ⊆ s.erase x := fun y hy => mem_erase.mpr
            ⟨fun he => hit (he ▸ hy), his hy⟩
          obtain ⟨Z,hZ,hsub⟩ := cc I sub hi
          exact ⟨Z,mem_union_left _ hZ,hsub⟩

end Ramsey567.Containers

namespace Ramsey567.Containers
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V]

private lemma tail_terms (m r : ℕ) :
    (m+1)^(r+1) ≤ m^(r+1) + (r+1)*(m+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ = (m+1)^(r+1)*m + (m+1)^(r+1) := by ring
      _ ≤ (m^(r+1)+(r+1)*(m+1)^r)*m + (m+1)^(r+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) le_rfl
      _ ≤ (m^(r+1)+(r+1)*(m+1)^r)*(m+1) + (m+1)^(r+1) - m^(r+1) := by
        rw [mul_add _ m 1,mul_one]
        omega
      _ ≤ _ := Nat.sub_le_iff_le_add.mpr (le_of_eq (by ring))

private lemma block_bound (b : ℕ) : (2*b+1)^b ≤ 2*(2*b)^b := by
  cases b with
  | zero => simp
  | succ b =>
    have h := tail_terms (2*(b+1)) b
    change (2*(b+1)+1)^(b+1) ≤ 2*(2*(b+1))^(b+1)
    have h1 : 2*((b+1)*(2*(b+1)+1)^b) ≤ (2*(b+1)+1)^(b+1) := by
      rw [pow_succ,← mul_assoc,mul_comm _ (2*(b+1)+1)]
      exact Nat.mul_le_mul_right _ (by omega)
    linarith

private lemma moment_bound {s n b w : ℕ} (hb : 0 < b) (hs : s ≤ b*w) (hn : s ≤ n) :
    (2*b+1)^s * (2*b)^(n-s) ≤ 2^w * (2*b)^n := by
  apply le_of_mul_le_mul_right _ (show 0 < (2*b)^(b*w) by positivity)
  have he : (2*b)^(n-s) * (2*b)^(b*w) = (2*b)^(b*w-s) * (2*b)^n := by
    rw [← pow_add,← pow_add,show n-s+b*w = b*w-s+n by omega]
  rw [mul_assoc,he,← mul_assoc]
  calc
    _ ≤ (2*b+1)^s * (2*b+1)^(b*w-s) * (2*b)^n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = ((2*b+1)^b)^w * (2*b)^n := by rw [← pow_add,Nat.add_sub_of_le hs,pow_mul]
    _ ≤ (2*(2*b)^b)^w * (2*b)^n :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (block_bound b) w)
    _ = _ := by rw [mul_pow,← pow_mul]; ring

/-- Count a binomial moment without introducing a probability space. -/
theorem color_moment (S : Finset V) {m : ℕ} (i : Fin m) :
    (∑ f : V → Fin m, 2^(S.filter fun x => f x = i).card : ℕ) =
      (m+1)^S.card * m^(Fintype.card V - S.card) := by
  let w (v : V) (j : Fin m) := if v ∈ S ∧ j = i then (2:ℕ) else 1
  have one (f : V → Fin m) : 2^(S.filter fun x => f x = i).card = ∏ v, w v (f v) := by
    have eq : univ.filter (fun v => v ∈ S ∧ f v = i) = S.filter (fun v => f v = i) := by
      ext; simp
    unfold w
    rw [← prod_filter,eq,prod_const]
  have entry (v : V) : ∑ j : Fin m, w v j = if v ∈ S then m+1 else m := by
    by_cases h : v ∈ S
    · have eq (j : Fin m) : w v j = 1 + (if j = i then 1 else 0) := by
        by_cases e : j = i <;> simp [e,w,h]
      simp [eq,h,sum_add_distrib]
    · simp [w,h]
  simp_rw [one]
  rw [← Fintype.prod_sum w]
  simp_rw [entry]
  rw [← prod_mul_prod_compl S]
  have h1 (v) (hv : v ∈ S) : (if v ∈ S then m+1 else m) = m+1 := if_pos hv
  have h2 (v) (hv : v ∈ Sᶜ) : (if v ∈ S then m+1 else m) = m := if_neg (mem_compl.mp hv)
  rw [prod_congr rfl h1,prod_congr rfl h2,prod_const,prod_const,card_compl]

theorem thin_class (C : Finset (Finset V)) {b w t : ℕ} (hb : 0 < b)
    (size : ∀ S ∈ C, S.card ≤ b*w)
    (room : C.card * (2*b) * 2^w < 2^t) :
    ∃ U : Finset V, Fintype.card V ≤ 2*b*U.card ∧ ∀ S ∈ C, (S ∩ U).card < t := by
  classical
  let m := 2*b
  have hm : 0 < m := by unfold m; omega
  let I := C ×ˢ (univ : Finset (Fin m))
  let bad (p : Finset V × Fin m) := univ.filter (fun f : V → Fin m =>
    t ≤ (p.1.filter fun x => f x = p.2).card)
  have small (p) (hp : p ∈ I) : 2^t * (bad p).card ≤ 2^w * m^(Fintype.card V) := by
    calc
      _ = ∑ _f ∈ bad p, 2^t := by simp [Nat.mul_comm]
      _ ≤ ∑ f ∈ bad p, 2^(p.1.filter fun x => f x = p.2).card :=
        sum_le_sum fun f hf => Nat.pow_le_pow_right (by decide : 0 < 2) (mem_filter.mp hf).2
      _ ≤ ∑ f : V → Fin m, 2^(p.1.filter fun x => f x = p.2).card :=
        sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ _ := by
        rw [color_moment]
        exact moment_bound hb (size _ (mem_product.mp hp).1) (card_le_univ _)
  have few : (I.biUnion bad).card < (univ : Finset (V → Fin m)).card := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℕ)^t by omega)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    calc
      _ ≤ 2^t * ∑ p ∈ I, (bad p).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ I, 2^t * (bad p).card := mul_sum _ _ _
      _ ≤ ∑ _p ∈ I, 2^w * m^(Fintype.card V) := sum_le_sum small
      _ = (C.card*m*2^w)*m^(Fintype.card V) := by simp [I,mul_assoc]
      _ < _ := Nat.mul_lt_mul_of_pos_right room (pow_pos hm _)
  obtain ⟨f,_,h⟩ := exists_mem_notMem_of_card_lt_card few
  let A (i : Fin m) := univ.filter fun v => f v = i
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (Fin m)) (fun i => (A i).card)
    ⟨⟨0,hm⟩,mem_univ _⟩
  have sub : univ ⊆ univ.biUnion A := fun v _ => mem_biUnion.mpr
    ⟨f v,mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine ⟨A j, ?_, ?_⟩
  · rw [← card_univ]
    exact (card_le_card sub).trans (card_biUnion_le.trans
      ((sum_le_sum hj).trans (by simp [m])))
  · intro S hs
    have eq : S ∩ A j = S.filter (fun v => f v = j) := by ext; simp [A]
    rw [eq]
    exact lt_of_not_ge (fun he => h (mem_biUnion.mpr ⟨(S,j),mem_product.mpr ⟨hs,mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _,he⟩⟩))

end Ramsey567.Containers

namespace Ramsey567.Containers
open SimpleGraph Finset
variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
    [DecidableRel G.Adj]

theorem sample {k d r b w t : ℕ} (hd : 0 < d) (hb : 0 < b) (dense : Shrinks G k d)
    (steps : Fintype.card V * (d-1)^r ≤ k*d^r) (size : k+r ≤ b*w)
    (room : (Fintype.card V + 1)^r * (2*b) * 2^w < 2^t) :
    ∃ S : Finset V, Fintype.card V ≤ 2*b*S.card ∧
      ∀ I : Finset V, I ⊆ S → Gᶜ.IsClique I → I.card < t := by
  classical
  obtain ⟨C,hc,small,all⟩ := cover hd dense univ r (by simpa using steps)
  rw [card_univ] at hc
  obtain ⟨S,hs,thin⟩ := thin_class C hb (fun R hR => (small R hR).trans size)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)) room)
  refine ⟨S,hs,fun I hi hind => ?_⟩
  obtain ⟨R,hR,sub⟩ := all I (subset_univ _) hind
  exact lt_of_le_of_lt (card_le_card (subset_inter sub hi)) (thin R hR)

theorem clique_witness {k d r b w t : ℕ} (free : ¬F.IsContained G)
    (hd : 0 < d) (hb : 0 < b) (dense : Shrinks G k d)
    (steps : Fintype.card V * (d-1)^r ≤ k*d^r) (size : k+r ≤ b*w)
    (room : (Fintype.card V + 1)^r * (2*b) * 2^w < 2^t) :
    Fintype.card V < 2*b*graphRamsey F (⊤ : SimpleGraph (Fin t)) := by
  classical
  obtain ⟨S,hs,thin⟩ := sample hd hb dense steps size room
  let f (i : Fin S.card) : V := (S.equivFin.symm i).val
  have hf : Function.Injective f := Subtype.val_injective.comp S.equivFin.symm.injective
  suffices hh : S.card < graphRamsey F (⊤ : SimpleGraph (Fin t)) from
    hs.trans_lt (Nat.mul_lt_mul_of_pos_left hh (by positivity))
  by_contra! h
  have he := (threshold F _).mp h (G.comap f)
  have no : ¬ F.IsContained (G.comap f) := fun h => free (h.trans (comap_mono G hf).1)
  obtain ⟨e⟩ := he.resolve_left no
  let g (i : Fin t) := f (e i)
  have hg : Function.Injective g := hf.comp e.injective
  have sub : univ.image g ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (S.equivFin.symm (e i)).property
  have cl : Gᶜ.IsClique (↑(univ.image g) : Set V) := by
    intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have hij : (⊤ : SimpleGraph (Fin t)).Adj i j := fun h => ne (congrArg g h)
    exact ⟨ne,(e.toHom.map_rel' hij).2⟩
  have bad := thin _ sub cl
  rw [card_image_of_injective _ hg,card_univ,Fintype.card_fin] at bad
  exact (lt_irrefl _ bad)

/-- A sufficiently strong one-scale density bound also gives a disproof
using clique targets alone. The extra sampling cost is visible in the parameters. -/
theorem density_clique (F : SimpleGraph U)
    (h : ∀ c : ℕ, 0 < c → ∃ N k d r b w t : ℕ, ∃ G : SimpleGraph (Fin N),
      ∃ _ : DecidableRel G.Adj, ¬F.IsContained G ∧ 0 < d ∧ 0 < b ∧ 2 ≤ t ∧
        Shrinks G k d ∧ N * (d-1)^r ≤ k*d^r ∧ k+r ≤ b*w ∧
        (N+1)^r*(2*b)*2^w < 2^t ∧ 2*b*(c*t^2) ≤ N) : ¬ IsRamseySizeLinear F := by
  classical
  intro hl
  obtain ⟨c,hc,li⟩ := (linear_iff F).mp hl
  obtain ⟨N,k,d,r,b,w,t,G,i,free,hd,hb,ht,den,steps,size,room,sz⟩ := h c hc
  have big := clique_witness (r := r) (t := t) free hd hb den (by simpa using steps) size
    (by simpa using room)
  rw [Fintype.card_fin] at big
  let H := (⊤ : SimpleGraph (Fin t))
  have pos (v : Fin t) : 0 < H.degree v := by
    let x : Fin t := ⟨0,by omega⟩
    let y : Fin t := ⟨1,by omega⟩
    apply (H.degree_pos_iff_exists_adj v).mpr
    by_cases h : v = x
    · exact ⟨y,show v ≠ y by rw [h]; simp [x,y,Fin.ext_iff]⟩
    · exact ⟨x,h⟩
  have small : H.edgeSet.ncard ≤ t^2 := by
    have he : 2*H.edgeSet.ncard ≤ t^2 := by
      rw [← degree_mass H]
      calc
        _ ≤ ∑ _v : Fin t, Fintype.card (Fin t) :=
          sum_le_sum fun v _ => (H.degree_lt_card_verts v).le
        _ = _ := by simp [pow_two]
    omega
  have hr := (threshold F H).mpr
    (fun C => or_iff_not_imp_left.mpr (li _ H pos C))
  exact big.not_ge ((Nat.mul_le_mul_left (2*b)
    (hr.trans (Nat.mul_le_mul_left c small))).trans sz)

end Ramsey567.Containers

namespace Ramsey567.Containers
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma delete_max {S : Finset V} (hp : 2 ≤ S.card) (d : ℕ)
    (small : d * Scales.cross G S S < S.card^2) :
    ∃ x ∈ S, d * Scales.cross G (S.erase x) (S.erase x) < (S.erase x).card^2 := by
  obtain ⟨x,hx,maximal⟩ := exists_max_image S (Rect.deg G S) (card_pos.mp (by omega))
  have large : Rect.count G S S ≤ S.card * Rect.deg G S x :=
    (sum_le_sum maximal).trans (by simp)
  have he : Rect.count G S S = 2 * Rect.deg G S x + Rect.count G (S.erase x) (S.erase x) := by
    have same : Rect.nbr G (S.erase x) x = Rect.nbr G S x := by
      ext y
      simp only [Rect.mem,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
    rw [Rect.remove G hx, Rect.flip G (S.erase x) S, Rect.remove G hx]
    unfold Rect.deg
    rw [same]
    omega
  change d * Rect.count G S S < S.card^2 at small
  refine ⟨x,hx,?_⟩
  change d * Rect.count G (S.erase x) (S.erase x) < (S.erase x).card^2
  have card := card_erase_add_one hx
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le S.card)
  have h1 := Nat.mul_le_mul_right d large
  have h2 := Nat.mul_le_mul_left (S.card-2) small.le
  have h3 := congrArg (fun z => d*S.card*z) he
  have h4 : S.card-2+2 = S.card := Nat.sub_add_cancel hp
  have h5 : S.card * (d*Rect.count G (S.erase x) (S.erase x)) ≤
      (S.card-2)*(d*Rect.count G S S) := by
    have e := congrArg (fun z => z*(d*Rect.count G S S)) h4
    linarith only [h1,h3,e]
  refine lt_of_le_of_lt (h5.trans h2) ?_
  generalize S.card - 2 = a at h4 ⊢
  rw [show (S.erase x).card = a+1 by omega,← h4]
  nlinarith

theorem shrink_from_size {k d : ℕ} (hk : 0 < k)
    (dense : ∀ S : Finset V, S.card = k → k^2 ≤ d*Scales.cross G S S) :
    Shrinks G k d := by
  classical
  intro s hs
  by_contra! h
  have ne : s.Nonempty := card_pos.mp (by omega)
  have bad : d * Scales.cross G s s < s.card^2 := by
    unfold Scales.cross
    rw [mul_sum]
    calc
      _ < ∑ _v ∈ s, s.card := sum_lt_sum_of_nonempty ne h
      _ = _ := by simp [pow_two]
  let L := s.powerset.filter fun S => k ≤ S.card ∧ d * Scales.cross G S S < S.card^2
  obtain ⟨S,hS,minimal⟩ := exists_min_image L Finset.card
    ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hs.le,bad⟩⟩
  obtain ⟨sub,lo,he⟩ := mem_filter.mp hS
  have hgt : k < S.card := by
    by_contra! hle
    have eq := le_antisymm hle lo
    exact he.not_ge (by simpa only [eq] using dense S eq)
  obtain ⟨x,hx,hbad⟩ := delete_max (G := G) (S := S) (by omega) d he
  have hsize := card_erase_add_one hx
  exact (card_erase_lt_of_mem hx).not_ge (minimal _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset x S).trans (mem_powerset.mp sub)), by omega,hbad⟩))

end Ramsey567.Containers

namespace Ramsey567.Containers
open SimpleGraph Finset
variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
    [DecidableRel G.Adj]

/-- A one-scale density obstruction transfers to a clique obstruction,
with an explicit logarithmic loss. L is any positive binary length of N. -/
theorem compare_cliques {k d L : ℕ} (free : ¬F.IsContained G)
    (hk : 0 < k) (kn : k ≤ Fintype.card V) (hd : 0 < d)
    (hl : 0 < L) (length : Fintype.card V < 2^L)
    (dense : ∀ S : Finset V, S.card = k → k^2 ≤ d*Scales.cross G S S) :
    ∃ t : ℕ, 2 ≤ t ∧ Fintype.card V * t^2 <
      (216*k*d*L^2) * graphRamsey F (⊤ : SimpleGraph (Fin t)) := by
  classical
  let r := d*L
  let w := r*L
  have hr : 0 < r := Nat.mul_pos hd hl
  have hw : 0 < w := Nat.mul_pos hr hl
  have we : w = d*L^2 := by unfold w r; ring
  by_cases hs : w ≤ k
  · let b := k/w+1
    have hbw : b*w ≤ 2*k := by
      unfold b
      rw [add_mul,one_mul]
      have h := Nat.div_mul_le_self k w
      omega
    let B := b+1
    have bp : 0 < B := Nat.succ_pos _
    have actual : k+r ≤ B*w := by
      have hrw : r ≤ w := Nat.le_mul_of_pos_right _ hl
      have he : k < b*w := (Nat.div_lt_iff_lt_mul hw).mp (by unfold b; omega)
      unfold B
      rw [add_mul,one_mul]
      omega
    have bl : B*w ≤ 3*k := by unfold B; rw [add_mul,one_mul]; omega
    have amp := Scales.amplify (d-1) 1 d L hd (by omega)
    rw [show d-1+1 = d by omega] at amp
    have steps : Fintype.card V * (d-1)^r ≤ k*d^r :=
      (Nat.mul_le_mul_right _ length.le).trans (amp.trans (Nat.le_mul_of_pos_left _ hk))
    have Lw : L ≤ w := Nat.le_mul_of_pos_left _ hr
    have size : B ≤ 2 * 2^L := by
      have := Nat.div_le_self k w
      unfold B b
      omega
    have room : (Fintype.card V+1)^r * (2*B) * 2^w < 2^(6*w) := by
      have l1 : (Fintype.card V+1)^r ≤ 2^w := by
        unfold w
        rw [mul_comm r,pow_mul 2 L r]
        exact Nat.pow_le_pow_left length r
      have l2 : 2*B ≤ 2^(3*w) := by
        calc
          _ ≤ 2*(2*2^L) := Nat.mul_le_mul_left _ size
          _ = 2^(L+2) := by ring
          _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      calc
        _ ≤ 2^w * 2^(3*w) * 2^w := Nat.mul_le_mul_right _ (Nat.mul_le_mul l1 l2)
        _ = 2^(w+3*w+w) := by rw [pow_add,pow_add]
        _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
    have big := clique_witness free hd bp (shrink_from_size hk dense) steps actual room
    let R := graphRamsey F (⊤ : SimpleGraph (Fin (6*w)))
    refine ⟨6*w,by omega,?_⟩
    calc
      _ < (2*B*R)*(6*w)^2 := Nat.mul_lt_mul_of_pos_right big (by positivity)
      _ = 72*(B*w)*w*R := by ring
      _ ≤ 72*(3*k)*w*R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ bl))
      _ = _ := by unfold R; rw [we]; ring
  · have no : ∀ S : Finset V, Gᶜ.IsClique S → S.card < k := by
      intro S h
      by_contra! hle
      obtain ⟨T,ht,sz⟩ := exists_subset_card_eq hle
      have zero : Scales.cross G T T = 0 := by
        refine sum_eq_zero fun x hx => ?_
        apply card_eq_zero.mpr
        exact filter_eq_empty_iff.mpr fun y hy e => (h (ht hx) (ht hy) e.ne).2 e
      have e := dense T sz
      rw [zero,mul_zero] at e
      exact (pow_pos hk 2).not_ge e
    let e := Fintype.equivFin V
    have big : Fintype.card V < graphRamsey F (⊤ : SimpleGraph (Fin (k+1))) := by
      by_contra! h
      have f0 := (threshold F _).mp h (G.comap e.symm)
      have hf : ¬F.IsContained (G.comap e.symm) := fun h =>
        free (h.trans (comap_mono G e.symm.injective).1)
      obtain ⟨j⟩ := f0.resolve_left hf
      let g (i : Fin (k+1)) := e.symm (j i)
      have inj : Function.Injective g := e.symm.injective.comp j.injective
      have hi : Gᶜ.IsClique (↑(univ.image g) : Set V) := by
        intro x hx y hy ne
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        obtain ⟨l,_,rfl⟩ := mem_image.mp hy
        have hne : (⊤ : SimpleGraph (Fin (k+1))).Adj i l := fun he => ne (congrArg g he)
        exact ⟨ne,(j.toHom.map_rel' hne).2⟩
      have bad := no _ hi
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at bad
      omega
    refine ⟨k+1,by omega,?_⟩
    rw [mul_comm (Fintype.card V)]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left big (by positivity))
    apply Nat.mul_le_mul_right
    calc
      _ ≤ (2*k)^2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 216*k*w := by nlinarith
      _ = _ := by rw [we]; ring

end Ramsey567.Containers

namespace Ramsey567.Additive
open Finset Module Cone
variable {K E : Type} [Field K] [Fintype K] [AddCommGroup E] [Module K E]

open Classical in
/-- At infinity a tangent identity would force either a zero last column
or a binary similarity after eliminating the third coordinate. -/
theorem tangent_bound (hq : 4 < Fintype.card K)
    (u v a b : E) (d : K) (aniso : ∀ x y, x^2 - d*y^2 = 0 → x = 0 ∧ y = 0)
    (f g h l : E →ₗ[K] K)
    (twist : (h v = 0 ∧ (f v ≠ 0 ∨ g v ≠ 0)) ∨
      (h v ≠ 0 ∧ ∀ c : K, ∃ x y : K,
        let w := x • a + y • b
        let z := w - (h w / h v) • v
        d * (f z)^2 - (g z)^2 ≠ c * (x^2 - d*y^2))) :
    (univ.filter fun p : K × K =>
      let w := chart u v a b d p.1 p.2
      d * (f w)^2 - (g w)^2 + 4*d*h w*l w = 0).card ≤ 8*Fintype.card K := by
  let P : LinearMap.BilinForm K E :=
    d • f.smulRight f - g.smulRight g + (4*d) • h.smulRight l
  have diag (z : E) : P z z = d * (f z)^2 - (g z)^2 + 4*d*h z*l z := by
    simp only [P, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, smul_eq_mul]
    ring
  simp only [← diag]
  by_cases hs : ∃ x y : K, P (chart u v a b d x y) (chart u v a b d x y) ≠ 0
  · obtain ⟨x,y,hxy⟩ := hs
    exact exceptional u v a b d P hxy
  push Not at hs
  have eq := determine hq u v a b d aniso P hs
  exfalso
  rcases twist with ⟨hv,hn⟩ | ⟨hv,hn⟩
  · have e := eq 0 1 0 0
    simp only [zero_smul, one_smul, zero_add, zero_mul, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_zero, sub_zero, diag, hv, add_zero] at e
    obtain ⟨h1,h2⟩ := aniso (g v) (f v) (by linear_combination -e)
    exact hn.elim (fun h => h h2) (fun h => h h1)
  · obtain ⟨x,y,ne⟩ := hn (-(P u v + P v u))
    let w := x • a + y • b
    have e := eq 0 (-(h w / h v)) x y
    have hz : h (w - (h w / h v) • v) = 0 := by
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv,sub_self]
    change P (0 • u + w + -(h w / h v) • v) (0 • u + w + -(h w / h v) • v) = _ at e
    rw [zero_smul,zero_add,neg_smul,← sub_eq_add_neg,diag,hz,mul_zero,zero_mul,add_zero] at e
    apply ne
    rw [e]
    ring

end Ramsey567.Additive

namespace Ramsey567.Strip
open Finset SimpleGraph
variable {K V : Type} [Field K] [Fintype K]

private lemma concentrate {W : Type} [Fintype W] [Nonempty W] [DecidableEq W] (S : Finset V)
    (F : V → Finset W) (m : ℕ) (many : ∀ v ∈ S, m ≤ (F v).card) :
    ∃ a : W, S.card * m ≤ Fintype.card W * (S.filter fun v => a ∈ F v).card := by
  classical
  let R (a : W) := S.filter fun v => a ∈ F v
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun w => (R w).card) univ_nonempty
  refine ⟨a,?_⟩
  calc
    _ = ∑ _v ∈ S, m := by simp
    _ ≤ ∑ v ∈ S, (F v).card := sum_le_sum many
    _ = ∑ v ∈ S, ∑ w : W, if w ∈ F v then 1 else 0 := by simp
    _ = ∑ w : W, (R w).card := by
      rw [sum_comm]
      simp only [R, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ _w : W, (R a).card := sum_le_sum ha
    _ = _ := by simp [R]

private lemma square_fiber [DecidableEq K] (d : K) (hd : d ≠ 0) (c : K) :
    (univ.filter fun a : K => a^2*d = c).card ≤ 2 := by
  by_cases hn : ∃ a : K, a^2*d = c
  · obtain ⟨a,rfl⟩ := hn
    have s : (univ.filter fun b : K => b^2*d = a^2*d) ⊆ {a, -a} := by
      intro b hb
      have h := mul_right_cancel₀ hd (mem_filter.mp hb).2
      simpa only [mem_insert, mem_singleton] using (sq_eq_sq_iff_eq_or_eq_neg.mp h)
    exact (card_le_card s).trans (card_le_two)
  · push Not at hn
    simp [hn]

/-- Difference coordinates on any retained part of an orthogonal chart.
The two good height sets are separate, so they need not be mutually safe. -/
theorem square_window [DecidableEq K] (G : SimpleGraph V) (S : Finset V) (t d : V → K)
    (inc : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → d x + d y = (t x - t y)^2)
    (nz : ∀ x ∈ S, d x ≠ 0)
    (A B C : Finset K)
    (safe : ∀ s ∈ A, ∀ u ∈ A, ∀ r ∈ B, ∀ v ∈ B, r+v ≠ (s-u)^2)
    (safe' : ∀ s ∈ A, ∀ u ∈ A, ∀ r ∈ C, ∀ v ∈ C, r+v ≠ (s-u)^2)
    {m : ℕ} (size : Fintype.card K + m ≤ 2*(B ∪ C).card) :
    ∃ I : Finset V, I ⊆ S ∧ Gᶜ.IsClique I ∧
      S.card * m * A.card ≤ 2*(Fintype.card K)^2 * I.card := by
  classical
  let F (v : V) := univ.filter (fun a : K => a^2*d v ∈ B ∪ C)
  have many (v) (hv : v ∈ S) : m ≤ (F v).card := by
    let bad := (B ∪ C)ᶜ
    let roots (c : K) := univ.filter (fun a : K => a^2*d v = c)
    have sub : (F v)ᶜ ⊆ bad.biUnion roots := by
      intro a ha
      have hn : a^2*d v ∉ B ∪ C := fun h =>
        mem_compl.mp ha (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact mem_biUnion.mpr ⟨_,mem_compl.mpr hn,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have cnt : (F v)ᶜ.card ≤ bad.card*2 := (card_le_card sub).trans
      (card_biUnion_le.trans ((sum_le_sum (fun c _ => square_fiber (d v) (nz v hv) c)).trans
        (by simp)))
    unfold bad at cnt
    have le := card_le_univ (F v)
    have leu := card_le_univ (B ∪ C)
    rw [card_compl,card_compl] at cnt
    omega
  obtain ⟨a,ha⟩ := concentrate S F m many
  let U := S.filter (fun v => a ∈ F v)
  let L (v : V) := A.image (fun z => z - a*t v)
  have many' (v : V) (_ : v ∈ U) : A.card ≤ (L v).card :=
    le_of_eq (card_image_of_injective A (show Function.Injective (fun z => z - a*t v) from
      fun x y h => sub_left_inj.mp h)).symm
  obtain ⟨b,hb⟩ := concentrate U L A.card many'
  let T := U.filter (fun v => b ∈ L v)
  have sub : T ⊆ S := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have height (v) (h : v ∈ T) : a^2*d v ∈ B ∪ C :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).2).2
  have column (v) (h : v ∈ T) : b+a*t v ∈ A := by
    obtain ⟨s,hs,e⟩ := mem_image.mp (mem_filter.mp h).2
    rwa [← e, sub_add_cancel]
  let part (D : Finset K) := T.filter (fun v => a^2*d v ∈ D)
  have indep (D : Finset K) (sd : ∀ s ∈ A, ∀ u ∈ A, ∀ r ∈ D, ∀ v ∈ D, r+v ≠ (s-u)^2) :
      Gᶜ.IsClique (part D) := by
    intro x hx y hy ne
    obtain ⟨tx,dx⟩ := mem_filter.mp hx
    obtain ⟨ty,dy⟩ := mem_filter.mp hy
    refine ⟨ne,fun adj => sd _ (column _ tx) _ (column _ ty) _ dx _ dy ?_⟩
    rw [← mul_add,inc x (sub tx) y (sub ty) adj]
    ring
  have split : T ⊆ part B ∪ part C := by
    intro v hv
    exact mem_union.mpr ((mem_union.mp (height v hv)).imp (fun h => mem_filter.mpr ⟨hv,h⟩)
      (fun h => mem_filter.mpr ⟨hv,h⟩))
  have sz := (card_le_card split).trans (card_union_le _ _)
  have finish (D : Finset K) (sd : ∀ s ∈ A, ∀ u ∈ A, ∀ r ∈ D, ∀ v ∈ D, r+v ≠ (s-u)^2)
      (big : T.card ≤ 2*(part D).card) :
      ∃ I : Finset V, I ⊆ S ∧ Gᶜ.IsClique I ∧
        S.card * m * A.card ≤ 2*(Fintype.card K)^2 * I.card := by
    refine ⟨part D,(filter_subset _ _).trans sub,indep D sd,?_⟩
    calc
      _ ≤ Fintype.card K * U.card * A.card := Nat.mul_le_mul_right _ ha
      _ = Fintype.card K * (U.card * A.card) := by ring
      _ ≤ Fintype.card K * (Fintype.card K * T.card) := Nat.mul_le_mul_left _ hb
      _ ≤ Fintype.card K * (Fintype.card K * (2*(part D).card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ big)
      _ = _ := by ring
  by_cases e : (part B).card ≤ (part C).card
  · exact finish C safe' (by omega)
  · exact finish B safe (by omega)

end Ramsey567.Strip

/-! ## Keeping the target through a minimum degree restriction -/

namespace Ramsey567.Scales
open Finset SimpleGraph
variable {U W V : Type} [Fintype W] [Fintype V] {F : SimpleGraph U}
  {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Remove low degree vertices until half remain. The sum of *original*
degrees on the removed part is controlled by twice the deletion budget. -/
theorem reservoir {d : ℕ} (low : ∀ R : Finset V, Fintype.card V < 2*R.card →
    ∃ x ∈ R, Rect.deg G R x ≤ d) :
    ∃ L : Finset V, Fintype.card V ≤ 2*L.card ∧
      Rect.count G univ L ≤ 2*d*L.card := by
  classical
  let D := Rect.count G univ univ
  let B := univ.filter (fun R : Finset V =>
    D+2*d*R.card ≤ Rect.count G R R + 2*d*Fintype.card V)
  have bu : (univ : Finset V) ∈ B := mem_filter.mpr ⟨mem_univ _,by rw [card_univ]⟩
  obtain ⟨R,hr,minR⟩ := exists_min_image B Finset.card ⟨_,bu⟩
  have bound := (mem_filter.mp hr).2
  have small : 2*R.card ≤ Fintype.card V := by
    by_contra! h
    obtain ⟨x,hx,hd⟩ := low R h
    have le : Rect.deg G (R.erase x) x ≤ d :=
      (card_le_card (filter_subset_filter _ (erase_subset x R))).trans hd
    rw [Rect.remove G hx R,Rect.flip G (R.erase x) R,Rect.remove G hx (R.erase x)] at bound
    have e := congrArg (2*d * ·) (card_erase_add_one hx)
    rw [mul_add,mul_one] at e
    exact (card_erase_lt_of_mem hx).not_ge (minR _ (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  let L := univ \ R
  have size : L.card + R.card = Fintype.card V := by
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.sub_add_cancel (card_le_univ _)]
  have sum : Rect.count G L univ + Rect.count G R univ = D :=
    sum_sdiff (subset_univ R)
  have le : Rect.count G R R ≤ Rect.count G R univ :=
    sum_le_sum (fun x _ => card_le_card (filter_subset_filter _ (subset_univ R)))
  have eq := congrArg (2*d * ·) size
  rw [mul_add] at eq
  refine ⟨L,by omega,?_⟩
  rw [Rect.flip]
  omega

/-- All images are chosen in S, but only degrees into L are paid.
The high degree part of the target may start anywhere in S. -/
theorem reserve_miss [DecidableEq V] [Nonempty V] {j : ℕ} (L S : Finset V)
    (room : 4*Fintype.card W ≤ (L ∩ S).card)
    (pos : 0 < L.card) (big : L.card ≤ 2*(L ∩ S).card)
    (h : ∀ x, 0 < H.degree x) (fail : ¬ H.IsContained Gᶜ)
    (hd : ∀ v ∈ S, (nbr G L v).card*(4*2^j) < L.card) :
    ¬ Fits H (G.comap (fun x : ↥S => x.val)) (univ.filter fun x => j ≤ level H x) := by
  classical
  rintro ⟨p,hp,he⟩
  let R (s : Finset W) := ∃ f : W → V, Set.InjOn f s ∧
    (∀ x ∈ s, f x ∈ S) ∧ ∀ x ∈ s, ∀ y ∈ s, H.Adj x y → ¬G.Adj (f x) (f y)
  let B := univ.filter (fun s : Finset W => ¬R s)
  have nofull : ¬R univ := by
    rintro ⟨f,hi,_,hf⟩
    exact fail (fits_top.mp ⟨f, hi, hf⟩)
  obtain ⟨s, hs', hmin⟩ := exists_min_image B Finset.card
    ⟨univ, mem_filter.mpr ⟨mem_univ _, nofull⟩⟩
  have no := (mem_filter.mp hs').2
  have low : ∃ x ∈ s, H.degree x < 2^j := by
    by_contra! high
    have sub : s ⊆ univ.filter (fun x => j ≤ level H x) :=
      fun x hx => mem_filter.mpr ⟨mem_univ _,
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (h x).ne').mpr (high x hx)⟩
    exact no ⟨fun x => (p x).val, fun _ hx _ hy hxy => hp (sub hx) (sub hy) (Subtype.ext hxy),
      fun x _ => (p x).property, fun x hx y hy => he x (sub hx) y (sub hy)⟩
  obtain ⟨x,hx,hx'⟩ := low
  let a := s.erase x
  have ha : R a := by
    by_contra hn
    exact (card_erase_lt_of_mem hx).not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _, hn⟩))
  obtain ⟨f,hi,inS,hf⟩ := ha
  have hxa : x ∉ a := notMem_erase _ _
  let Y := H.neighborFinset x ∩ a
  let D (y : W) := nbr G L (f y)
  have yb : Y.card ≤ 2^j := (card_le_card inter_subset_left).trans hx'.le
  have ub : 4*(Y.biUnion D).card ≤ L.card := by
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^j by positivity)
    calc
      _ = (Y.biUnion D).card * (4*2^j) := by ring
      _ ≤ (∑ y ∈ Y, (D y).card) * (4*2^j) := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ y ∈ Y, (D y).card * (4*2^j) := sum_mul _ _ _
      _ ≤ ∑ _y ∈ Y, L.card := sum_le_sum (fun y hy => (hd _ (inS y (mem_inter.mp hy).2)).le)
      _ = Y.card * L.card := by simp
      _ ≤ 2^j * L.card := Nat.mul_le_mul_right _ yb
      _ = _ := Nat.mul_comm _ _
  have smaller := card_le_univ a
  obtain ⟨z,hz,hfree⟩ := exists_mem_notMem_of_card_lt_card
    (show (a.image f ∪ Y.biUnion D).card < (L ∩ S).card from
      lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl)) (by omega))
  have zn (y : W) (hy : y ∈ a) : z ≠ f y := fun he =>
    hfree (mem_union_left _ (mem_image.mpr ⟨y,hy,he.symm⟩))
  have za (y : W) (hy : y ∈ a) (hxy : H.Adj x y) : ¬G.Adj z (f y) := fun he =>
    hfree (mem_union_right _ (mem_biUnion.mpr ⟨y, mem_inter.mpr
      ⟨(H.mem_neighborFinset x y).mpr hxy,hy⟩,
      mem_filter.mpr ⟨(mem_inter.mp hz).1, he.symm⟩⟩))
  let g (y : W) := if y = x then z else f y
  have gx : g x = z := ite_eq_left rfl
  have gy (y) (hy : y ∈ a) : g y = f y := ite_eq_right (by rintro rfl; contradiction)
  have ex : insert x a = s := insert_erase hx
  apply no
  rw [← ex]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro u hu v hv eq
    rcases mem_insert.mp hu with eu|hu1 <;> rcases mem_insert.mp hv with ev|hv1
    · exact eu.trans ev.symm
    · subst u
      rw [gx, gy _ hv1] at eq
      exact (zn _ hv1 eq).elim
    · subst v
      rw [gy _ hu1, gx] at eq
      exact (zn _ hu1 eq.symm).elim
    · rw [gy _ hu1, gy _ hv1] at eq
      exact hi hu1 hv1 eq
  · intro u hu
    rcases mem_insert.mp hu with eu|hu1
    · rw [eu,gx]
      exact (mem_inter.mp hz).2
    · rw [gy _ hu1]
      exact inS _ hu1
  · intro u hu v hv huv
    rcases mem_insert.mp hu with eu|hu1 <;> rcases mem_insert.mp hv with ev|hv1
    · exact (huv.ne (eu.trans ev.symm)).elim
    · subst u
      rw [gx, gy _ hv1]
      exact za _ hv1 huv
    · subst v
      rw [gy _ hu1, gx]
      exact fun he => za _ hu1 huv.symm he.symm
    · rw [gy _ hu1, gy _ hv1]
      exact hf _ hu1 _ hv1 huv

end Ramsey567.Scales

namespace Ramsey567.Scales
open Finset SimpleGraph
variable {U W V : Type} [Fintype W] [Fintype V] {F : SimpleGraph U}
  {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]

def Escape (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (b k : ℕ) :=
  ∃ x, G.degree x ≤ b*k ∨ G.degree x ^ 2 ≤ b * Fintype.card V

private lemma trim_reservoir {j b k : ℕ} (size : 0 < Fintype.card V)
    (test : ∀ R : Finset V, Fintype.card V < 2*R.card →
      Escape (G.comap (fun x : ↥R => x.val)) b k)
    (small : ∀ t : Finset V, Gᶜ.IsClique t → t.card < k) :
    ∃ S L : Finset V, Fintype.card V ≤ S.card + 8*(20*b)*(k*2^j) ∧
      Fintype.card V ≤ 2*L.card ∧ ∀ x ∈ S, (nbr G L x).card * (4*2^j) < L.card := by
  classical
  let n := Fintype.card V
  let M := (range n).filter (fun t => t ≤ b*k ∨ t^2 ≤ b*n)
  obtain ⟨d,hd,top⟩ := exists_max_image M id
    ⟨0,mem_filter.mpr ⟨mem_range.mpr size,Or.inl (Nat.zero_le _)⟩⟩
  have low (R : Finset V) (big : n < 2*R.card) : ∃ v ∈ R, Rect.deg G R v ≤ d := by
    let f (z : ↥R) := z.val
    let B := G.comap f
    obtain ⟨y,hy⟩ := test R big
    have le : B.degree y ≤ d := by
      apply top (B.degree y)
      have rn : Fintype.card ↥R ≤ n := by simpa using card_le_univ R
      exact mem_filter.mpr ⟨mem_range.mpr ((B.degree_lt_card_verts y).trans_le rn),
        hy.imp_right (fun e => e.trans (Nat.mul_le_mul_left _ rn))⟩
    have sub : Rect.nbr G R (f y) ⊆ (B.neighborFinset y).image f := by
      intro z hz
      obtain ⟨hz,e⟩ := (Rect.mem G).mp hz
      exact mem_image.mpr ⟨⟨z,hz⟩,(B.mem_neighborFinset y _).mpr e,rfl⟩
    exact ⟨f y,y.property,(card_le_card sub).trans (card_image_le.trans le)⟩
  obtain ⟨L,hl,hm⟩ := reservoir low
  have count : cross G L L ≤ 2*d*L.card := by
    apply le_trans _ hm
    exact sum_le_sum_of_subset (subset_univ _)
  have dn : d ≤ (20*b)*k := by
    rcases (mem_filter.mp hd).2 with e|e
    · exact e.trans (Nat.mul_le_mul_right _ (by omega))
    by_cases hz : d = 0
    · omega
    have sz : L.card ≤ (4*(2*d)+2)*k := by
      by_contra! lt
      exact count.not_gt (subset_dense L (fun t ht =>
        (Nat.mul_le_mul_left _ (small t ht).le).trans_lt lt))
    have nbd : n ≤ 20*d*k := by
      change n ≤ 2*L.card at hl
      nlinarith only [sz,hl,Nat.mul_le_mul_right k (show 1 ≤ d from Nat.pos_of_ne_zero hz)]
    apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
    calc
      _ = d^2 := by ring
      _ ≤ b*n := e
      _ ≤ b*(20*d*k) := Nat.mul_le_mul_left _ nbd
      _ = _ := by ring
  let c := 20*b
  have hm' : Rect.count G univ L ≤ 2*(c*k)*L.card := hm.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dn))
  let T := univ.filter (fun v => L.card ≤ (nbr G L v).card*(4*2^j))
  have few : T.card ≤ 8*c*(k*2^j) := by
    apply le_of_mul_le_mul_right _ (show 0 < L.card by omega)
    calc
      _ = ∑ _v ∈ T, L.card := by simp
      _ ≤ ∑ v ∈ T, (nbr G L v).card*(4*2^j) := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ ≤ ∑ v, (nbr G L v).card*(4*2^j) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = Rect.count G univ L * (4*2^j) := (sum_mul _ _ _).symm
      _ ≤ 2*(c*k)*L.card*(4*2^j) := Nat.mul_le_mul_right _ hm'
      _ = _ := by ring
  unfold c at few
  refine ⟨univ \ T,L,?_,hl,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  · intro x hx
    exact lt_of_not_ge (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩))


theorem miss_subgraph {s : Finset W} (bad : ¬Fits H G s) (R : Finset V) :
    ¬ Fits H (G.comap (fun x : ↥R => x.val)) s := by
  rintro ⟨p,hp,he⟩
  exact bad ⟨fun x => (p x).val, fun _ hx _ hy hxy => hp hx hy (Subtype.ext hxy), he⟩

/-- At one of the dyadic cuts, the remaining target still fails to fit
even in a graph of large minimum degree compared with its order. -/
theorem order_at_scale {b D N : ℕ} (hn : 0 < N)
    (test : ∀ (X : Type) [Fintype X] (B : SimpleGraph X) [DecidableRel B.Adj],
      Fintype.card X ≤ N → N ≤ 4*Fintype.card X → ¬ F.IsContained B →
      (∀ v, B.degree v ≤ D) → ∀ U : Finset W, ¬ Fits H B U → Escape B b U.card)
    (size : Fintype.card V = N) (free : ¬ F.IsContained G) (bound : ∀ v, G.degree v ≤ D)
    (h : ∀ x, 0 < H.degree x) (hm : (512*(20*b)+32)*H.edgeSet.ncard ≤ N) :
    H.IsContained Gᶜ := by
  classical
  by_contra fail
  let c := 20*b
  let cost (j : ℕ) := 8*c*(∑ i ∈ range j, pop H i * 2^(i+1))
  have eighth (j : ℕ) : 8*cost j ≤ N := by
    unfold cost
    exact (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (8*c) (budget h j))).trans
      ((show 8*(8*c*(8*H.edgeSet.ncard)) ≤ (512*c+32)*H.edgeSet.ncard by nlinarith).trans hm)
  have hm' : 32 * H.edgeSet.ncard ≤ N :=
    (Nat.mul_le_mul_right _ (by omega : 32 ≤ 512*(20*b)+32)).trans hm
  let A (j : ℕ) := univ.filter (fun x => j ≤ level H x)
  have stages (j : ℕ) :
      ∃ (X : Type) (_ : Fintype X) (B : SimpleGraph X) (_ : DecidableRel B.Adj),
      Fintype.card X ≤ N ∧ N ≤ Fintype.card X + cost j ∧
        ¬F.IsContained B ∧ (∀ v, B.degree v ≤ D) ∧ ¬Fits H B (A j) := by
    induction j with
    | zero =>
      refine ⟨V, inferInstance, G, inferInstance, size.le, by omega, free, bound, ?_⟩
      simpa only [A,Nat.zero_le,filter_true,fits_top] using fail
    | succ j ih =>
      obtain ⟨X,i,B,b',sz,loss,hf,upper,miss⟩ := ih
      have hh := eighth j
      have live : 0 < Fintype.card X := by omega
      letI : Nonempty X := Fintype.card_pos_iff.mp live
      have up (R : Finset X) (x : ↥R) :
          (B.comap (fun z : ↥R => z.val)).degree x ≤ D := by
        let p : SimpleGraph.Copy (B.comap (fun z : ↥R => z.val)) B :=
          ⟨⟨fun z => z.val, fun e => e⟩,Subtype.val_injective⟩
        exact (p.degree_le x).trans (upper _)
      have low (R : Finset X) (big : Fintype.card X < 2*R.card) :
          Escape (B.comap (fun x : ↥R => x.val)) b (pop H j) := by
        have hc := comap_mono B (f := fun x : ↥R => x.val) Subtype.val_injective
        exact test _ _ (by simpa using (card_le_univ R).trans sz)
          (by rw [Fintype.card_coe]; omega) (fun e => hf (e.trans hc.1)) (up R) _ (miss_subgraph miss R)
      have small (t : Finset X) (ht : Bᶜ.IsClique t) : t.card < pop H j :=
        lt_of_not_ge (fun e => miss (fits_independent ht e))
      obtain ⟨S,L,hs,hl,bd⟩ := trim_reservoir (j := j+1) live low small
      change Fintype.card X ≤ S.card + 8*c*(pop H j * 2^(j+1)) at hs
      let f (v : ↥S) := v.val
      let C := B.comap f
      have hc := comap_mono B (f := f) Subtype.val_injective
      have hc1 : ¬F.IsContained C := fun e => hf (e.trans hc.1)
      have eq : cost (j+1) = cost j + 8*c*(pop H j * 2^(j+1)) := by
        unfold cost
        rw [sum_range_succ,mul_add]
      have newloss : N ≤ S.card + cost (j+1) := by omega
      refine ⟨↥S, inferInstance, C, inferInstance, by simpa using (card_le_univ S).trans sz,
        by simpa using newloss, hc1, up S, ?_⟩
      have hh' := eighth (j+1)
      have hu := card_le_univ (L ∪ S)
      have hi' := card_union_add_card_inter L S
      have ho := order_le h
      have hb : ¬ H.IsContained Bᶜ := fun e => miss (by
        obtain ⟨p,hp,he⟩ := fits_top.mpr e
        exact ⟨p,fun _ _ _ _ hxy => hp (mem_univ _) (mem_univ _) hxy,
          fun x _ y _ => he x (mem_univ _) y (mem_univ _)⟩)
      exact reserve_miss L S (by omega) (by omega) (by omega) h hb bd
  obtain ⟨X,i,B,b',_,loss,_,_,miss⟩ := stages (Fintype.card W)
  have hh := eighth (Fintype.card W)
  letI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hz : A (Fintype.card W) = ∅ := by
    exact filter_eq_empty_iff.mpr fun x _ =>
      not_le.mpr ((Nat.log_le_self _ _).trans_lt (H.degree_lt_card_verts x))
  rw [hz] at miss
  exact miss ⟨fun _ => Classical.arbitrary X,by simp,by simp⟩

end Ramsey567.Scales


namespace Ramsey567.Scales
open Finset SimpleGraph Erdos567
variable {U W V : Type} [Fintype W] [Fintype V] {F : SimpleGraph U}
  {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- At the hard sizes, the *whole target* is much smaller than every
neighborhood, and every such neighborhood has large average degree. -/
def Regime (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (b k : ℕ) :=
  ∀ x, (4*b+2)*k < G.degree x ∧ b * Fintype.card V < G.degree x ^ 2 ∧
    ∀ S : Finset V, G.degree x ≤ S.card → b*S.card < cross G S S

def Restricted (F : SimpleGraph U) (r A s b C : ℕ) :=
  ∃ c : ℕ, 0 < c ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    (∀ v, 0 < H.degree v) → (∀ v, A * H.edgeSet.ncard ^ s ≤ H.degree v ^ r) →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      c * H.edgeSet.ncard ≤ Fintype.card V → ¬ F.IsContained G →
      Regime G b n → ∀ D : ℕ, (∀ x, G.degree x ≤ D) →
      D^r ≤ C * (Fintype.card V)^(r-s) →
      (∀ i, Fintype.card V < n + D*H.degree i) → H.IsContained Gᶜ

private theorem to_restricted [Fintype U] {r A s b C : ℕ}
    (h : IsRamseySizeLinear F) : Restricted F r A s b C := by
  obtain ⟨c,hc,test⟩ := test_of_linear (r := r) (s := s) (A := A) h
  exact ⟨c,hc,fun n H _ hd h' V _ G _ sz free _ _ _ _ _ => test n H hd h' V G sz free⟩

private theorem target_power {r s b D m M n d A : ℕ}
    (hs : 0 < s) (hr : s ≤ r) (hn : 2*n ≤ M) (hp : 0 < M)
    (ub : D^r ≤ b * M^(r-s)) (hm : 2^r*b*A*m ≤ M)
    (lo : M < n + D*d) : 0 < d ∧ A*m^s ≤ d^r := by
  have large : M < 2*(D*d) := by omega
  have pos : 0 < D*d := by omega
  refine ⟨Nat.pos_of_mul_pos_left pos,?_⟩
  have bp : 0 < b := Nat.pos_of_mul_pos_right
    (lt_of_lt_of_le (pow_pos (Nat.pos_of_mul_pos_right pos) r) ub)
  apply le_of_mul_le_mul_left _ (show 0 < 2^r*b by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < M^(r-s) by positivity)
  calc
    _ ≤ M^(r-s) * (2^r*b*A*m)^s := by
      apply Nat.mul_le_mul_left
      rw [mul_pow,← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow hs.ne' _)
    _ ≤ M^(r-s) * M^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = M^r := by rw [← pow_add,Nat.sub_add_cancel hr]
    _ ≤ (2*(D*d))^r := Nat.pow_le_pow_left large.le _
    _ = 2^r*(D^r*d^r) := by rw [mul_pow, mul_pow]
    _ ≤ 2^r*((b*M^(r-s))*d^r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ub)
    _ = _ := by ring

/-- After an initial upper-degree trim, no further loss in the exponent:
use one smaller induced target when the host enters the hard range. -/
theorem screened [Fintype U] {r A s b C : ℕ} (hs : 0 < s) (hr : s ≤ r)
    {c : ℕ}
    (test : ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
      (∀ v, 0 < K.degree v) → (∀ v, A * K.edgeSet.ncard ^ s ≤ K.degree v ^ r) →
      ∀ (X : Type) [Fintype X] (B : SimpleGraph X) [DecidableRel B.Adj],
        c * K.edgeSet.ncard ≤ Fintype.card X → ¬ F.IsContained B →
        Regime B b n → ∀ d : ℕ, (∀ x, B.degree x ≤ d) →
        d^r ≤ C * (Fintype.card X)^(r-s) →
        (∀ i, Fintype.card X < n + d*K.degree i) → K.IsContained Bᶜ)
    {D : ℕ} (hn : 0 < Fintype.card V) (free : ¬ F.IsContained G)
    (bound : ∀ x, G.degree x ≤ D)
    (upper : ∀ n : ℕ, Fintype.card V ≤ 4*n → D^r ≤ C*n^(r-s))
    (h : ∀ x, 0 < H.degree x)
    (hm : (512*(20*(4*b+2))+32+4*c+4*(2^r*C*A))*H.edgeSet.ncard ≤ Fintype.card V) :
    H.IsContained Gᶜ := by
  classical
  refine order_at_scale (b := 4*b+2) hn ?_ rfl free bound h ?_
  · intro X xf B bi _ size hf hd U bad
    letI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    by_contra miss
    obtain ⟨J,ji,je,no,_⟩ := restrict_target bad
    obtain ⟨t,tbad,_,lo,_⟩ := critical no hd
    obtain ⟨K,ki,ke,fail,deg⟩ := restrict_target tbad
    have ed := ke.trans je
    have ts : t.card ≤ U.card := by simpa using card_le_univ t
    have us := (card_le_univ U).trans (order_le h)
    have tiny : 2*t.card ≤ Fintype.card X := by
      have hh := (Nat.mul_le_mul_right H.edgeSet.ncard
        (show 32 ≤ 512*(20*(4*b+2))+32+4*c+4*(2^r*C*A) by omega)).trans hm
      omega
    have tiny' : c*K.edgeSet.ncard ≤ Fintype.card X := by
      have hh := (Nat.mul_le_mul_right H.edgeSet.ncard
        (show 4*c ≤ 512*(20*(4*b+2))+32+4*c+4*(2^r*C*A) by omega)).trans hm
      rw [mul_assoc] at hh
      exact (Nat.mul_le_mul_left _ ed).trans (by omega)
    have mass : 2^r*C*A*K.edgeSet.ncard ≤ Fintype.card X := by
      have hh := (Nat.mul_le_mul_right H.edgeSet.ncard
        (show 4*(2^r*C*A) ≤ 512*(20*(4*b+2))+32+4*c+4*(2^r*C*A) by omega)).trans hm
      rw [mul_assoc] at hh
      exact (Nat.mul_le_mul_left _ ed).trans (by omega)
    have crit (i) : Fintype.card X < t.card + D*K.degree i := by
      obtain ⟨v,hv,le⟩ := deg i
      rw [mul_comm D]
      exact lt_of_lt_of_le (lo v hv) (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)
    have pow (i) := target_power hs hr tiny (show 0 < Fintype.card X by omega)
      (upper _ size) mass (crit i)
    have reg : Regime B b t.card := by
      intro x
      have order : (4*b+2)*U.card < B.degree x := lt_of_not_ge
        (fun e => miss ⟨x,Or.inl e⟩)
      have sq : (4*b+2)*Fintype.card X < B.degree x ^ 2 :=
        lt_of_not_ge (fun e => miss ⟨x,Or.inr e⟩)
      refine ⟨(Nat.mul_le_mul_left _ ts).trans_lt order,
        (Nat.mul_le_mul_right _ (by omega : b ≤ 4*b+2)).trans_lt sq,?_⟩
      intro S hS
      apply subset_dense S
      intro I hi
      have bound : I.card < U.card := lt_of_not_ge (fun e => bad (fits_independent hi e))
      exact (Nat.mul_le_mul_left _ bound.le).trans_lt (order.trans_le hS)
    exact fail (test _ K (fun i => (pow i).1) (fun i => (pow i).2) _ B tiny' hf reg D hd
      (upper _ size) crit)
  · exact (Nat.mul_le_mul_right _ (by omega)).trans hm

end Ramsey567.Scales

namespace Ramsey567.Scales
open Finset SimpleGraph Erdos567
variable {U : Type} [Fintype U] {F : SimpleGraph U}

def UpperTrim (F : SimpleGraph U) (r s C : ℕ) :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    0 < Fintype.card V → ¬ F.IsContained G →
    ∃ (S : Finset V) (D : ℕ), Fintype.card V ≤ 2*S.card ∧
      (∀ x ∈ S, G.degree x ≤ D) ∧ ∀ n : ℕ, Fintype.card V ≤ 8*n → D^r ≤ C*n^(r-s)

def k33C : ℕ := 3^3 * 2^3 * (2*3) * 8^2
def cubeC : ℕ := 32768^5 * 32^3 * 8^3

theorem upper33 : UpperTrim K33 3 1 k33C := by
  classical
  intro V vf G i h free
  let n := Fintype.card V
  obtain ⟨k,hk,hl,hu⟩ := choose_scale (r := 3) (by decide) h
  obtain ⟨S,hs,bd⟩ := trim (thin33 free) (by decide) hl hk
  refine ⟨S,3*k,hs,fun x hx => (bd _ hx).le,?_⟩
  intro m hm
  apply le_of_mul_le_mul_left _ h
  calc
    _ = 3^3 * (n*k^3) := by unfold n; ring
    _ ≤ 3^3 * (2^3*(2*3*n^3)) := Nat.mul_le_mul_left _ hu
    _ = n*(3^3*2^3*(2*3))*n^2 := by ring
    _ ≤ n*(3^3*2^3*(2*3))*(8*m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = _ := by unfold k33C n; norm_num; ring

theorem upperCube : UpperTrim Q3 5 2 cubeC := by
  classical
  intro V vf G i h free
  obtain ⟨k,hk,hl,hu⟩ := cube_scale h
  obtain ⟨S,hs,bd⟩ := Rect.cube_trim free hk h hl
  refine ⟨S,32768*k^3,hs,fun x hx => (bd _ hx).le,?_⟩
  intro m hm
  calc
    _ = 32768^5 * (k^5)^3 := by ring
    _ ≤ 32768^5 * (32*(8*m))^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hu.trans (Nat.mul_le_mul_left _ hm)) _)
    _ = _ := by unfold cubeC; norm_num; ring

theorem screened_iff {r s C : ℕ} (hs : 0 < s) (hr : s ≤ r) (trim : UpperTrim F r s C)
    (A b : ℕ) : IsRamseySizeLinear F ↔ Restricted F r A s b C := by
  classical
  refine ⟨to_restricted, ?_⟩
  rintro ⟨c,hc,test⟩
  let L := 512*(20*(4*b+2))+32+4*c+4*(2^r*C*A)
  refine (linear_iff F).mpr ⟨2*L, by unfold L; omega, ?_⟩
  intro n H i hd G free
  let m := H.edgeSet.ncard
  by_cases hm : m = 0
  · have hn := order_le hd
    change Fintype.card (Fin n) ≤ 2*m at hn
    rw [hm,Fintype.card_fin] at hn
    have hz : n = 0 := by omega
    subst n
    exact ⟨⟨⟨Fin.elim0, fun {x} => Fin.elim0 x⟩, fun {x} => Fin.elim0 x⟩⟩
  have hn : 0 < 2*L*m := by unfold L; positivity
  obtain ⟨S,D,hs',low,upper⟩ := trim _ G (by rw [Fintype.card_fin]; exact hn) free
  rw [Fintype.card_fin] at hs'
  have hsL : 2*(L*m) ≤ 2*S.card := le_trans (le_of_eq (Nat.mul_assoc 2 L m).symm) hs'
  let f (z : ↥S) := z.val
  let B := G.comap f
  have map := comap_mono G (f := f) Subtype.val_injective
  have hf : ¬ F.IsContained B := fun h => free (h.trans map.1)
  have bd (x : ↥S) : B.degree x ≤ D := by
    let p : SimpleGraph.Copy B G := ⟨⟨fun z => z.val, fun e => e⟩,Subtype.val_injective⟩
    exact (p.degree_le x).trans (low _ x.property)
  rw [mul_assoc] at hn
  have live : 0 < Fintype.card ↥S := by rw [Fintype.card_coe]; omega
  have ub (t : ℕ) (ht : Fintype.card ↥S ≤ 4*t) : D^r ≤ C*t^(r-s) := by
    rw [Fintype.card_coe] at ht
    apply upper
    rw [Fintype.card_fin,mul_assoc]
    change 2*(L*m) ≤ _
    omega
  exact (screened hs hr test live hf bd ub hd
    (by rw [Fintype.card_coe]; change L*m ≤ _; omega)).trans map.2

theorem K33_restricted (A b : ℕ) :
    IsRamseySizeLinear K33 ↔ Restricted K33 3 A 1 b k33C :=
  screened_iff (by decide) (by decide) upper33 _ _

theorem cube_restricted (A b : ℕ) :
    IsRamseySizeLinear Q3 ↔ Restricted Q3 5 A 2 b cubeC :=
  screened_iff (by decide) (by decide) upperCube _ _

end Ramsey567.Scales

/-! ## Full abelian sum hosts for the cube -/

namespace Ramsey567.SumHost
open SimpleGraph Erdos567 Finset
variable {A : Type} [AddCommGroup A] {G : SimpleGraph A} {S : Finset A}

private theorem stencil {a b e u : A} (ha : a ∈ S) (hb : b ∈ S) (he : e ∈ S)
    (ha' : u-a ∈ S) (hb' : u-b ∈ S) (he' : u-e ∈ S)
    (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e)
    (ab' : a+b ≠ u) (ae' : a+e ≠ u) (be' : b+e ≠ u) :
    ∃ (z : Fin 4 → A) (c : A), c = a+b+e-u ∧ Function.Injective z ∧
      (∀ i, z i = c ∨ z i = a ∨ z i = b ∨ z i = e) ∧
      ∀ i j, i ≠ j → z i + z j - c ∈ S := by
  let c := a+b+e-u
  have ca : c ≠ a := by
    intro h
    apply be'
    calc
      _ = c-a+u := by unfold c; abel
      _ = _ := by rw [h]; abel
  have cb : c ≠ b := by
    intro h
    apply ae'
    calc
      _ = c-b+u := by unfold c; abel
      _ = _ := by rw [h]; abel
  have ce : c ≠ e := by
    intro h
    apply ab'
    calc
      _ = c-e+u := by unfold c; abel
      _ = _ := by rw [h]; abel
  refine ⟨![c,a,b,e],c,rfl,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ca,cb,ce,ab,ae,be,ca.symm,cb.symm,ce.symm,
      ab.symm,ae.symm,be.symm]
  · intro i
    fin_cases i <;> simp
  · intro i j ne
    have e1 : a+b-c = u-e := by unfold c; abel
    have e2 : a+e-c = u-b := by unfold c; abel
    have e3 : b+e-c = u-a := by unfold c; abel
    fin_cases i <;> fin_cases j <;>
      simp [ha,hb,he,ha',hb',he',e1,e2,e3,add_comm b a,add_comm e a,add_comm e b] at ne ⊢

theorem realize (edge : ∀ x y, x ≠ y → x+y ∈ S → G.Adj x y)
    (z : Fin 4 → A) (c t : A) (inj : Function.Injective z)
    (labels : ∀ i j, i ≠ j → z i + z j - c ∈ S)
    (sep : ∀ i j, t+t ≠ z j - z i + c) : Q3.IsContained G := by
  let f (i) := z i - c + t
  let g (i) := z i - t
  have hi : Function.Injective f := by
    intro i j h
    apply inj
    calc
      _ = f i - t + c := by unfold f; abel
      _ = _ := by rw [h]; unfold f; abel
  have hj : Function.Injective g := fun i j h => inj (sub_left_inj.mp h)
  have no (i j) : f i ≠ g j := by
    intro h
    apply sep i j
    calc
      _ = f i - g j + (z j - z i + c) := by unfold f g; abel
      _ = _ := by rw [h]; abel
  refine cube_iff.mpr ⟨Sum.elim f g,?_,fun i j ne => edge _ _ (no i j) ?_⟩
  · rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (hi e)
    · exact (no i j e).elim
    · exact (no j i e.symm).elim
    · exact congrArg Sum.inr (hj e)
  · change f i + g j ∈ S
    rw [show f i + g j = z i + z j - c by unfold f g; abel]
    exact labels i j ne

end Ramsey567.SumHost

namespace Ramsey567.SumHost
open SimpleGraph Erdos567 Finset
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {G : SimpleGraph A} {S : Finset A}

private lemma escape_four {T : Finset A} (h : 4 < T.card) (p q r s : A) :
    ∃ x ∈ T, x ≠ p ∧ x ≠ q ∧ x ≠ r ∧ x ≠ s := by
  have bound : ({p,q,r,s} : Finset A).card ≤ 4 := by
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ (card_le_two))))
  obtain ⟨x,hx,he⟩ := exists_mem_notMem_of_card_lt_card (bound.trans_lt h)
  exact ⟨x,hx,by simpa using he⟩

private lemma escape_sum {x y u : A} (h : x ≠ u-y) : y+x ≠ u := by
  intro e
  exact h (by rw [← e]; abel)

/-- Five labels in a single fiber of doubling already force a cube,
including the case of exponent two. -/
theorem single_fiber (edge : ∀ x y, x ≠ y → x+y ∈ S → G.Adj x y)
    (free : ¬Q3.IsContained G) (u : A) : (S.filter fun a => a+a = u).card ≤ 4 := by
  by_contra! h
  obtain ⟨a,ma,az,_⟩ := escape_four h 0 0 0 0
  obtain ⟨b,mb,bz,ba,_⟩ := escape_four h 0 a 0 0
  obtain ⟨e,me,ez,ea,eb,other⟩ := escape_four h 0 a b (u-a-b)
  obtain ⟨ha,da⟩ := mem_filter.mp ma
  obtain ⟨hb,db⟩ := mem_filter.mp mb
  obtain ⟨he,de⟩ := mem_filter.mp me
  have ab : a+b ≠ u := fun h => ba (add_left_cancel (h.trans da.symm))
  have ae : a+e ≠ u := fun h => ea (add_left_cancel (h.trans da.symm))
  have be : b+e ≠ u := fun h => eb (add_left_cancel (h.trans db.symm))
  obtain ⟨z,c,hc,inj,vals,labels⟩ := stencil (u := u) ha hb he
    (by rwa [← da,add_sub_cancel_right]) (by rwa [← db,add_sub_cancel_right])
    (by rwa [← de,add_sub_cancel_right]) ba.symm ea.symm eb.symm ab ae be
  have cz : c ≠ 0 := by
    intro hz
    apply other
    calc
      _ = c + (u-a-b) := by rw [hc]; abel
      _ = _ := by rw [hz,zero_add]
  have dc : c+c = u := by
    calc
      _ = (a+a)+(b+b)+(e+e)-u-u := by rw [hc]; abel
      _ = _ := by rw [da,db,de]; abel
  have dbl (i) : z i + z i = u := by
    rcases vals i with h|h|h|h <;> rw [h] <;> assumption
  have nz (i) : z i ≠ 0 := by
    rcases vals i with h|h|h|h <;> rw [h] <;> assumption
  apply free (realize edge z c 0 inj labels ?_)
  intro i j
  rw [zero_add]
  by_cases eq : i = j
  · rw [eq,sub_self,zero_add]
    exact cz.symm
  have heq : z j - z i + c = z i + z j - c := by
    calc
      _ = z i + z j - c + (c+c) - (z i + z i) := by abel
      _ = _ := by rw [dc,dbl]; abel
  rw [heq]
  intro bad
  have sum : z i + z j = c := sub_eq_zero.mp bad.symm
  have ie : z i ≠ c := fun h => nz j (add_left_cancel
    (show z i + z j = z i + 0 from by rw [sum,add_zero,h]))
  have je : z j ≠ c := fun h => nz i (add_right_cancel
    (show z i + z j = 0 + z j from by rw [sum,zero_add,h]))
  have cross := inj.ne eq
  have neq (x y w : A) (hx : z i = x) (hy : z j = y) (hw : w ≠ 0)
      (hd : w+w = u) (tot : c = x+y+w-u) : False := by
    apply hw
    calc
      w = (w+w) - u - (c - (z i + z j)) := by rw [hx,hy,tot]; abel
      _ = 0 := by rw [hd,sum]; abel
  rcases vals i with h|h|h|h <;> rcases vals j with g|g|g|g
  all_goals first
    | exact ie h
    | exact je g
    | exact cross (h.trans g.symm)
    | apply neq _ _ _ h g az da; rw [hc] <;> abel; done
    | apply neq _ _ _ h g bz db; rw [hc] <;> abel; done
    | apply neq _ _ _ h g ez de; rw [hc] <;> abel; done

end Ramsey567.SumHost

namespace Ramsey567.SumHost
open SimpleGraph Erdos567 Finset
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {G : SimpleGraph A} {S : Finset A}

/-- More than four representations of any one sum force a cube
whenever the image of doubling has more than sixteen elements. -/
theorem sum_bound (edge : ∀ x y, x ≠ y → x+y ∈ S → G.Adj x y)
    (free : ¬Q3.IsContained G) (room : 16 < (univ.image (fun a : A => a+a)).card)
    (u : A) : (S.filter fun a => u-a ∈ S).card ≤ 4 := by
  by_contra! h
  obtain ⟨a,ma,_⟩ := escape_four h 0 0 0 0
  obtain ⟨b,mb,ba,ba',_⟩ := escape_four h a (u-a) 0 0
  obtain ⟨e,me,ea,eb,ea',eb'⟩ := escape_four h a b (u-a) (u-b)
  obtain ⟨ha,ha'⟩ := mem_filter.mp ma
  obtain ⟨hb,hb'⟩ := mem_filter.mp mb
  obtain ⟨he,he'⟩ := mem_filter.mp me
  obtain ⟨z,c,_,inj,_,labels⟩ := stencil ha hb he ha' hb' he'
    ba.symm ea.symm eb.symm (escape_sum ba') (escape_sum ea') (escape_sum eb')
  let bad := univ.image (fun p : Fin 4 × Fin 4 => z p.2 - z p.1 + c)
  have size : bad.card ≤ 16 := card_image_le.trans (by simp)
  obtain ⟨v,hv,avoid⟩ := exists_mem_notMem_of_card_lt_card (size.trans_lt room)
  obtain ⟨t,_,rfl⟩ := mem_image.mp hv
  exact free (realize edge z c t inj labels (fun i j heq =>
    avoid (mem_image.mpr ⟨(i,j),mem_univ _,heq.symm⟩)))

theorem square_bound (edge : ∀ x y, x ≠ y → x+y ∈ S → G.Adj x y)
    (free : ¬Q3.IsContained G) : S.card^2 ≤ 4*Fintype.card A ∨ S.card ≤ 64 := by
  let D := univ.image (fun a : A => a+a)
  by_cases room : 16 < D.card
  · left
    let row (u : A) := (S.filter fun a => u-a ∈ S).image (fun a => (a,u-a))
    have cover : S ×ˢ S ⊆ univ.biUnion row := by
      rintro ⟨a,b⟩ h
      obtain ⟨ha,hb⟩ := mem_product.mp h
      exact mem_biUnion.mpr ⟨a+b,mem_univ _,mem_image.mpr ⟨a,mem_filter.mpr
        ⟨ha,by simpa using hb⟩,by simp⟩⟩
    rw [sq,← card_product]
    exact (card_le_card cover).trans (card_biUnion_le.trans
      ((sum_le_sum (fun u _ => show (row u).card ≤ 4 from
        card_image_le.trans (sum_bound edge free room u))).trans (by simp [mul_comm])))
  · right
    let row (u : A) := S.filter fun a => a+a = u
    have cover : S ⊆ D.biUnion row := fun a ha =>
      mem_biUnion.mpr ⟨a+a,mem_image_of_mem _ (mem_univ _),mem_filter.mpr ⟨ha,rfl⟩⟩
    exact (card_le_card cover).trans (card_biUnion_le.trans
      ((sum_le_sum (fun u _ => single_fiber edge free u)).trans
        (by rw [sum_const,smul_eq_mul]; omega)))

end Ramsey567.SumHost

namespace Ramsey567.SumHost
open SimpleGraph Erdos567 Finset
variable {A W : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {G G' : SimpleGraph A} {S : Finset A} [DecidableRel G'.Adj]
  [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Every full cube-free sum host, and every spanning edge deletion
of one, satisfies a uniform linear packing estimate. -/
theorem sum_pack
    (edge : ∀ x y, x ≠ y → x+y ∈ S → G.Adj x y)
    (free : ¬Q3.IsContained G) (sub : ∀ x y, G'.Adj x y → x+y ∈ S)
    (pos : ∀ x, 0 < H.degree x) (cheap : 130*H.edgeSet.ncard ≤ Fintype.card A) :
    H.IsContained G'ᶜ := by
  have bound (x : A) : G'.degree x ≤ S.card := by
    have le : (G'.neighborFinset x).image (fun y => x+y) ⊆ S := by
      intro v hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      exact sub x y ((G'.mem_neighborFinset _ _).mp hy)
    have h := card_le_card le
    rwa [card_image_of_injective _ (fun _ _ h => add_left_cancel h), G'.card_neighborFinset_eq_degree] at h
  obtain ⟨t,ht,avg⟩ := Scales.independence_average G'
  let n := Fintype.card A
  let d := S.card
  have hn : 0 < n := Fintype.card_pos
  have total : (∑ x, G'.degree x) ≤ n*d := (sum_le_sum (s := univ) (fun x _ => bound x)).trans
    (by simp [n,d])
  have ind : n ≤ (2+4*d)*t.card := by
    apply le_of_mul_le_mul_left _ hn
    rw [← sq]
    exact avg.trans ((Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ total))).trans
      (le_of_eq (by unfold n; ring)))
  have tp : 0 < t.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at ind
    omega
  have small : d ≤ 64*t.card := by
    rcases square_bound edge free with e|e
    · change d^2 ≤ 4*n at e
      apply le_of_mul_le_mul_left _ hn
      calc
        _ ≤ ((2+4*d)*t.card)*d := Nat.mul_le_mul_right _ ind
        _ = (2*d+4*d^2)*t.card := by ring
        _ ≤ (2*n+4*(4*n))*t.card := Nat.mul_le_mul_right _
          (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_univ _)) (Nat.mul_le_mul_left _ e))
        _ ≤ _ := by nlinarith
    · change d ≤ 64 at e
      omega
  apply pack pos bound ht
  have room : 128*H.edgeSet.ncard < Fintype.card A + 1 - 2*H.edgeSet.ncard := by omega
  calc
    _ ≤ 2*H.edgeSet.ncard*(64*t.card) := Nat.mul_le_mul_left _ small
    _ = t.card * (128*H.edgeSet.ncard) := by ring
    _ ≤ (t.card+1) * (128*H.edgeSet.ncard) := Nat.mul_le_mul_right _ (by omega)
    _ < _ := Nat.mul_lt_mul_of_pos_left room (by omega)

end Ramsey567.SumHost

namespace Ramsey567.SumHost
open SimpleGraph Erdos567 Finset
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {G : SimpleGraph A} {S : Finset A}

private theorem coset_quad {a b e f u : A} (ha : a ∈ S) (hb : b ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (az : a ≠ 0) (bz : b ≠ 0) (ez : e ≠ 0) (fz : f ≠ 0)
    (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e)
    (da : a+a=u) (db : b+b=u) (de : e+e=u)
    (sum : a+b=e+f) (edge : ∀ x y, x ≠ y → x+y ∈ S → G.Adj x y) :
    K33.IsContained G := by
  let z : Fin 3 → A := ![a,b,e]
  have hi : Function.Injective z := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [z,ab,ae,be,ab.symm,ae.symm,be.symm]
  let w (i) := z i - a
  have hw : Function.Injective w := fun i j h => hi (sub_left_inj.mp h)
  have dbl (i) : w i + w i = 0 := by
    have d : z i + z i = u := by fin_cases i <;> simp [z,da,db,de]
    calc
      _ = (z i + z i) - (a+a) := by unfold w; abel
      _ = 0 := by rw [d,da,sub_self]
  have bb : b-a+b = a := by
    calc
      _ = b+b-a := by abel
      _ = a := by rw [db,← da]; abel
  have ee : e-a+e = a := by
    calc
      _ = e+e-a := by abel
      _ = a := by rw [de,← da]; abel
  have eb : e-a+b = f := by
    calc
      _ = (a+b)-e+(e+e)-(a+a) := by abel
      _ = f := by rw [sum,de,da]; abel
  have be' : b-a+e = f := (show b-a+e = e-a+b by abel).trans eb
  have ok (i j) : w i + z j ∈ S ∧ w i + z j ≠ 0 := by
    fin_cases i <;> fin_cases j <;> simp [w,z,bb,ee,eb,be',ha,hb,he,hf,az,bz,ez,fz]
  refine k33_iff.mpr ⟨w,z,hw,hi,fun i j => edge _ _ ?_ (ok i j).1⟩
  intro eq
  exact (ok i j).2 (by rw [← eq,dbl])

/-- Inside any single doubling fiber all other sums have at most
four ordered representations. Two of these may involve zero. -/
theorem coset_bound (edge : ∀ x y, x ≠ y → x+y ∈ S → G.Adj x y)
    (free : ¬K33.IsContained G) (u r : A) (hr : r ≠ u) :
    let T := S.filter fun a => a+a = u
    (T.filter fun a => r-a ∈ T).card ≤ 4 := by
  let T := S.filter fun a => a+a = u
  change (T.filter fun a => r-a ∈ T).card ≤ 4
  by_contra! h
  obtain ⟨a,ma,az,ar,_⟩ := escape_four h 0 r 0 r
  let b := r-a
  obtain ⟨e,me,ez,er,ea,eb⟩ := escape_four h 0 r a b
  let f := r-e
  obtain ⟨ha,hb⟩ := mem_filter.mp ma
  obtain ⟨he,hf⟩ := mem_filter.mp me
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  obtain ⟨hb,db⟩ := mem_filter.mp hb
  obtain ⟨he,de⟩ := mem_filter.mp he
  have ab : a ≠ b := by
    intro eq
    have add : a+b = r := by unfold b; abel
    exact hr (by rw [← add,← eq,da])
  exact free (coset_quad ha hb he (mem_filter.mp hf).1 az (sub_ne_zero.mpr ar.symm)
    ez (sub_ne_zero.mpr er.symm) ab ea.symm eb.symm da db de (by abel) edge)

theorem coset_square (edge : ∀ x y, x ≠ y → x+y ∈ S → G.Adj x y)
    (free : ¬K33.IsContained G) (u : A) :
    (S.filter fun a => a+a = u).card ^ 2 ≤ 5*(univ.filter fun a => a+a = u).card := by
  let T := S.filter fun a => a+a = u
  let D := univ.filter fun a => a+a = u
  have sub : T ⊆ D := filter_subset_filter _ (subset_univ _)
  have le := card_le_card sub
  by_cases ne : T.Nonempty
  · obtain ⟨x,hx⟩ := ne
    have dx := (mem_filter.mp hx).2
    let row (r : A) := (T.filter fun a => r-a ∈ T).image (fun a => (a,r-a))
    have cover : T ×ˢ T ⊆ row u ∪ D.biUnion (fun y => if y+x = u then ∅ else row (y+x)) := by
      rintro ⟨a,b⟩ h
      obtain ⟨ha,hb⟩ := mem_product.mp h
      have mem : (a,b) ∈ row (a+b) :=
        mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,by simpa using hb⟩,by simp⟩
      by_cases eq : a+b = u
      · exact mem_union_left _ (eq ▸ mem)
      have good : a+b-x ∈ D := by
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        calc
          _ = (a+a)+(b+b)-(x+x) := by abel
          _ = _ := by rw [(mem_filter.mp ha).2,(mem_filter.mp hb).2,dx]; abel
      exact mem_union_right _ (mem_biUnion.mpr ⟨a+b-x,good,by simpa [eq] using mem⟩)
    have one : (row u).card ≤ T.card := card_image_le.trans (card_le_card (filter_subset _ _))
    have few (y : A) (_ : y ∈ D) : (if y+x = u then ∅ else row (y+x)).card ≤ 4 := by
      split
      · simp
      · exact card_image_le.trans (coset_bound edge free _ _ (by assumption))
    change T.card^2 ≤ 5*D.card
    rw [sq,← card_product]
    exact (card_le_card cover).trans ((card_union_le _ _).trans ((Nat.add_le_add (one.trans le)
      (card_biUnion_le.trans (sum_le_sum few))).trans (by rw [sum_const,smul_eq_mul]; omega)))
  · change T.card^2 ≤ _
    simp [not_nonempty_iff_eq_empty.mp ne]

end Ramsey567.SumHost

namespace Ramsey567.SumHost
open SimpleGraph Erdos567 Finset
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {G : SimpleGraph A} {S : Finset A}

private lemma radius (I : Finset A) (f : A → ℕ) :
    (∑ u ∈ I, f u)^2 ≤ I.card * ∑ u ∈ I, (f u)^2 := by
  have one (x y : ℕ) : 2*x*y ≤ x^2 + y^2 := by
    have e : 2*(x:ℤ)*y ≤ (x:ℤ)^2 + (y:ℤ)^2 := by
      nlinarith only [sq_nonneg ((x:ℤ)-y)]
    exact_mod_cast e
  have ea : (∑ u ∈ I, ∑ v ∈ I, 2*f u*f v) = 2*(∑ u ∈ I, f u)^2 := by
    simp_rw [← mul_sum,← sum_mul,← mul_sum]
    ring
  have eb : (∑ u ∈ I, ∑ v ∈ I, ((f u)^2 + (f v)^2)) =
      2*(I.card * ∑ u ∈ I, (f u)^2) := by
    simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]
    ring
  have h : (∑ u ∈ I, ∑ v ∈ I, 2*f u*f v) ≤
      ∑ u ∈ I, ∑ v ∈ I, ((f u)^2 + (f v)^2) :=
    sum_le_sum fun u _ => sum_le_sum fun v _ => one _ _
  rw [ea,eb] at h
  omega

/-- Only the number of different doubles of *used* labels matters. -/
theorem doubles (edge : ∀ x y, x ≠ y → x+y ∈ S → G.Adj x y)
    (free : ¬K33.IsContained G) :
    S.card ^ 2 ≤ 5*(S.image (fun a => a+a)).card*Fintype.card A := by
  let I := S.image (fun a => a+a)
  let T (u : A) := S.filter fun a => a+a = u
  let D (u : A) := univ.filter fun a : A => a+a = u
  have sub : S ⊆ I.biUnion T := fun a ha =>
    mem_biUnion.mpr ⟨a+a,mem_image_of_mem _ ha,mem_filter.mpr ⟨ha,rfl⟩⟩
  have sum : ∑ u ∈ I, (D u).card ≤ Fintype.card A := by
    unfold D
    simp_rw [card_filter]
    rw [sum_comm]
    have one (x : A) : (∑ u ∈ I, if x+x=u then (1:ℕ) else 0) ≤ 1 := by
      by_cases hx : x+x ∈ I <;> simp [hx]
    exact (sum_le_sum (fun x _ => one x)).trans (by simp)
  have size := (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ (∑ u ∈ I, (T u).card)^2 := Nat.pow_le_pow_left size _
    _ ≤ I.card * ∑ u ∈ I, (T u).card ^ 2 := radius I _
    _ ≤ I.card * ∑ u ∈ I, 5*(D u).card := Nat.mul_le_mul_left _
      (sum_le_sum (fun u _ => coset_square edge free u))
    _ = 5*I.card * ∑ u ∈ I, (D u).card := by rw [← mul_sum]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ sum

end Ramsey567.SumHost

namespace Ramsey567.SumHost
open SimpleGraph Erdos567 Finset
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {G G' : SimpleGraph A} {S : Finset A}

/-- A complete coset of an order-three subgroup yields three disjoint
translated rows and columns as soon as a double lies outside it. -/
theorem three_line (edge : ∀ x y, x ≠ y → x+y ∈ S → G.Adj x y)
    (room : 3 < (univ.image (fun a : A => a+a)).card)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S) (he : a+a-b ∈ S) (ne : a ≠ b)
    (eq : a+a+a = b+b+b) : K33.IsContained G := by
  let e := a+a-b
  let C := ({a,b,e} : Finset A)
  have size : C.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
  obtain ⟨z,hz,bad⟩ := exists_mem_notMem_of_card_lt_card (size.trans_lt room)
  obtain ⟨t,_,rfl⟩ := mem_image.mp hz
  have ae : a ≠ e := by
    intro h
    apply ne
    calc
      _ = a+a-e := by rw [← h]; abel
      _ = _ := by unfold e; abel
  have be : b ≠ e := by
    intro h
    apply ne
    calc
      _ = (a+a+a)-(a+a) := by abel
      _ = (b+b+b)-(e+b) := by rw [eq]; unfold e; abel
      _ = b := by rw [← h]; abel
  let r : Fin 3 → A := ![a,b,e]
  have hi : Function.Injective r := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [r,ne,ae,be,ne.symm,ae.symm,be.symm]
  let f (i) := r i - a + t
  let g (i) := r i - t
  have fi : Function.Injective f := fun _ _ h => hi (sub_left_inj.mp (add_right_cancel h))
  have gi : Function.Injective g := fun _ _ h => hi (sub_left_inj.mp h)
  have bb : b+b-a = e := by
    calc
      _ = (b+b+b)-a-b := by abel
      _ = _ := by rw [← eq]; unfold e; abel
  have ee : e+e-a = b := by
    calc
      _ = (a+a+a)-b-b := by unfold e; abel
      _ = _ := by rw [eq]; abel
  have sum (i j) : r i + r j - a ∈ S := by
    have eb : e+b-a = a := by unfold e; abel
    have be' : b+e-a = a := by unfold e; abel
    fin_cases i <;> fin_cases j <;> simp [r,bb,ee,eb,be',ha,hb,show e ∈ S from he]
  have diff (i j) : r j - r i + a ∈ C := by
    have h1 : a-b+a = e := by unfold e; abel
    have h2 : a-e+a = b := by unfold e; abel
    have h3 : b-e+a = e := by rw [show b-e+a = b+b-a by unfold e; abel,bb]
    have h4 : e-b+a = b := by rw [show e-b+a = e+e-a by unfold e; abel,ee]
    fin_cases i <;> fin_cases j <;> simp [r,C,h1,h2,h3,h4]
  refine k33_iff.mpr ⟨f,g,fi,gi,fun i j => edge _ _ ?_ ?_⟩
  · intro h
    apply bad
    rw [show t+t = r j - r i + a from by
      calc
        _ = f i - g j + (r j - r i + a) := by unfold f g; abel
        _ = _ := by rw [h]; abel]
    exact diff _ _
  · rw [show f i + g j = r i + r j - a by unfold f g; abel]
    exact sum _ _

theorem triple_sheet (edge : ∀ x y, x ≠ y → x+y ∈ S → G.Adj x y)
    (room : 3 < (univ.image (fun a : A => a+a)).card)
    (free : ¬K33.IsContained G) (sub : ∀ x y, G'.Adj x y → x+y ∈ S)
    (t : A) (T : Finset A) (inside : T ⊆ S) (ht : ∀ x ∈ T, x+x+x = t+t) :
    ∃ I : Finset A, G'ᶜ.IsClique I ∧ I.card = T.card := by
  refine ⟨T.image (fun x => t-x),?_,card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)⟩
  intro x hx y hy ne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  refine ⟨ne,fun h => free (three_line edge room (inside ha) (inside hb) ?_
    (fun e => ne (by rw [e])) ((ht a ha).trans (ht b hb).symm))⟩
  have e : a+a-b = (t-a)+(t-b) := by
    calc
      _ = a+a+a-a-b := by abel
      _ = _ := by rw [ht a ha]; abel
  rw [e]
  exact sub _ _ h

end Ramsey567.SumHost

namespace Ramsey567.SumHost
open SimpleGraph Erdos567 Finset
variable {A W : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {G G' : SimpleGraph A} {S : Finset A} [DecidableRel G'.Adj]
  [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]

private lemma label_pack {c : ℕ} (sub : ∀ x y, G'.Adj x y → x+y ∈ S)
    (pos : ∀ x, 0 < H.degree x) (cheap : (2*c+2)*H.edgeSet.ncard ≤ Fintype.card A)
    {I : Finset A} (hi : G'ᶜ.IsClique I) (le : S.card ≤ c*I.card) : H.IsContained G'ᶜ := by
  have bound (x : A) : G'.degree x ≤ S.card := by
    have le : (G'.neighborFinset x).image (fun y => x+y) ⊆ S := by
      intro v hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      exact sub x y ((G'.mem_neighborFinset _ _).mp hy)
    have h := card_le_card le
    rwa [card_image_of_injective _ (fun _ _ h => add_left_cancel h), G'.card_neighborFinset_eq_degree] at h
  apply pack pos bound hi
  have room : 2*c*H.edgeSet.ncard < Fintype.card A + 1 - 2*H.edgeSet.ncard := by
    rw [add_mul] at cheap
    omega
  calc
    _ ≤ 2*H.edgeSet.ncard*(c*I.card) := Nat.mul_le_mul_left _ le
    _ = I.card * (2*c*H.edgeSet.ncard) := by ring
    _ ≤ (I.card+1) * (2*c*H.edgeSet.ncard) := Nat.mul_le_mul_right _ (by omega)
    _ < _ := Nat.mul_lt_mul_of_pos_left room (by omega)

/-- Bounded doubling image of the labels gives a uniform K33 obstruction. -/
theorem doubles_pack (edge : ∀ x y, x ≠ y → x+y ∈ S → G.Adj x y)
    (free : ¬K33.IsContained G) (sub : ∀ x y, G'.Adj x y → x+y ∈ S)
    {k : ℕ} (hk : (S.image (fun a => a+a)).card ≤ k)
    (pos : ∀ x, 0 < H.degree x) (cheap : (40*k+6)*H.edgeSet.ncard ≤ Fintype.card A) :
    H.IsContained G'ᶜ := by
  have bound (x : A) : G'.degree x ≤ S.card := by
    have le : (G'.neighborFinset x).image (fun y => x+y) ⊆ S := by
      intro v hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      exact sub x y ((G'.mem_neighborFinset _ _).mp hy)
    have h := card_le_card le
    rwa [card_image_of_injective _ (fun _ _ h => add_left_cancel h), G'.card_neighborFinset_eq_degree] at h
  obtain ⟨I,hi,avg⟩ := Scales.independence_average G'
  let n := Fintype.card A
  let d := S.card
  have hn : 0 < n := Fintype.card_pos
  have total : (∑ x, G'.degree x) ≤ n*d := (sum_le_sum (s := univ) (fun x _ => bound x)).trans
    (by simp [n,d])
  have ind : n ≤ (2+4*d)*I.card := by
    apply le_of_mul_le_mul_left _ hn
    rw [← sq]
    exact avg.trans ((Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ total))).trans
      (le_of_eq (by unfold n; ring)))
  have e : d^2 ≤ 5*k*n := (doubles edge free).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk))
  apply label_pack (c := 20*k+2) sub pos (by rwa [show 2*(20*k+2)+2=40*k+6 by ring]) hi
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ ((2+4*d)*I.card)*d := Nat.mul_le_mul_right _ ind
    _ = (2*d+4*d^2)*I.card := by ring
    _ ≤ (2*n+4*(5*k*n))*I.card := Nat.mul_le_mul_right _
      (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_univ _)) (Nat.mul_le_mul_left _ e))
    _ = _ := by ring

/-- Bounded tripling image gives a packing theorem whenever those labels
have halves. In exponent three, k=1 and the independent sheet is -S. -/
theorem triples_pack (edge : ∀ x y, x ≠ y → x+y ∈ S → G.Adj x y)
    (free : ¬K33.IsContained G) (sub : ∀ x y, G'.Adj x y → x+y ∈ S)
    (room : 3 < (univ.image (fun a : A => a+a)).card)
    (halves : ∀ x ∈ S, ∃ t, x+x+x = t+t)
    {k : ℕ} (hk : (S.image (fun a => a+a+a)).card ≤ k)
    (pos : ∀ x, 0 < H.degree x) (cheap : (2*k+2)*H.edgeSet.ncard ≤ Fintype.card A) :
    H.IsContained G'ᶜ := by
  classical
  by_cases ne : S.Nonempty
  · let D := S.image (fun a => a+a+a)
    let T (u : A) := S.filter fun a => a+a+a = u
    have cover : S ⊆ D.biUnion T := fun a ha =>
      mem_biUnion.mpr ⟨a+a+a,mem_image_of_mem _ ha,mem_filter.mpr ⟨ha,rfl⟩⟩
    obtain ⟨u,hu,top⟩ := exists_max_image D (fun u => (T u).card) (ne.image _)
    have le : S.card ≤ k*(T u).card := (card_le_card cover).trans
      (card_biUnion_le.trans ((sum_le_sum top).trans
        (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hk)))
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨t,ht⟩ := halves x hx
    obtain ⟨I,hI,size⟩ := triple_sheet edge room free sub t (T (x+x+x)) (filter_subset _ _)
      (fun a ha => (mem_filter.mp ha).2.trans ht)
    exact label_pack sub pos cheap hI (by rwa [size])
  · exact label_pack sub pos cheap (I := ∅) (by simp) (by simp [not_nonempty_iff_eq_empty.mp ne])

end Ramsey567.SumHost

/-! ## Pairwise derivatives of graph labels -/

namespace Ramsey567.Derivative
open SimpleGraph Erdos567 Finset
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- At each point at most one incoming arrow cannot cover the six pairs. -/
private theorem uncovered (f : Fin 4 → Fin 4) :
    ∃ i j, i ≠ j ∧ f i ≠ j ∧ f j ≠ i := by
  have check : ∀ a b c d : Fin 4, ¬ ((a = 1 ∨ b = 0) ∧ (a = 2 ∨ c = 0) ∧
      (a = 3 ∨ d = 0) ∧ (b = 2 ∨ c = 1) ∧ (b = 3 ∨ d = 1) ∧ (c = 3 ∨ d = 2)) := by
    decide +kernel
  by_contra no
  have step (i j) (ne : i ≠ j) : f i = j ∨ f j = i := by
    by_contra! h
    exact no ⟨i,j,ne,h⟩
  exact check (f 0) (f 1) (f 2) (f 3) ⟨step 0 1 (by decide),step 0 2 (by decide),
    step 0 3 (by decide),step 1 2 (by decide),step 1 3 (by decide),step 2 3 (by decide)⟩

structure Directions (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (h : Fin 4 → V) : Prop where
  nz : ∀ i, h i ≠ 0
  span : ∀ i j, i ≠ j → ∀ x : V, ∃ a b : K, x = a • h i + b • h j
  apart : ∀ i j, i ≠ j → ∀ a b : K, a ≠ 0 → b ≠ 0 → a • h i ≠ b • h j

/-- In a plane four pairwise nonparallel lines with pairwise disjoint
one-point deletions must have two equal deleted points. -/
theorem punctures {h : Fin 4 → V} (D : Directions K h) (c : Fin 4 → V)
    (dis : ∀ x : V, ∀ i j, i ≠ j → ∀ a b : K, a ≠ 0 → b ≠ 0 →
      x + a • h i = c i → x + b • h j = c j → False) :
    ∃ i j, i ≠ j ∧ c i = c j := by
  classical
  let hit (i j : Fin 4) := ∃ a : K, a ≠ 0 ∧ c j + a • h i = c i
  have pick (j) : ∃ v, ∀ i, hit i j → v = i := by
    by_cases ok : ∃ i, hit i j
    · obtain ⟨i,a,ha,e⟩ := ok
      refine ⟨i,?_⟩
      rintro l ⟨b,hb,f⟩
      exact of_not_not fun h => dis _ _ _ h _ _ ha hb e f
    · exact ⟨j,fun i h => (ok ⟨i,h⟩).elim⟩
  choose v hv using pick
  obtain ⟨i,j,ne,hij,hji⟩ := uncovered v
  obtain ⟨a,b,eq⟩ := D.span i j ne (c i - c j)
  by_cases ha : a = 0
  · rw [ha,zero_smul,zero_add] at eq
    by_cases hb : b = 0
    · rw [hb,zero_smul] at eq
      exact ⟨i,j,ne,sub_eq_zero.mp eq⟩
    exact (hij (hv i j ⟨-b,neg_ne_zero.mpr hb,by rw [neg_smul,← eq]; abel⟩)).elim
  by_cases hb : b = 0
  · rw [hb,zero_smul,add_zero] at eq
    exact (hji (hv j i ⟨a,ha,by rw [← eq]; abel⟩)).elim
  have m : c j + b • h j + a • h i = c i := by
    rw [add_assoc,add_comm (b • h j),← eq]
    abel
  exact (dis (c j + b • h j) _ _ ne a (-b) ha (neg_ne_zero.mpr hb) m
    (by rw [neg_smul]; abel)).elim

/-- A forbidden three-point fiber of two first differences. -/
def Good (f : V → K) (u v : V) :=
  ∀ x h k : V, h ≠ 0 → k ≠ 0 → h ≠ k →
    (f (x+h+u) - f (x+h) = f (x+u) - f x) →
    (f (x+h+v) - f (x+h) = f (x+v) - f x) →
    (f (x+k+u) - f (x+k) = f (x+u) - f x) →
    (f (x+k+v) - f (x+k) = f (x+v) - f x) → False

/-- The second finite difference of a polynomial of degree at most three,
normalized to remove rational coefficients. -/
def Law (f : V → K) (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (B : V →ₗ[K] V →ₗ[K] K) :=
  ∀ x s h, f (x+h+s) - f (x+h) - (f (x+s) - f x) = T s h (x+x+h+s) + B s h

variable {f : V → K} {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K} {B : V →ₗ[K] V →ₗ[K] K}

private lemma collide (law : Law f T B) (x s h w : V) (a : K)
    (m : x+x+a • h = w) (center : T s h (w+s)+B s h = 0) :
    f (x+a • h+s) - f (x+a • h) = f (x+s) - f x := by
  apply sub_eq_zero.mp
  rw [law,m,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,← mul_add,center,mul_zero]

theorem center {h : Fin 4 → V} (D : Directions K h) (odd : (2:K) ≠ 0)
    (law : Law f T B) (u v : V) (good : Good f u v)
    (sol : ∀ i, ∀ r s : K, ∃ x, T u (h i) x = r ∧ T v (h i) x = s) :
    ∃ w, ∀ z, T u z (w+u)+B u z = 0 ∧ T v z (w+v)+B v z = 0 := by
  have one (i) : ∃ w, T u (h i) (w+u)+B u (h i) = 0 ∧ T v (h i) (w+v)+B v (h i) = 0 := by
    obtain ⟨w,hu,hv⟩ := sol i (-(T u (h i) u)-B u (h i)) (-(T v (h i) v)-B v (h i))
    refine ⟨w,?_⟩
    rw [map_add,map_add,hu,hv]
    constructor <;> ring
  choose c hc using one
  have dis (x : V) (i j) (ne : i ≠ j) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
      (e : x+a • h i = c i) (e' : x+b • h j = c j) : False := by
    let y := (2:K)⁻¹ • x
    have yy : y+y = x := by
      rw [← two_smul K y]
      unfold y
      rw [smul_smul,mul_inv_cancel₀ odd,one_smul]
    rw [← yy] at e e'
    exact good y _ _ (smul_ne_zero ha (D.nz i)) (smul_ne_zero hb (D.nz j)) (D.apart _ _ ne _ _ ha hb)
      (collide law _ _ _ _ _ e (hc i).1) (collide law _ _ _ _ _ e (hc i).2)
      (collide law _ _ _ _ _ e' (hc j).1) (collide law _ _ _ _ _ e' (hc j).2)
  obtain ⟨i,j,ne,eq⟩ := punctures D c dis
  refine ⟨c i, fun z => ?_⟩
  obtain ⟨a,b,rfl⟩ := D.span _ _ ne z
  have hj := hc j
  rw [← eq] at hj
  have hi := hc i
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hi hj ⊢
  constructor
  · linear_combination a * hi.1 + b * hj.1
  · linear_combination a * hi.2 + b * hj.2

end Ramsey567.Derivative

namespace Ramsey567.Derivative
open SimpleGraph Erdos567 Finset
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {f : V → K} {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K} {B : V →ₗ[K] V →ₗ[K] K}

theorem incompatible {h : Fin 4 → V} (D : Directions K h) (odd : (2:K) ≠ 0)
    (law : Law f T B) (u v : V) (good : Good f u v) (again : Good f (u+u) v)
    (sol : ∀ i, ∀ r s : K, ∃ x, T u (h i) x = r ∧ T v (h i) x = s)
    (sep : ∀ x, (∀ z, T v z x = 0) → x = 0)
    (large : ∃ z, T u z u ≠ 0) : False := by
  obtain ⟨x,hx⟩ := center D odd law u v good sol
  have sol' (i) (r s : K) : ∃ x, T (u+u) (h i) x = r ∧ T v (h i) x = s := by
    obtain ⟨y,h1,h2⟩ := sol i (r/2) s
    refine ⟨y,?_,h2⟩
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply,h1,← two_mul,mul_div_cancel₀ _ odd]
  obtain ⟨y,hy⟩ := center D odd law _ _ again sol'
  have eq : x = y := by
    apply sub_eq_zero.mp
    apply sep
    intro z
    have e1 := (hx z).2
    have e2 := (hy z).2
    rw [map_add] at e1 e2
    rw [map_sub]
    linear_combination e1 - e2
  subst y
  obtain ⟨z,hz⟩ := large
  have e1 := (hx z).1
  have e2 := (hy z).1
  simp only [map_add,LinearMap.add_apply] at e1 e2
  apply hz
  apply mul_left_cancel₀ odd
  rw [mul_zero]
  linear_combination e2 - 2*e1

variable [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]

theorem good_of_free {G : SimpleGraph (V × K)}
    (room : 9 < (univ.image (fun a : V × K => a+a)).card)
    (edge : ∀ x y, x ≠ y → f (x.1+y.1) = x.2+y.2 → G.Adj x y)
    (free : ¬K33.IsContained G) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) (ne : u ≠ v) :
    Good f u v := by
  intro x r s hr hs diff e1 e2 e3 e4
  let a : Fin 3 → V := ![0,u,v]
  let z : Fin 3 → V := ![x,x+r,x+s]
  let l (i) : V × K := (a i,f (x + a i)-f x)
  let m (j) : V × K := (z j,f (z j))
  have al : Function.Injective a := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [a,hu,hv,ne,hu.symm,hv.symm,ne.symm]
  have zm : Function.Injective z := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [z,hr,hs,diff,hr.symm,hs.symm,diff.symm]
  have ok (i j) : f (a i + z j) = (f (x + a i) - f x) + f (z j) := by
    rw [add_comm,← sub_eq_iff_eq_add]
    fin_cases i <;> fin_cases j <;> simp [a,z,e1,e2,e3,e4]
  let bad := univ.image (fun p : Fin 3 × Fin 3 => m p.2 - l p.1)
  have size : bad.card ≤ 9 := card_image_le.trans (by simp)
  obtain ⟨b,hb,avoid⟩ := exists_mem_notMem_of_card_lt_card (size.trans_lt room)
  obtain ⟨t,_,rfl⟩ := mem_image.mp hb
  let g (i) := l i + t
  let w (j) := m j - t
  have gi : Function.Injective g := fun i j h => al (congrArg Prod.fst (show l i = l j from add_right_cancel h))
  have wi : Function.Injective w := fun i j h => zm (congrArg Prod.fst (show m i = m j from sub_left_inj.mp h))
  refine free (k33_iff.mpr ⟨g,w,gi,wi,fun i j => edge _ _ ?_ ?_⟩)
  · intro eq
    apply avoid
    refine mem_image.mpr ⟨(i,j),mem_univ _,?_⟩
    change m j - l i = t+t
    calc
      _ = w j - g i + (t+t) := by unfold w g; abel
      _ = _ := by rw [eq]; abel
  · have xy : g i + w j = l i + m j := by unfold g w; abel
    change f (g i + w j).1 = (g i + w j).2
    rw [xy]
    exact ok _ _

end Ramsey567.Derivative

namespace Ramsey567.Derivative
open SimpleGraph Erdos567 Finset
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype K] [Fintype V] [DecidableEq V]

def line (K : Type) [Field K] [Fintype K] [Module K V] (v : V) := univ.image (fun a : K => a • v)

def Spans (K : Type) [Field K] [Module K V] (v w : V) :=
  ∀ x : V, ∃ a b : K, x = a • v + b • w

private lemma sym_span {v w : V} (s : Spans K v w) : Spans K w v := by
  intro x
  obtain ⟨a,b,h⟩ := s x
  exact ⟨b,a,h.trans (add_comm _ _)⟩

private lemma zero_line (v : V) : (0 : V) ∈ line K v :=
  mem_image.mpr ⟨0,mem_univ _,zero_smul _ _⟩

private lemma avoid_line {v w : V} (hw : w ∉ line K v)
    {a b : K} (hb : b ≠ 0) : a • v ≠ b • w := by
  intro eq
  apply hw
  refine mem_image.mpr ⟨b⁻¹*a,mem_univ _,?_⟩
  rw [← smul_smul,eq,inv_smul_smul₀ hb]

private lemma gen (card : Fintype.card V = Fintype.card K ^ 2)
    {v w : V} (hv : v ≠ 0) (hw : w ∉ line K v) : Spans K v w := by
  let p (z : K × K) := z.1 • v + z.2 • w
  have inj : Function.Injective p := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    change a • v + b • w = c • v + d • w at e
    have eq : (a-c) • v = (d-b) • w := by
      rw [sub_smul,sub_smul]
      rw [sub_eq_sub_iff_add_eq_add]
      exact e.trans (add_comm _ _)
    have db : d = b := by_contra (fun he => avoid_line hw (sub_ne_zero.mpr he) eq)
    subst d
    have ac : a = c := by
      by_contra he
      exact smul_ne_zero (sub_ne_zero.mpr he) hv (by rw [eq,sub_self,zero_smul])
    rw [ac]
  have onto := ((Fintype.bijective_iff_injective_and_card p).mpr
    ⟨inj,by rw [Fintype.card_prod,card,sq]⟩).surjective
  intro x
  obtain ⟨⟨a,b⟩,h⟩ := onto x
  exact ⟨a,b,h.symm⟩

private lemma outside (card : Fintype.card V = Fintype.card K ^ 2)
    (q : 5 ≤ Fintype.card K) (S : Finset V) (size : S.card ≤ 5) :
    ∃ x : V, x ≠ 0 ∧ ∀ v ∈ S, x ∉ line K v := by
  classical
  let C (v : V) := (line K v).erase 0
  have le (v : V) (_ : v ∈ S) : (C v).card ≤ Fintype.card K - 1 := by
    have h : (line K v).card ≤ Fintype.card K := card_image_le.trans (card_univ.le)
    have e := card_erase_add_one (zero_line (K := K) v)
    unfold C
    omega
  have tot : (insert (0 : V) (S.biUnion C)).card < (univ : Finset V).card := by
    rw [card_univ,card]
    have h : (S.biUnion C).card ≤ 5*(Fintype.card K-1) := card_biUnion_le.trans
      ((sum_le_sum le).trans (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ size))
    apply lt_of_le_of_lt (card_insert_le _ _)
    have e := Nat.mul_le_mul_right (Fintype.card K) q
    rw [sq]
    omega
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card tot
  have nz : x ≠ 0 := fun h => hx (mem_insert.mpr (Or.inl h))
  exact ⟨x,nz,fun v hv h => hx (mem_insert.mpr (Or.inr
    (mem_biUnion.mpr ⟨v,hv,mem_erase.mpr ⟨nz,h⟩⟩)))⟩

end Ramsey567.Derivative

namespace Ramsey567.Derivative
open SimpleGraph Erdos567 Finset
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype K] [Fintype V] [DecidableEq V]
  {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K}

def Singular (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (x : V) :=
  ∃ y ≠ (0 : V), ∀ z, T x y z = 0

def Symmetric (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :=
  (∀ a b c, T a b c = T b a c) ∧ (∀ a b c, T a b c = T a c b)

def Active (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) :=
  ∀ x : V, x ≠ 0 → ∃ y z, T x y z ≠ 0

private lemma vanish {x y : V} (span : Spans K x y) (l : V →ₗ[K] K)
    (hx : l x = 0) (hy : l y = 0) (z : V) : l z = 0 := by
  obtain ⟨a,b,rfl⟩ := span z
  simp [hx,hy]

private lemma radical (sym : Symmetric T) (active : Active T)
    {u v z : V} (span : Spans K u v) (nz : z ≠ 0)
    (hu : ∀ t, T u z t = 0) (hv : ∀ t, T v z t = 0) : False := by
  obtain ⟨x,y,h⟩ := active z nz
  apply h
  obtain ⟨a,b,rfl⟩ := span x
  rw [sym.1]
  simp [hu,hv]

/-- At most two projective directions of an active symmetric binary
cubic tensor can give singular contractions. -/
theorem two_lines (card : Fintype.card V = Fintype.card K ^ 2)
    (sym : Symmetric T) (active : Active T) :
    ∃ a b : V, ∀ w, Singular T w → w ∈ line K a ∨ w ∈ line K b := by
  by_cases first : ∃ u : V, u ≠ 0 ∧ Singular T u
  case neg =>
    exact ⟨0,0,fun w h => Or.inl (by
      have eq : w = 0 := of_not_not (fun he => first ⟨w,he,h⟩)
      rw [eq]; exact zero_line _)⟩
  obtain ⟨u,nu,x,nx,hx⟩ := first
  by_cases second : ∃ v, v ∉ line K u ∧ Singular T v
  case neg =>
    exact ⟨u,u,fun w h => Or.inl (of_not_not (fun he => second ⟨w,he,h⟩))⟩
  obtain ⟨v,nv,y,ny,hy⟩ := second
  have uv := gen card nu nv
  have xy : Spans K x y := by
    apply gen card nx
    intro e
    obtain ⟨a,_,eq⟩ := mem_image.mp e
    exact radical sym active uv ny (fun t => by rw [← eq]; simp [hx]) hy
  refine ⟨u,v,?_⟩
  rintro w ⟨z,nz,hz⟩
  obtain ⟨a,b,rfl⟩ := uv w
  by_cases ha : a = 0
  · right
    rw [ha,zero_smul,zero_add]
    exact mem_image_of_mem _ (mem_univ b)
  by_cases hb : b = 0
  · left
    rw [hb,zero_smul,add_zero]
    exact mem_image_of_mem _ (mem_univ a)
  have ex := hz x
  have ey := hz y
  have zx : T u z x = 0 := (sym.2 _ _ _).trans (hx z)
  have zy : T v z y = 0 := (sym.2 _ _ _).trans (hy z)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    zx,zy,mul_zero,zero_add,add_zero] at ex ey
  exact (radical sym active uv nz
    (vanish xy _ zx ((mul_eq_zero.mp ey).resolve_left ha))
    (vanish xy _ ((mul_eq_zero.mp ex).resolve_left hb) zy)).elim

end Ramsey567.Derivative

namespace Ramsey567.Derivative
open SimpleGraph Erdos567 Finset
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype K] [Fintype V] [DecidableEq V]
  {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K}

theorem four_good (card : Fintype.card V = Fintype.card K ^ 2)
    (q : 5 ≤ Fintype.card K) (sym : Symmetric T) (active : Active T) :
    ∃ h : Fin 4 → V, Directions K h ∧ ∀ i, ¬ Singular T (h i) := by
  obtain ⟨a,b,cov⟩ := two_lines card sym active
  have two : ({a,b} : Finset V).card ≤ 2 := card_le_two
  obtain ⟨u,nu,hu⟩ := outside card q {a,b} (by omega)
  have three : ({u,a,b} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ two)
  obtain ⟨v,nv,hv⟩ := outside card q {u,a,b} (by omega)
  have four : ({v,u,a,b} : Finset V).card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ three)
  obtain ⟨x,nx,hx⟩ := outside card q {v,u,a,b} (by omega)
  have five : ({x,v,u,a,b} : Finset V).card ≤ 5 := (card_insert_le _ _).trans (Nat.succ_le_succ four)
  obtain ⟨y,ny,hy⟩ := outside card q {x,v,u,a,b} five
  let h : Fin 4 → V := ![u,v,x,y]
  have nz (i) : h i ≠ 0 := by fin_cases i <;> first | exact nu | exact nv | exact nx | exact ny
  have later (i j : Fin 4) (lt : i < j) : h j ∉ line K (h i) := by
    fin_cases i <;> fin_cases j <;> simp [h] at lt ⊢
    all_goals first
      | exact hv _ (by simp)
      | exact hx _ (by simp)
      | exact hy _ (by simp)
  have span (i j : Fin 4) (ne : i ≠ j) : Spans K (h i) (h j) := by
    rcases lt_or_gt_of_ne ne with e|e
    · exact gen card (nz _) (later _ _ e)
    · exact sym_span (gen card (nz _) (later _ _ e))
  refine ⟨h,⟨nz,span,?_⟩,?_⟩
  · intro i j ne r s hr hs
    rcases lt_or_gt_of_ne ne with e|e
    · exact avoid_line (later _ _ e) hs
    · exact (avoid_line (later _ _ e) hr).symm
  · intro i bad
    rcases cov _ bad with e|e
    all_goals fin_cases i <;> first
      | exact hu _ (by simp) e
      | exact hv _ (by simp) e
      | exact hx _ (by simp) e
      | exact hy _ (by simp) e

end Ramsey567.Derivative

namespace Ramsey567.Derivative
open SimpleGraph Erdos567 Finset
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype K] [Fintype V] [DecidableEq V]
  {f : V → K} {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K} {B : V →ₗ[K] V →ₗ[K] K}

private lemma double_ne {x : V} (odd : (2:K) ≠ 0) (nz : x ≠ 0) : x+x ≠ 0 := by
  rw [← two_smul K]
  exact smul_ne_zero odd nz

private lemma active_of_good (card : Fintype.card V = Fintype.card K ^ 2)
    (q : 5 ≤ Fintype.card K) (odd : (2:K) ≠ 0)
    (law : Law f T B)
    (good : ∀ u v : V, u ≠ 0 → v ≠ 0 → u ≠ v → Good f u v) : Active T := by
  intro u hu
  by_contra! silent
  have large : Fintype.card K < Fintype.card V := by
    rw [card,sq]
    exact lt_of_lt_of_le (by omega : Fintype.card K < 5*Fintype.card K)
      (Nat.mul_le_mul_right _ q)
  have no : ¬Function.Injective (B u) := fun hi => large.not_ge (Fintype.card_le_of_injective _ hi)
  unfold Function.Injective at no
  push Not at no
  obtain ⟨x,y,eq,ne⟩ := no
  let h := x-y
  have nz : h ≠ 0 := sub_ne_zero.mpr ne
  have bh : B u h = 0 := by unfold h; rw [map_sub,eq,sub_self]
  have e (z : V) (hz : z ≠ 0) : z ≠ z+z := fun h =>
    hz (add_left_cancel (show z+z = z+0 by rw [add_zero]; exact h.symm))
  apply good u (u+u) hu (double_ne odd hu) (e _ hu) 0 h (h+h) nz (double_ne odd nz) (e _ nz)
  all_goals
    apply sub_eq_zero.mp
    rw [law]
    simp only [map_add,LinearMap.add_apply,silent,bh,add_zero]

private lemma solves {h u v : V} (card : Fintype.card V = Fintype.card K ^ 2)
    (sym : Symmetric T) (reg : ¬Singular T h) (s : Spans K u v)
    (a b : K) : ∃ x, T u h x = a ∧ T v h x = b := by
  let p (x) := (T u h x,T v h x)
  have inj : Function.Injective p := by
    intro x y he
    have e1 : T u h (x-y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst he)
    have e2 : T v h (x-y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.snd he)
    by_contra ne
    apply reg
    refine ⟨x-y,sub_ne_zero.mpr ne,vanish s _ ?_ ?_⟩
    · rw [sym.2,sym.1]; exact e1
    · rw [sym.2,sym.1]; exact e2
  obtain ⟨x,hx⟩ := ((Fintype.bijective_iff_injective_and_card p).mpr
    ⟨inj,by rw [Fintype.card_prod,card,sq]⟩).surjective (a,b)
  exact ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩

/-- No third-order law can have all pairs of distinct nonzero derivatives
at most two-to-one in an odd plane of order at least five. -/
theorem not_good (card : Fintype.card V = Fintype.card K ^ 2)
    (q : 5 ≤ Fintype.card K) (odd : (2:K) ≠ 0)
    (sym : Symmetric T) (law : Law f T B) :
    ¬∀ u v : V, u ≠ 0 → v ≠ 0 → u ≠ v → Good f u v := by
  intro good
  obtain ⟨h,D,reg⟩ := four_good card q sym (active_of_good card q odd law good)
  let u := h 0
  let v := h 1
  have ne : u ≠ v := by
    simpa [u,v] using D.apart 0 1 (by decide) 1 1 one_ne_zero one_ne_zero
  have ne' : u+u ≠ v := by
    simpa [u,v,two_smul] using D.apart 0 1 (by decide) 2 1 odd one_ne_zero
  have sep (x) (hx : ∀ z, T v z x = 0) : x = 0 := by
    by_contra hne
    exact reg 1 ⟨x,hne,fun z => (sym.2 _ _ _).trans (hx z)⟩
  have big : ∃ z, T u z u ≠ 0 := by
    by_contra! hz
    exact reg 0 ⟨u,D.nz _,fun z => (sym.2 _ _ _).trans (hz z)⟩
  exact incompatible D odd law u v (good _ _ (D.nz _) (D.nz _) ne)
    (good _ _ (double_ne odd (D.nz _)) (D.nz _) ne')
    (fun i => solves card sym (reg i) (D.span 0 1 (by decide))) sep big

/-- A sum graph over the full graph of a function satisfying the law
necessarily contains K33. -/
theorem forced [DecidableEq K] {G : SimpleGraph (V × K)}
    (card : Fintype.card V = Fintype.card K ^ 2)
    (q : 5 ≤ Fintype.card K) (odd : (2:K) ≠ 0)
    (sym : Symmetric T) (law : Law f T B)
    (edge : ∀ x y, x ≠ y → f (x.1+y.1) = x.2+y.2 → G.Adj x y) :
    K33.IsContained G := by
  have room : 9 < (univ.image (fun a : V × K => a+a)).card := by
    have hi : Function.Injective (fun a : V × K => a+a) := by
      intro x y h
      by_contra ne
      apply double_ne odd (sub_ne_zero.mpr ne)
      calc
        _ = (x+x) - (y+y) := by abel
        _ = _ := by rw [show x+x = y+y from h,sub_self]
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_prod,card]
    exact lt_of_lt_of_le (by decide : 9 < 5^2*5) (Nat.mul_le_mul (Nat.pow_le_pow_left q _) q)
  by_contra free
  exact not_good card q odd sym law (fun _ _ hu hv ne => good_of_free room edge free hu hv ne)

end Ramsey567.Derivative

namespace Ramsey567.Derivative
open SimpleGraph Erdos567 Finset
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem cubic_law (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (B : V →ₗ[K] V →ₗ[K] K)
    (l : V →ₗ[K] K) (c : K) (sym : Symmetric T) (sb : ∀ x y, B x y = B y x) :
    Law (fun x => T x x x + B x x + l x + c) ((3:K) • T) ((2:K) • B) := by
  intro x s h
  simp only [map_add,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,sym.1,sym.2,sb]
  ring

theorem cubic_forced [Fintype K] [Fintype V] [DecidableEq V] [DecidableEq K]
    {G : SimpleGraph (V × K)}
    (card : Fintype.card V = Fintype.card K ^ 2)
    (q : 5 ≤ Fintype.card K) (odd : (2:K) ≠ 0)
    (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (B : V →ₗ[K] V →ₗ[K] K)
    (l : V →ₗ[K] K) (c : K) (sym : Symmetric T) (sb : ∀ x y, B x y = B y x)
    (edge : ∀ x y, x ≠ y →
      let z := x.1+y.1
      T z z z + B z z + l z + c = x.2+y.2 → G.Adj x y) :
    K33.IsContained G := by
  refine forced card q odd ?_ (cubic_law T B l c sym sb) edge
  constructor
  · intro a b d
    simp only [LinearMap.smul_apply,sym.1]
  · intro a b d
    simp only [LinearMap.smul_apply,sym.2]

end Ramsey567.Derivative

/-! ## Two-path tests at one pole -/

namespace Ramsey567.Rect
open Finset SimpleGraph Erdos567
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b : Finset V} {p : V}

def common (G : SimpleGraph V) [DecidableRel G.Adj] (b : Finset V) (x y : V) :=
  nbr G b x ∩ nbr G b y

def heavy (G : SimpleGraph V) [DecidableRel G.Adj] (b : Finset V) (x y : V) :=
  x ≠ y ∧ 4 < (common G b x y).card

lemma heavy_symm {x y : V} (h : heavy G b x y) : heavy G b y x :=
  ⟨h.1.symm, by simpa [common,inter_comm] using h.2⟩

private lemma fourth {s : Finset V} (h : 4 < s.card) (x y z w : V) :
    ∃ t ∈ s, t ≠ x ∧ t ≠ y ∧ t ≠ z ∧ t ≠ w := by
  have sm : ({x,y,z,w} : Finset V).card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  obtain ⟨t,ht,hn⟩ := exists_mem_notMem_of_card_lt_card (sm.trans_lt h)
  exact ⟨t,ht,by simpa using hn⟩

/-- Among the neighbors of a neighbor q of p, apart from p itself, the
pairs with five common neighbors in b ⊆ N(p) form a triangle-free graph.
The two sides of the incidence relation are allowed to overlap. -/
theorem no_heavy (free : ¬Q3.IsContained G) (hp : p ∉ a)
    (hub : ∀ t ∈ b, G.Adj p t) {q : V} (hq : q ∈ b)
    {x y z : V} (hx : x ∈ nbr G a q) (hy : y ∈ nbr G a q) (hz : z ∈ nbr G a q)
    (hxy : heavy G b x y) (hyz : heavy G b y z) (hzx : heavy G b z x) : False := by
  obtain ⟨u,hu,uq,uz,_,_⟩ := fourth hxy.2 q z q q
  obtain ⟨v,hv,vq,vx,vu,_⟩ := fourth hyz.2 q x u q
  obtain ⟨w,hw,wq,wy,wu,wv⟩ := fourth hzx.2 q y u v
  obtain ⟨⟨ub,xu⟩,_,yu⟩ := (show (u ∈ b ∧ G.Adj x u) ∧ (u ∈ b ∧ G.Adj y u) by
    simpa [common] using hu)
  obtain ⟨⟨vb,yv⟩,_,zv⟩ := (show (v ∈ b ∧ G.Adj y v) ∧ (v ∈ b ∧ G.Adj z v) by
    simpa [common] using hv)
  obtain ⟨⟨wb,zw⟩,_,xw⟩ := (show (w ∈ b ∧ G.Adj z w) ∧ (w ∈ b ∧ G.Adj x w) by
    simpa [common] using hw)
  obtain ⟨xa,qx⟩ := (mem G).mp hx
  obtain ⟨ya,qy⟩ := (mem G).mp hy
  obtain ⟨za,qz⟩ := (mem G).mp hz
  let L : Finset V := {p,x,y,z}
  let R : Finset V := {q,u,v,w}
  have dis : Disjoint L R := by
    have pq := (hub q hq).ne
    have pu := (hub u ub).ne
    have pv := (hub v vb).ne
    have pw := (hub w wb).ne
    simp [L,R,pq.symm,pu.symm,pv.symm,pw.symm,qx.ne,qy.ne,qz.ne,xu.ne.symm,yu.ne.symm,
      uz,vx,yv.ne.symm,zv.ne.symm,xw.ne.symm,wy,zw.ne.symm]
  have sub (t) (ht : t ∈ R) : t ∈ b := by
    simp only [R,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  have leaf (t) (ht : t ∈ L) (ha : t ∈ a) (e : G.Adj q t) :
      t ∈ (nbr G L q).erase p :=
    mem_erase.mpr ⟨fun h => hp (h ▸ ha),(mem G).mpr ⟨ht,e⟩⟩
  have tip (t) (ht : t ∈ R) (ne : t ≠ q) : t ∈ (nbr G R p).erase q :=
    mem_erase.mpr ⟨ne,(mem G).mpr ⟨ht,hub t (sub _ ht)⟩⟩
  exact local_hex free dis (show p ∈ L by simp [L]) (show q ∈ R by simp [R])
    x (leaf _ (by simp [L]) xa qx) y (leaf _ (by simp [L]) ya qy)
    z (leaf _ (by simp [L]) za qz) u (tip _ (by simp [R]) uq)
    v (tip _ (by simp [R]) vq) w (tip _ (by simp [R]) wq)
    hxy.1 hzx.1.symm hyz.1 vu.symm wu.symm wv.symm xu yu yv zv zw xw

end Ramsey567.Rect

namespace Ramsey567.Rect
open Finset SimpleGraph Erdos567
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b : Finset V} {p : V}

/-- Weighted form of the triangle-free bound, without a division by two.
The relation records ordered pairs, allowing unequal masses. -/
theorem light_mass (a : Finset V) (w : V → ℕ) (R : V → V → Prop)
    [DecidableRel R] (sym : ∀ x y, R x y → R y x)
    (no : ∀ x ∈ a, ∀ y ∈ a, ∀ z ∈ a, R x y → R y z → R z x → False) :
    (∑ x ∈ a, w x)^2 ≤ 2*(∑ x ∈ a, ∑ y ∈ a, if R x y then 0 else w x*w y) := by
  by_cases ha : a.Nonempty
  · let row (x : V) := a.filter (R x)
    let rest (x : V) := a \ row x
    obtain ⟨x,hx,maximal⟩ := exists_max_image a (fun x => ∑ y ∈ row x, w y) ha
    have split (t) : (∑ u ∈ row t, w u) + (∑ u ∈ rest t, w u) = ∑ u ∈ a, w u :=
      (add_comm _ _).trans (sum_sdiff (filter_subset _ _))
    have expand (t) : (∑ y ∈ a, if R t y then 0 else w t*w y) =
        w t * ∑ y ∈ rest t, w y := by
      have e : rest t = a.filter (fun y => ¬R t y) := by
        ext u
        simp [rest,row]
        exact fun h => Or.inl h
      rw [e,mul_sum,sum_filter]
      simp only [ite_not]
    simp_rw [expand]
    have decomp : (∑ t ∈ rest x, w t * ∑ y ∈ rest t, w y) +
        (∑ t ∈ row x, w t * ∑ y ∈ rest t, w y) =
        ∑ t ∈ a, w t * ∑ y ∈ rest t, w y := sum_sdiff (filter_subset (R x) a)
    rw [← decomp, add_comm]
    let h := ∑ y ∈ row x, w y
    let l := ∑ y ∈ rest x, w y
    have rh : h^2 ≤ ∑ t ∈ row x, w t * ∑ y ∈ rest t, w y := by
      rw [pow_two]
      change (∑ u ∈ row x, w u) * h ≤ _
      rw [sum_mul]
      refine sum_le_sum fun t ht => Nat.mul_le_mul_left _ (sum_le_sum_of_subset ?_)
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      obtain ⟨ht,f⟩ := mem_filter.mp ht
      exact mem_sdiff.mpr ⟨hy,fun h => no x hx t ht y hy f (mem_filter.mp h).2 (sym _ _ e)⟩
    have rl : l^2 ≤ ∑ t ∈ rest x, w t * ∑ y ∈ rest t, w y := by
      rw [pow_two]
      change (∑ u ∈ rest x, w u) * l ≤ _
      rw [sum_mul]
      refine sum_le_sum fun t ht => Nat.mul_le_mul_left _ ?_
      have mx := maximal t (mem_sdiff.mp ht).1
      unfold l
      have s1 := split x
      have s2 := split t
      omega
    have eq : h+l = ∑ u ∈ a, w u := split x
    rw [← eq]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (Nat.add_le_add rh rl))
    nlinarith only [Incidence.products h l]
  · simp [not_nonempty_iff_eq_empty.mp ha]

end Ramsey567.Rect

namespace Ramsey567.Rect
open Finset SimpleGraph Erdos567
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b : Finset V} {p : V}

theorem pairs_swap (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Finset V) (f : V → V → ℕ) :
    (∑ q ∈ b, ∑ x ∈ nbr G a q, ∑ y ∈ nbr G a q, f x y) =
      ∑ x ∈ a, ∑ y ∈ a, (common G b x y).card * f x y := by
  let g (q x y : V) := if G.Adj q x ∧ G.Adj q y then f x y else 0
  calc
    _ = ∑ q ∈ b, ∑ x ∈ a, ∑ y ∈ a, g q x y := by
      refine sum_congr rfl fun q _ => ?_
      unfold nbr
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_filter]
      by_cases h : G.Adj q x <;> simp [g,h]
    _ = ∑ x ∈ a, ∑ q ∈ b, ∑ y ∈ a, g q x y := sum_comm
    _ = ∑ x ∈ a, ∑ y ∈ a, ∑ q ∈ b, g q x y :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      have eq : common G b x y = b.filter (fun q => G.Adj q x ∧ G.Adj q y) := by
        ext t
        simp [common,G.adj_comm t x,G.adj_comm t y,and_assoc,and_left_comm]
      unfold g
      rw [← sum_filter,sum_const,smul_eq_mul,eq]

theorem pairs_cap {c : ℕ} (a b : Finset V) (w : V → ℕ) (f : V → V → ℕ)
    (diag : ∀ x ∈ a, f x x ≤ w x * w x)
    (off : ∀ x ∈ a, ∀ y ∈ a, x ≠ y → (common G b x y).card * f x y ≤ c*(w x*w y)) :
    (∑ q ∈ b, ∑ x ∈ nbr G a q, ∑ y ∈ nbr G a q, f x y) ≤
      c * (∑ x ∈ a, w x)^2 + ∑ x ∈ a, deg G b x * (w x)^2 := by
  rw [pairs_swap,pow_two, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [mul_sum, mul_sum]
  have e : deg G b x * w x ^ 2 = ∑ y ∈ a, if x = y then deg G b x * w x ^ 2 else 0 :=
    by simp [hx]
  rw [e,← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  by_cases ne : x = y
  · subst y
    rw [ite_eq_left rfl,pow_two]
    have eq : (common G b x x).card = deg G b x := by simp [common,deg]
    rw [eq]
    exact le_add_left (Nat.mul_le_mul_left _ (diag x hx))
  · rw [ite_eq_right ne,add_zero]
    exact off x hx y hy ne

theorem cube_moment (free : ¬Q3.IsContained G) (hp : p ∉ a)
    (hub : ∀ t ∈ b, G.Adj p t) (w : V → ℕ) :
    (∑ q ∈ b, (∑ x ∈ nbr G a q, w x)^2) ≤
      2 * (4 * (∑ x ∈ a, w x)^2 + ∑ x ∈ a, deg G b x * (w x)^2) := by
  classical
  let f (x y : V) := if heavy G b x y then 0 else w x*w y
  have sm (q) (hq : q ∈ b) :
      (∑ x ∈ nbr G a q, w x)^2 ≤ 2*(∑ x ∈ nbr G a q, ∑ y ∈ nbr G a q, f x y) :=
    light_mass _ w (heavy G b) (fun _ _ h => heavy_symm h)
      (fun _ hx _ hy _ hz => no_heavy free hp hub hq hx hy hz)
  have bd := sum_le_sum sm
  rw [← mul_sum] at bd
  refine bd.trans (Nat.mul_le_mul_left _ (pairs_cap a b w f ?_ ?_))
  · intro x _
    simp [f,heavy]
  · intro x _ y _ h
    by_cases e : heavy G b x y
    · simp [f,e]
    rw [show f x y = w x*w y by simp [f,e]]
    exact Nat.mul_le_mul_right _ (le_of_not_gt (fun h' => e ⟨h,h'⟩))

end Ramsey567.Rect

namespace Ramsey567.Rect
open Finset SimpleGraph Erdos567
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b : Finset V} {p : V}

theorem common_cap (free : ¬K33.IsContained G) (hub : ∀ t ∈ b, G.Adj p t)
    {x y : V} (xp : x ≠ p) (yp : y ≠ p) (ne : x ≠ y) :
    (common G b x y).card ≤ 2 := by
  by_contra! h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card ↥(common G b x y) by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact h)
  refine thin33 free ![p,x,y] (fun i => (e i).val) ?_
    (Subtype.val_injective.comp e.injective) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [xp,yp,ne,xp.symm,yp.symm,ne.symm]
  · intro i j
    obtain ⟨h1,h2⟩ := mem_inter.mp (e j).property
    obtain ⟨ht,hx⟩ := (mem G).mp h1
    have hy := ((mem G).mp h2).2
    fin_cases i
    · exact hub _ ht
    · exact hx
    · exact hy

theorem k33_moment (free : ¬K33.IsContained G) (hp : p ∉ a)
    (hub : ∀ t ∈ b, G.Adj p t) (w : V → ℕ) :
    (∑ q ∈ b, (∑ x ∈ nbr G a q, w x)^2) ≤
      2 * (∑ x ∈ a, w x)^2 + ∑ x ∈ a, deg G b x * (w x)^2 := by
  let f (x y : V) := w x*w y
  have eq (s : Finset V) : (∑ x ∈ s, w x)^2 = ∑ x ∈ s, ∑ y ∈ s, f x y := by
    rw [pow_two,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  refine (le_of_eq (sum_congr rfl fun _ _ => eq _)).trans (pairs_cap a b w f
    (fun _ _ => le_rfl) ?_)
  intro x hx y hy ne
  exact Nat.mul_le_mul_right _ (common_cap free hub
    (fun e => hp (e ▸ hx)) (fun e => hp (e ▸ hy)) ne)

theorem cube_local (free : ¬Q3.IsContained G) (hp : p ∉ a)
    (hub : ∀ t ∈ b, G.Adj p t) :
    (∑ q ∈ b, deg G a q ^ 2) ≤ 8*a.card^2 + 2*count G a b := by
  have h := cube_moment free hp hub (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,one_pow,mul_add,← mul_assoc] at h
  exact h

theorem k33_local (free : ¬K33.IsContained G) (hp : p ∉ a)
    (hub : ∀ t ∈ b, G.Adj p t) :
    (∑ q ∈ b, deg G a q ^ 2) ≤ 2*a.card^2 + count G a b := by
  have h := k33_moment free hp hub (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,one_pow] at h
  exact h

end Ramsey567.Rect

/-! ## Simultaneous pruning by degree and triangles -/

namespace Ramsey567.Peel
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {D : Finset (V × V)}

/-- S is the set of live vertices. D marks the two orientations of each
edge lost to a triangle test, separately from removal of whole vertices. -/
def live (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (D : Finset (V × V)) (x : V) :=
  S.filter (fun y => G.Adj x y ∧ (x,y) ∉ D)

def holes (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (D : Finset (V × V)) :=
  (univ : Finset (V × V)).filter fun e =>
    G.Adj e.1 e.2 ∧ e ∉ D ∧ ¬(e.1 ∈ S ∧ e.2 ∈ S)

def seen (S : Finset V) (D : Finset (V × V)) (x y : V) :=
  (x,y) ∈ D ∨ (x ∈ S ∧ y ∈ S)

def twice (S : Finset V) (D : Finset (V × V)) (x y z : V) :=
  (seen S D x y ∧ seen S D y z) ∨ (seen S D y z ∧ seen S D z x) ∨
    (seen S D z x ∧ seen S D x y)

/-- Keep track of triangles with at least one marked edge and at least two
edges still present or marked. A triangle with two marks is never forgotten. -/
noncomputable def burnt (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (D : Finset (V × V)) :=
  (univ : Finset (V × V × V)).filter fun p =>
    let x := p.1
    let y := p.2.1
    let z := p.2.2
    G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧ ((x,y) ∈ D ∨ (y,z) ∈ D ∨ (z,x) ∈ D) ∧
      twice S D x y z

def Good (G : SimpleGraph V) [DecidableRel G.Adj] (d t : ℕ) (S : Finset V) (D : Finset (V × V)) :=
  (∀ x y, (x,y) ∈ D → (y,x) ∈ D ∧ G.Adj x y) ∧
  (holes G S D).card ≤ 2*d*(univ \ S).card ∧
  (burnt G S D).card ≤ 6*t*D.card

omit [Fintype V] [DecidableEq V] in
private lemma twice_mono {T : Finset V} {E : Finset (V × V)}
    (h : ∀ x y, seen T E x y → seen S D x y) {x y z : V}
    (m : twice T E x y z) : twice S D x y z := by
  rcases m with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨h _ _ a,h _ _ b⟩
  · exact Or.inr (Or.inl ⟨h _ _ a,h _ _ b⟩)
  · exact Or.inr (Or.inr ⟨h _ _ a,h _ _ b⟩)

theorem erase_good {d t : ℕ} (h : Good G d t S D) {x : V} (hx : x ∈ S)
    (small : (live G S D x).card ≤ d) : Good G d t (S.erase x) D := by
  let L := live G S D x
  have sub : holes G (S.erase x) D ⊆ holes G S D ∪
      (L.image (fun z => (x,z)) ∪ L.image (fun z => (z,x))) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨_,e,n,old⟩ := mem_filter.mp hp
    by_cases hab : a ∈ S ∧ b ∈ S
    · apply mem_union_right
      change ¬(a ∈ S.erase x ∧ b ∈ S.erase x) at old
      by_cases ha : a = x
      · subst a
        exact mem_union_left _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨hab.2,e,n⟩,rfl⟩)
      have hb : b = x := of_not_not fun hb =>
        old ⟨mem_erase.mpr ⟨ha,hab.1⟩,mem_erase.mpr ⟨hb,hab.2⟩⟩
      subst b
      exact mem_union_right _ (mem_image.mpr ⟨a,mem_filter.mpr
        ⟨hab.1,e.symm,fun he => n (h.1 _ _ he).1⟩,rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e,n,hab⟩)
  have old : burnt G (S.erase x) D ⊆ burnt G S D := by
    intro p hp
    obtain ⟨_,a,b,c,m,r⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_univ _,a,b,c,m,twice_mono (by
      rintro u v (l|⟨l,r⟩)
      · exact Or.inl l
      · exact Or.inr ⟨(mem_erase.mp l).2,(mem_erase.mp r).2⟩) r⟩
  refine ⟨h.1,?_,(card_le_card old).trans h.2.2⟩
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add h.2.1 ((card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans small) (card_image_le.trans small)))).trans ?_))
  have eq : (univ \ S.erase x).card = (univ \ S).card + 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _)]
    have hi := card_erase_add_one hx
    have hu := card_le_card (subset_univ S)
    omega
  rw [eq]
  exact le_of_eq (by ring)

end Ramsey567.Peel

namespace Ramsey567.Peel
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {D : Finset (V × V)}

private def block (x y z : V) : Finset (V × V × V) :=
  {(x,y,z),(y,x,z),(x,z,y),(y,z,x),(z,x,y),(z,y,x)}

omit [Fintype V] in
private lemma block_card (x y z : V) : (block x y z).card ≤ 6 := by
  unfold block
  repeat' refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

omit [Fintype V] [DecidableEq V] in
private lemma all_live {x y z : V} (h : twice S D x y z)
    (xy : (x,y) ∉ D) (yz : (y,z) ∉ D) (zx : (z,x) ∉ D) : x ∈ S ∧ y ∈ S ∧ z ∈ S := by
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact ⟨(a.resolve_left xy).1,b.resolve_left yz⟩
  · exact ⟨(b.resolve_left zx).2,a.resolve_left yz⟩
  · exact ⟨(b.resolve_left xy).1,(b.resolve_left xy).2,(a.resolve_left zx).1⟩

private lemma new_triangles {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (sym : ∀ a b, (a,b) ∈ D → (b,a) ∈ D ∧ G.Adj a b) :
    burnt G S (insert (x,y) (insert (y,x) D)) ⊆ burnt G S D ∪
      (live G S D x ∩ live G S D y).biUnion (block x y) := by
  let E := insert (x,y) (insert (y,x) D)
  have old (a b) (h : seen S E a b) : seen S D a b := by
    rcases h with h|h
    · simp only [E,mem_insert,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|h
      · exact Or.inr ⟨hx,hy⟩
      · exact Or.inr ⟨hy,hx⟩
      · exact Or.inl h
    · exact Or.inr h
  rintro ⟨a,b,c⟩ h
  obtain ⟨_,ab,bc,ca,m,k⟩ := mem_filter.mp h
  have two : twice S D a b c := twice_mono old k
  by_cases z : (a,b) ∈ D ∨ (b,c) ∈ D ∨ (c,a) ∈ D
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ab,bc,ca,z,two⟩)
  obtain ⟨nab,nbc,nca⟩ := show (a,b) ∉ D ∧ (b,c) ∉ D ∧ (c,a) ∉ D by simpa using z
  obtain ⟨ha,hb,hc⟩ := all_live two nab nbc nca
  have lab : b ∈ live G S D a := mem_filter.mpr ⟨hb,ab,nab⟩
  have lbc : c ∈ live G S D b := mem_filter.mpr ⟨hc,bc,nbc⟩
  have lca : a ∈ live G S D c := mem_filter.mpr ⟨ha,ca,nca⟩
  have lba : a ∈ live G S D b := mem_filter.mpr ⟨ha,ab.symm,fun he => nab (sym _ _ he).1⟩
  have lcb : b ∈ live G S D c := mem_filter.mpr ⟨hb,bc.symm,fun he => nbc (sym _ _ he).1⟩
  have lac : c ∈ live G S D a := mem_filter.mpr ⟨hc,ca.symm,fun he => nca (sym _ _ he).1⟩
  apply mem_union_right
  change (a,b) ∈ E ∨ (b,c) ∈ E ∨ (c,a) ∈ E at m
  simp only [E,mem_insert,Prod.mk.injEq,nab,nbc,nca,or_false] at m
  rcases m with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨lac,lbc⟩,by simp [block]⟩
  · exact mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨lbc,lac⟩,by simp [block]⟩
  · exact mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨lba,lca⟩,by simp [block]⟩
  · exact mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨lca,lba⟩,by simp [block]⟩
  · exact mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨lcb,lab⟩,by simp [block]⟩
  · exact mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨lab,lcb⟩,by simp [block]⟩

theorem mark_good {d t : ℕ} (h : Good G d t S D) {x y : V} (hx : x ∈ S)
    (hy : y ∈ live G S D x) (small : (live G S D x ∩ live G S D y).card ≤ t) :
    Good G d t S (insert (x,y) (insert (y,x) D)) := by
  obtain ⟨hy,adj,n⟩ := mem_filter.mp hy
  let E := insert (x,y) (insert (y,x) D)
  have more : D.card < E.card := card_lt_card
    ⟨fun _ ha => mem_insert_of_mem (mem_insert_of_mem ha),
      fun z => n (z (mem_insert_self _ _))⟩
  have inc : holes G S E ⊆ holes G S D := by
    intro e he
    obtain ⟨_,a,b,c⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _,a,fun ht => b (mem_insert_of_mem (mem_insert_of_mem ht)),c⟩
  refine ⟨?_,(card_le_card inc).trans h.2.1,?_⟩
  · intro a b hab
    simp only [mem_insert,Prod.mk.injEq] at hab
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hab
    · exact ⟨by simp,adj⟩
    · exact ⟨by simp,adj.symm⟩
    · exact ⟨mem_insert_of_mem (mem_insert_of_mem (h.1 _ _ hab).1),(h.1 _ _ hab).2⟩
  · refine (card_le_card (new_triangles hx hy h.1)).trans
      ((card_union_le _ _).trans ((Nat.add_le_add h.2.2 (card_biUnion_le.trans
      (sum_le_sum (fun z _ => block_card x y z)))).trans ?_))
    rw [sum_const,smul_eq_mul]
    have hm := Nat.mul_le_mul_left (6*t) (show D.card+1 ≤ E.card from more)
    exact le_trans (by linarith only [small]) hm

end Ramsey567.Peel

namespace Ramsey567.Peel
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {D : Finset (V × V)}

theorem terminal (G : SimpleGraph V) [DecidableRel G.Adj] (d t : ℕ) :
    ∃ S D, Good G d t S D ∧ (∀ x ∈ S, d < (live G S D x).card) ∧
      ∀ x ∈ S, ∀ y ∈ live G S D x, t < (live G S D x ∩ live G S D y).card := by
  let L := (univ : Finset (Finset V × Finset (V × V))).filter
    (fun z => Good G d t z.1 z.2)
  have init : (univ,∅) ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp [Good,holes,burnt]
  obtain ⟨⟨S,D⟩,h,mx⟩ := exists_max_image L
    (fun z => (univ \ z.1).card + z.2.card) ⟨_,init⟩
  have good : Good G d t S D := (mem_filter.mp h).2
  have top (s E) (he : Good G d t s E) : (univ \ s).card + E.card ≤
      (univ \ S).card + D.card := mx (s,E) (mem_filter.mpr ⟨mem_univ _,he⟩)
  refine ⟨S,D,good,?_,?_⟩
  · intro x hx
    by_contra! h
    have e := top _ _ (erase_good good hx h)
    rw [card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _)] at e
    have hi := card_erase_add_one hx
    have hu := card_le_card (subset_univ S)
    omega
  · intro x hx y hy
    by_contra! h
    have e := top _ _ (mark_good good hx hy h)
    have more : D.card < (insert (x,y) (insert (y,x) D)).card := card_lt_card
      ⟨fun _ ha => mem_insert_of_mem (mem_insert_of_mem ha),
        fun z => (mem_filter.mp hy).2.2 (z (mem_insert_self _ _))⟩
    omega

def row {W : Type} [Fintype W] [DecidableEq W] (E : Finset (V × W)) (x : V) :=
  univ.filter fun y => (x,y) ∈ E

lemma rows {W : Type} [Fintype W] [DecidableEq W] (E : Finset (V × W)) :
    ∑ x, (row E x).card = E.card := by
  simp only [row,card_filter]
  rw [← Fintype.sum_prod_type (fun z : V × W => if z ∈ E then (1:ℕ) else 0)]
  simp

/-- Every ordered triangle with two marked spokes is charged to the
triangle budget, even if its center has since been erased. -/
theorem wedges {d t : ℕ} (h : Good G d t S D) :
    (∑ x, Scales.cross G (row D x) (row D x)) ≤ 6*t*D.card := by
  let T := burnt G S D
  refine le_trans ?_ h.2.2
  change _ ≤ T.card
  rw [← rows T]
  refine sum_le_sum fun x _ => ?_
  rw [← rows (row T x)]
  unfold Scales.cross
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := row D x)
    (f := fun y => (row (row T x) y).card) (fun _ => Nat.zero_le _))
  refine sum_le_sum fun y hy => card_le_card ?_
  intro z hz
  obtain ⟨hz,yz⟩ := mem_filter.mp hz
  have xy := (mem_filter.mp hy).2
  have zx := (h.1 _ _ (mem_filter.mp hz).2).1
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,
    mem_filter.mpr ⟨mem_univ _,(h.1 _ _ xy).2,yz,(h.1 _ _ zx).2,Or.inl xy,
      Or.inr (Or.inr ⟨Or.inl zx,Or.inl xy⟩)⟩⟩⟩

/-- Only O(t α n) directed edges can be lost to low triangle counts.
The estimate continues to hold with degree deletions interspersed. -/
theorem marks {d t k : ℕ} (h : Good G d t S D)
    (tiny : ∀ I : Finset V, Gᶜ.IsClique I → I.card ≤ k) :
    D.card ≤ 2*(4*(12*t+1)+2)*k*Fintype.card V := by
  let B := 12*t+1
  let L := (4*B+2)*k
  have one (x : V) : B*(row D x).card ≤
      Scales.cross G (row D x) (row D x) + L*B := by
    by_cases small : (row D x).card ≤ L
    · exact le_add_left (by rw [mul_comm]; exact Nat.mul_le_mul_right _ small)
    · have lo := Scales.subset_dense (G := G) (b := B) (row D x)
        (fun I hi => (Nat.mul_le_mul_left _ (tiny I hi)).trans_lt (not_le.mp small))
      exact le_add_right lo.le
  have all := sum_le_sum (s := univ) (fun x _ => one x)
  rw [← mul_sum,rows,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at all
  have step : B*D.card ≤ 6*t*D.card + Fintype.card V * (L*B) :=
    all.trans (Nat.add_le_add_right (wedges h) _)
  have pos : 0 < B := by unfold B; omega
  apply le_of_mul_le_mul_left _ pos
  rw [mul_assoc 2 _ k]
  change B*D.card ≤ B*(2*L*Fintype.card V)
  unfold B at step ⊢
  linarith only [step,Nat.zero_le D.card]

end Ramsey567.Peel

namespace Ramsey567.Peel
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {D : Finset (V × V)}

theorem lost {d t : ℕ} (h : Good G d t S D) :
    (∑ x ∈ univ \ S, G.degree x) ≤ D.card + 2*d*(univ \ S).card := by
  let E := holes G S D
  have sm (x) (hx : x ∈ univ \ S) : G.degree x ≤ (row D x).card + (row E x).card := by
    have sub : G.neighborFinset x ⊆ row D x ∪ row E x := by
      intro y hy
      by_cases m : (x,y) ∈ D
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,m⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
          ⟨mem_univ _,(G.mem_neighborFinset x y).mp hy,m,fun u => (mem_sdiff.mp hx).2 u.1⟩⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  have he := sum_le_sum sm
  rw [sum_add_distrib] at he
  refine he.trans (Nat.add_le_add ?_ (le_trans ?_ h.2.1))
  · rw [← rows D]
    exact sum_le_sum_of_subset (subset_univ _)
  · change _ ≤ E.card
    rw [← rows E]
    exact sum_le_sum_of_subset (subset_univ _)

def cost (t : ℕ) := 2*(4*(12*t+1)+2)

/-- A subgraph on all but a 1/r fraction of vertices, with minimum
degree above a quarter of the given lower bound and every edge supported
by more than t triangles, at a cost of O(t k n) ordered marked pairs. -/
def Rich (G : SimpleGraph V) [DecidableRel G.Adj] (k t r : ℕ) :=
  ∀ δ : ℕ, (∀ x, δ ≤ G.degree x) →
  ∃ (S : Finset V) (D : Finset (V × V)), r * (univ \ S).card ≤ Fintype.card V ∧
    D.card ≤ cost t * k * Fintype.card V ∧
    (∀ x y, (x,y) ∈ D → (y,x) ∈ D ∧ G.Adj x y) ∧
    (∀ x ∈ S, δ < 4*(live G S D x).card) ∧
    ∀ x ∈ S, ∀ y ∈ live G S D x, t < (live G S D x ∩ live G S D y).card

theorem rich_of_tiny {k t r : ℕ} (hk : 0 < k)
    (tiny : ∀ I : Finset V, Gᶜ.IsClique I → I.card ≤ k)
    (high : ∀ x, 2*r*cost t*k ≤ G.degree x) : Rich G k t r := by
  intro δ lo
  let d := δ/4
  obtain ⟨S,D,h,deg,tr⟩ := terminal G d t
  have few : D.card ≤ cost t*k*Fintype.card V := marks h tiny
  refine ⟨S,D,?_,few,h.1,fun x hx => ?_,tr⟩
  · have one (x : V) : cost t*k*r + 2*d ≤ G.degree x := by
      have h1 : 4*d ≤ G.degree x := (Nat.mul_div_le δ 4).trans (lo x)
      linarith only [h1,high x]
    have mass := (sum_le_sum (s := univ \ S) (fun x _ => one x)).trans (lost h)
    rw [sum_const,smul_eq_mul] at mass
    have hp : 0 < cost t * k := by unfold cost; positivity
    apply le_of_mul_le_mul_left _ hp
    linarith only [mass,few]
  · have h1 := deg x hx
    unfold d at h1
    omega

end Ramsey567.Peel

namespace Ramsey567.Peel
open Finset SimpleGraph Erdos567 Scales
variable {U : Type} [Fintype U] {F : SimpleGraph U}

/-- The target still has to fit in the complement of the original host.
The extra subgraph is a certificate about that same host. -/
def TriangleTest (F : SimpleGraph U) (r A s b C t j : ℕ) :=
  ∃ c : ℕ, 0 < c ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    (∀ v, 0 < H.degree v) → (∀ v, A * H.edgeSet.ncard ^ s ≤ H.degree v ^ r) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      c * H.edgeSet.ncard ≤ Fintype.card V → ¬ F.IsContained G →
      Regime G b n → (∀ I : Finset V, Gᶜ.IsClique I → I.card < n) →
      Rich G n t j → ∀ D : ℕ, (∀ x, G.degree x ≤ D) →
      D^r ≤ C * (Fintype.card V)^(r-s) →
      (∀ i, Fintype.card V < n + D*H.degree i) → H.IsContained Gᶜ

theorem triangle_iff {r s C : ℕ} (hs : 0 < s) (hr : s ≤ r) (trim : UpperTrim F r s C)
    (A b t j : ℕ) : IsRamseySizeLinear F ↔ TriangleTest F r A s b C t j := by
  classical
  constructor
  · intro l
    obtain ⟨c,hc,test⟩ := (screened_iff hs hr trim A b).mp l
    exact ⟨c,hc,fun n H _ hd pow V _ _ G _ sz fr reg _ _ => test n H hd pow V G sz fr reg⟩
  rintro ⟨c,hc,test⟩
  let B := b+j*cost t
  refine (screened_iff hs hr trim A B).mpr ⟨c,hc,?_⟩
  intro n H i hd pow V vf G gi sz fr reg D bd ub crit
  by_cases hn : n = 0
  · subst n
    exact ⟨⟨⟨Fin.elim0, fun {x} => Fin.elim0 x⟩, fun {x} => Fin.elim0 x⟩⟩
  have hm : 0 < H.edgeSet.ncard := by
    have le := order_le hd
    rw [Fintype.card_fin] at le
    omega
  let _ : Nonempty V := Fintype.card_pos_iff.mp ((Nat.mul_pos hc hm).trans_le sz)
  by_contra fail
  have tiny (I : Finset V) (h : Gᶜ.IsClique I) : I.card < n := by
    by_contra! h'
    exact fail (fits_top.mp (fits_independent h (by simpa using h')))
  have hi (x) : 2*j*cost t*n ≤ G.degree x := by
    have hh := (reg x).1
    unfold B at hh
    linarith only [hh,Nat.zero_le (b*n),Nat.zero_le (j*cost t*n),Nat.zero_le n]
  have rich := rich_of_tiny (t := t) (r := j) (G := G) (Nat.pos_of_ne_zero hn)
    (fun I h => (tiny I h).le) hi
  have hb : b ≤ B := Nat.le_add_right _ _
  have weak : Regime G b n := by
    intro x
    obtain ⟨h1,h2,h3⟩ := reg x
    exact ⟨(Nat.mul_le_mul_right _ (by omega : 4*b+2 ≤ 4*B+2)).trans_lt h1,
      (Nat.mul_le_mul_right _ hb).trans_lt h2,fun S h =>
      (Nat.mul_le_mul_right _ hb).trans_lt (h3 S h)⟩
  exact fail (test n H hd pow V G sz fr weak tiny rich D bd ub crit)

theorem K33_triangles (A b t j : ℕ) :
    IsRamseySizeLinear K33 ↔ TriangleTest K33 3 A 1 b k33C t j :=
  triangle_iff (by decide) (by decide) upper33 _ _ _ _

theorem cube_triangles (A b t j : ℕ) :
    IsRamseySizeLinear Q3 ↔ TriangleTest Q3 5 A 2 b cubeC t j :=
  triangle_iff (by decide) (by decide) upperCube _ _ _ _

end Ramsey567.Peel

/-! ## Internal edges and common neighbors in the retained links -/

namespace Ramsey567.Peel
open Finset SimpleGraph Scales
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {D : Finset (V × V)}

/-- The retained neighborhood, empty at erased vertices. -/
def link (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (D : Finset (V × V)) (x : V) := if x ∈ S then live G S D x else ∅

lemma link_mem {x y : V} : y ∈ link G S D x ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y ∧ (x,y) ∉ D := by
  by_cases h : x ∈ S <;> simp [link,h,live]

lemma link_sym {d t : ℕ} (h : Good G d t S D) {x y : V} (he : y ∈ link G S D x) :
    x ∈ link G S D y := by
  obtain ⟨a,b,c,e⟩ := link_mem.mp he
  exact link_mem.mpr ⟨b,a,c.symm,fun j => e (h.1 _ _ j).1⟩

def inside (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (D : Finset (V × V)) (A : Finset V) :=
  ∑ x ∈ A, (A ∩ link G S D x).card

/-- All missing ordered edges of a retained link are paid for by
previously charged triangles through the pole. -/
theorem link_loss (p : V) {A : Finset V} (sub : A ⊆ link G S D p) :
    cross G A A ≤ inside G S D A + (row (burnt G S D) p).card := by
  let T := row (burnt G S D) p
  have one (x) (hx : x ∈ A) :
      (nbr G A x).card ≤ (A ∩ link G S D x).card + (row T x).card := by
    obtain ⟨hp,sx,px,_⟩ := link_mem.mp (sub hx)
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    obtain ⟨_,sy,py,_⟩ := link_mem.mp (sub hy)
    by_cases xy : (x,y) ∈ D
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,
        mem_filter.mpr ⟨mem_univ _,px,e,py.symm,Or.inr (Or.inl xy),
          Or.inl ⟨Or.inr ⟨hp,sx⟩,Or.inl xy⟩⟩⟩⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,link_mem.mpr ⟨sx,sy,e,xy⟩⟩)
  have he := sum_le_sum one
  rw [sum_add_distrib] at he
  refine he.trans (Nat.add_le_add le_rfl ?_)
  change _ ≤ T.card
  rw [← rows T]
  exact sum_le_sum_of_subset (subset_univ _)

def weak (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (D : Finset (V × V)) (t : ℕ) (x y : V) :=
  (link G S D x ∩ link G S D y).card ≤ t

noncomputable def defects (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (D : Finset (V × V)) (t : ℕ) (p : V) :=
  ∑ x ∈ link G S D p, ∑ y ∈ link G S D p, if weak G S D t x y then (1:ℕ) else 0

theorem deficit {d t : ℕ} (h : Good G d t S D) (u : ℕ) :
    (∑ p, defects G S D u p) ≤ u * Fintype.card V ^ 2 := by
  let f (p x y : V) := if x ∈ link G S D p ∧ y ∈ link G S D p ∧ weak G S D u x y
    then (1:ℕ) else 0
  have one (x y : V) : (∑ p, f p x y) ≤ u := by
    by_cases w : weak G S D u x y
    · refine le_trans ?_ (show (link G S D x ∩ link G S D y).card ≤ u from w)
      unfold f
      rw [← card_filter]
      refine card_le_card fun p hp => ?_
      obtain ⟨_,hx,hy,_⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨link_sym h hx,link_sym h hy⟩
    · simp [f,w]
  have eq (p) : defects G S D u p = ∑ x, ∑ y, f p x y := by
    unfold defects
    have e : link G S D p = univ.filter (fun x => x ∈ link G S D p) := by ext; simp
    rw [e,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_filter]
    by_cases hx : x ∈ link G S D p
    · rw [ite_eq_left hx]
      exact sum_congr rfl fun y _ => by
        by_cases hy : y ∈ link G S D p <;> simp [f,hx,hy]
    · simp [hx,f]
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x : V, ∑ _y : V, u := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun y _ => one x y
    _ = _ := by simp [smul_eq_mul]; ring

end Ramsey567.Peel

namespace Ramsey567.Peel
open Finset SimpleGraph Scales
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {D : Finset (V × V)}

private theorem tail_est (f g : V → ℕ) (S : Finset V) {j a : ℕ} (ha : 0 < a)
    (low : ∀ x ∈ S, a ≤ g x)
    (upper : j^2 * (∑ x, f x) ≤ a*Fintype.card V) :
    j * (S.filter fun x => g x < j*f x).card ≤ Fintype.card V := by
  let R := S.filter fun x => g x < j*f x
  have sm (x) (hx : x ∈ R) : a ≤ j*f x :=
    (low _ (mem_filter.mp hx).1).trans (mem_filter.mp hx).2.le
  have bd := (sum_le_sum sm).trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  rw [sum_const,smul_eq_mul,← mul_sum] at bd
  apply le_of_mul_le_mul_left _ ha
  change a * (j*R.card) ≤ _
  linarith only [upper,Nat.mul_le_mul_left j bd]

def Strong (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (D : Finset (V × V))
    (t j : ℕ) (p : V) :=
  j * defects G S D t p ≤ (link G S D p).card^2 ∧
  ∀ A ⊆ link G S D p, (link G S D p).card ≤ j*A.card →
    t*A.card < inside G S D A

/-- Almost all links simultaneously inherit large induced average degree
on each macroscopic subset and have few low-codegree endpoint pairs. -/
theorem many_strong {δ d t k j : ℕ} (pos : 0 < δ) (h : Good G d t S D)
    (deg : ∀ x ∈ S, δ < 4*(live G S D x).card)
    (tiny : ∀ I : Finset V, Gᶜ.IsClique I → I.card ≤ k)
    (loc : 4*j*(4*(t+1)+2)*k ≤ δ)
    (mass : 24*j^2*t*cost t*k ≤ δ)
    (sq : 16*j^2*t*Fintype.card V ≤ δ^2) :
    ∃ R ⊆ S, j*(S \ R).card ≤ 2*Fintype.card V ∧ ∀ p ∈ R, Strong G S D t j p := by
  let g (x) := (link G S D x).card
  let f (x) := (row (burnt G S D) x).card
  let l := defects G S D t
  have hd (x) (hx : x ∈ S) : δ < 4*g x := by simpa [g,link,hx] using deg x hx
  let A := S.filter fun p => g p < j*f p
  let B := S.filter fun p => g p ^ 2 < j*l p
  have ha : j*A.card ≤ Fintype.card V := by
    have e : A = S.filter (fun p => 4*g p < j*(4*f p)) := by
      ext p
      simp only [A,mem_filter]
      rw [mul_left_comm j, Nat.mul_lt_mul_left (by decide : 0 < 4)]
    rw [e]
    refine tail_est (fun p => 4*f p) (fun p => 4*g p) S pos (fun p hp => (hd p hp).le) ?_
    unfold f
    rw [← mul_sum,rows]
    have big : (burnt G S D).card ≤ 6*t*(cost t*k*Fintype.card V) :=
      h.2.2.trans (Nat.mul_le_mul_left _ (marks h tiny))
    linarith only [Nat.mul_le_mul_left (4*j^2) big,Nat.mul_le_mul_right (Fintype.card V) mass]
  have hb : j*B.card ≤ Fintype.card V := by
    have e : B = S.filter (fun p => (4*g p)^2 < j*(16*l p)) := by
      ext p
      simp only [B,mem_filter]
      rw [mul_pow,mul_left_comm j]
      change _ ∧ _ ↔ _ ∧ 16*g p^2 < 16*(j*l p)
      rw [Nat.mul_lt_mul_left (by decide : 0 < 16)]
    rw [e]
    refine tail_est (fun p => 16*l p) (fun p => (4*g p)^2) S (pow_pos pos 2)
      (fun p hp => Nat.pow_le_pow_left (hd p hp).le _) ?_
    unfold l
    rw [← mul_sum]
    linarith only [Nat.mul_le_mul_left (16*j^2) (deficit h t),
      Nat.mul_le_mul_right (Fintype.card V) sq]
  let R := S \ (A ∪ B)
  refine ⟨R,sdiff_subset,?_,?_⟩
  · have sub : S \ R ⊆ A ∪ B := by
      intro x hx
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
      exact of_not_not fun hm => hn (mem_sdiff.mpr ⟨hs,hm⟩)
    have cut := Nat.mul_le_mul_left j ((card_le_card sub).trans (card_union_le _ _))
    rw [mul_add] at cut
    omega
  · intro p hp
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hp
    have fa : j*f p ≤ g p := le_of_not_gt fun he =>
      hn (mem_union_left _ (mem_filter.mpr ⟨hs,he⟩))
    have fb : j*l p ≤ g p^2 := le_of_not_gt fun he =>
      hn (mem_union_right _ (mem_filter.mpr ⟨hs,he⟩))
    refine ⟨fb,?_⟩
    intro X hx size
    change g p ≤ j * X.card at size
    have hpos : 0 < j := Nat.pos_of_mul_pos_right (show 0 < j * X.card by
      have := hd p hs
      omega)
    have lower : (4*(t+1)+2)*k < X.card := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*j by omega)
      linarith only [hd p hs,size,loc]
    have bound := subset_dense (G := G) (b := t+1) X
      (fun I hi => (Nat.mul_le_mul_left _ (tiny I hi)).trans_lt lower)
    have cost' : f p ≤ X.card := le_of_mul_le_mul_left (fa.trans size) hpos
    have loss := link_loss p hx
    change cross G X X ≤ inside G S D X + f p at loss
    rw [add_mul,one_mul] at bound
    omega

end Ramsey567.Peel

namespace Ramsey567.Peel
open Finset SimpleGraph Scales Erdos567
variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq V] {F : SimpleGraph U}
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Joint witnesses. The common neighbors in Strong are all in the
retained graph and every edge counted by inside is retained as well. -/
def Links (G : SimpleGraph V) [DecidableRel G.Adj] (k t j : ℕ) :=
  ∃ (x : V) (S R : Finset V) (D : Finset (V × V)),
    (∀ y, G.degree x ≤ G.degree y) ∧ R ⊆ S ∧ j*(univ \ S).card ≤ Fintype.card V ∧
    j*(S \ R).card ≤ 2*Fintype.card V ∧ D.card ≤ cost t*k*Fintype.card V ∧
    (∀ a b, (a,b) ∈ D → (b,a) ∈ D ∧ G.Adj a b) ∧
    (∀ p ∈ S, G.degree x < 4*(live G S D p).card) ∧
    (∀ p ∈ S, ∀ q ∈ live G S D p, t < (live G S D p ∩ live G S D q).card) ∧
    ∀ p ∈ R, Strong G S D t j p

def factor (t j : ℕ) :=
  2*j*cost t + 4*j*(4*(t+1)+2) + 24*j^2*t*cost t + 16*j^2*t

theorem links_of_tiny [Nonempty V] {k t j : ℕ} (hk : 0 < k)
    (tiny : ∀ I : Finset V, Gᶜ.IsClique I → I.card ≤ k)
    (high : ∀ y, factor t j * k < G.degree y ∧
      factor t j * Fintype.card V < G.degree y ^ 2) : Links G k t j := by
  obtain ⟨x,_,mn⟩ := exists_min_image (univ : Finset V) (fun u => G.degree u) univ_nonempty
  have lo (y) : G.degree x ≤ G.degree y := mn y (mem_univ _)
  let δ := G.degree x
  let d := δ/4
  have pos : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) (high x).1
  have one {a : ℕ} (ha : a ≤ factor t j) : a*k ≤ δ :=
    (Nat.mul_le_mul_right _ ha).trans (high x).1.le
  have loc : 4*j*(4*(t+1)+2)*k ≤ δ := one (by unfold factor; omega)
  have mass : 24*j^2*t*cost t*k ≤ δ := one (by unfold factor; omega)
  have sq : 16*j^2*t*Fintype.card V ≤ δ^2 :=
    (Nat.mul_le_mul_right _ (by unfold factor; omega : 16*j^2*t ≤ factor t j)).trans (high x).2.le
  obtain ⟨S,D,h,deg,tr⟩ := terminal G d t
  have hd (p) (hp : p ∈ S) : δ < 4*(live G S D p).card := by
    have := deg p hp
    unfold d at this
    omega
  obtain ⟨R,sub,sz,good⟩ := many_strong pos h hd tiny loc mass sq
  have few : D.card ≤ cost t*k*Fintype.card V := marks h tiny
  refine ⟨x,S,R,D,lo,sub,?_,sz,few,h.1,hd,tr,good⟩
  have small : 2*j*cost t*k ≤ δ := one (by unfold factor; omega)
  have each (y) : cost t*k*j + 2*d ≤ G.degree y := by
    have h1 : 4*d ≤ δ := Nat.mul_div_le δ 4
    have h2 : δ ≤ G.degree y := lo y
    linarith only [h1,small,h2]
  have z := (sum_le_sum (s := univ \ S) (fun y _ => each y)).trans (lost h)
  rw [sum_const,smul_eq_mul] at z
  have hp : 0 < cost t * k := by unfold cost; positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [z,few]

def LinkTest (F : SimpleGraph U) (r A s b C t j : ℕ) :=
  ∃ c : ℕ, 0 < c ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    (∀ v, 0 < H.degree v) → (∀ v, A * H.edgeSet.ncard ^ s ≤ H.degree v ^ r) →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (B : SimpleGraph X) [DecidableRel B.Adj],
      c * H.edgeSet.ncard ≤ Fintype.card X → ¬ F.IsContained B →
      Regime B b n → (∀ I : Finset X, Bᶜ.IsClique I → I.card < n) →
      Links B n t j → ∀ D : ℕ, (∀ x, B.degree x ≤ D) →
      D^r ≤ C * (Fintype.card X)^(r-s) →
      (∀ i, Fintype.card X < n + D*H.degree i) → H.IsContained Bᶜ

theorem link_iff {r s C : ℕ} (hs : 0 < s) (hr : s ≤ r) (trim : UpperTrim F r s C)
    (A b t j : ℕ) : IsRamseySizeLinear F ↔ LinkTest F r A s b C t j := by
  classical
  constructor
  · intro l
    obtain ⟨c,hc,test⟩ := (screened_iff hs hr trim A b).mp l
    exact ⟨c,hc,fun n H _ hd pow X _ _ B _ sz fr reg _ _ => test n H hd pow X B sz fr reg⟩
  rintro ⟨c,hc,test⟩
  let Z := b + factor t j
  refine (triangle_iff hs hr trim A Z t j).mpr ⟨c,hc,?_⟩
  intro n H i hd pow X xf _ B bi sz fr reg tiny _ D bd ub crit
  have hn : 0 < n := by simpa using tiny ∅ (by simp)
  have hm : 0 < H.edgeSet.ncard := by
    have le := order_le hd
    rw [Fintype.card_fin] at le
    omega
  let _ : Nonempty X := Fintype.card_pos_iff.mp ((Nat.mul_pos hc hm).trans_le sz)
  have hf : factor t j ≤ Z := Nat.le_add_left _ _
  have ok := links_of_tiny (G := B) (t := t) (j := j) hn (fun I hi => (tiny I hi).le)
    (fun y => ⟨(Nat.mul_le_mul_right _ (show factor t j ≤ 4*Z+2 by omega)).trans_lt (reg y).1,
      (Nat.mul_le_mul_right _ hf).trans_lt (reg y).2.1⟩)
  have hb : b ≤ Z := Nat.le_add_right _ _
  have weak : Regime B b n := by
    intro x
    obtain ⟨h1,h2,h3⟩ := reg x
    exact ⟨(Nat.mul_le_mul_right _ (by omega : 4*b+2 ≤ 4*Z+2)).trans_lt h1,
      (Nat.mul_le_mul_right _ hb).trans_lt h2,fun S h =>
      (Nat.mul_le_mul_right _ hb).trans_lt (h3 S h)⟩
  exact test n H hd pow X B sz fr weak tiny ok D bd ub crit

theorem K33_links (A b t j : ℕ) :
    IsRamseySizeLinear K33 ↔ LinkTest K33 3 A 1 b k33C t j :=
  link_iff (by decide) (by decide) upper33 _ _ _ _

theorem cube_links (A b t j : ℕ) :
    IsRamseySizeLinear Q3 ↔ LinkTest Q3 5 A 2 b cubeC t j :=
  link_iff (by decide) (by decide) upperCube _ _ _ _

end Ramsey567.Peel

/-! ## Shrinking a target across a small separator -/

namespace Ramsey567.Split
open Finset SimpleGraph
open scoped Classical
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
  {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]

def Place (H : SimpleGraph W) (G : SimpleGraph V) (s : Finset W) (R : Finset V) :=
  ∃ f : W → V, Set.InjOn f s ∧ (∀ x ∈ s, f x ∈ R) ∧
    ∀ x ∈ s, ∀ y ∈ s, H.Adj x y → ¬G.Adj (f x) (f y)

noncomputable def boundary (H : SimpleGraph W) (s a : Finset W) :=
  (s \ a).filter fun y => ∃ x ∈ a, H.Adj x y

theorem shrink {d : ℕ} (bd : ∀ x, G.degree x ≤ d) {s a : Finset W} {R : Finset V}
    (fail : ¬Place H G s R) (ok : Place H G (s \ a) R) :
    ∃ T : Finset V, T ⊆ R ∧ ¬Place H G a T ∧
      R.card ≤ T.card + (s \ a).card + (boundary H s a).card * d := by
  obtain ⟨f,inj,inside,blue⟩ := ok
  let L := (s \ a).image f
  let J := (boundary H s a).biUnion fun y => G.neighborFinset (f y)
  let T := R \ (L ∪ J)
  refine ⟨T,sdiff_subset,?_,?_⟩
  · rintro ⟨g,gi,gs,ge⟩
    let h (x) := if x ∈ a then g x else f x
    have sep {x y} (hx : x ∈ a) (hy : y ∈ s \ a) : g x ≠ f y := by
      intro e
      exact (mem_sdiff.mp (gs x hx)).2 (mem_union_left _
        (mem_image.mpr ⟨y,hy,e.symm⟩))
    have cross {x y} (hx : x ∈ a) (hy : y ∈ s \ a) (xy : H.Adj x y) :
        ¬G.Adj (g x) (f y) := fun e => (mem_sdiff.mp (gs x hx)).2
      (mem_union_right _ (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hy,x,hx,xy⟩,
        (G.mem_neighborFinset _ _).mpr e.symm⟩))
    apply fail
    refine ⟨h,?_,?_,?_⟩
    · intro x hx y hy eq
      unfold h at eq
      split_ifs at eq with ax ay ay
      · exact gi ax ay eq
      · exact (sep ax (mem_sdiff.mpr ⟨hy,ay⟩) eq).elim
      · exact (sep ay (mem_sdiff.mpr ⟨hx,ax⟩) eq.symm).elim
      · exact inj (mem_sdiff.mpr ⟨hx,ax⟩) (mem_sdiff.mpr ⟨hy,ay⟩) eq
    · intro x hx
      unfold h
      split_ifs with ax
      · exact (mem_sdiff.mp (gs x ax)).1
      · exact inside x (mem_sdiff.mpr ⟨hx,ax⟩)
    · intro x hx y hy xy
      unfold h
      split_ifs with ax ay ay
      · exact ge _ ax _ ay xy
      · exact cross ax (mem_sdiff.mpr ⟨hy,ay⟩) xy
      · exact fun e => cross ay (mem_sdiff.mpr ⟨hx,ax⟩) xy.symm e.symm
      · exact blue _ (mem_sdiff.mpr ⟨hx,ax⟩) _ (mem_sdiff.mpr ⟨hy,ay⟩) xy
  · have hl : L.card ≤ (s \ a).card := card_image_le
    have hj : J.card ≤ (boundary H s a).card * d :=
      card_biUnion_le.trans ((sum_le_sum (fun y _ => show (G.neighborFinset (f y)).card ≤ d
        from bd _)).trans (by simp))
    have hu := card_union_le L J
    have ht : R.card ≤ T.card + (L ∪ J).card := by
      have sub : R ⊆ T ∪ (L ∪ J) := by
        intro x hx
        by_cases he : x ∈ L ∪ J
        · exact mem_union_right _ he
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
      exact (card_le_card sub).trans (card_union_le _ _)
    omega

/-- Each cut advances one binary scale, so at most L separator costs
are charged. The retained target fails but all proper restrictions fit. -/
theorem robust [Nonempty V] {d L : ℕ} (r : ℕ) (len : Fintype.card W < 2^L)
    (bd : ∀ x, G.degree x ≤ d) (fail : ¬H.IsContained Gᶜ) :
    ∃ (s : Finset W) (R : Finset V), s.Nonempty ∧ ¬Place H G s R ∧
      Fintype.card V + s.card ≤ R.card + Fintype.card W + L*(r*d) ∧
      (∀ a ⊆ s, a.card < s.card → Place H G a R) ∧
      ∀ a ⊆ s, a.Nonempty → 2*a.card ≤ s.card → r < (boundary H s a).card := by
  let cap := Fintype.card W + L*(r*d)
  let P (s : Finset W) := ∃ (R : Finset V) (i : ℕ), ¬Place H G s R ∧ s.card < 2^i ∧
    Fintype.card V + s.card + i*(r*d) ≤ R.card + cap
  let B := univ.filter P
  have init : univ ∈ B := by
    refine mem_filter.mpr ⟨mem_univ _,univ,L,?_,by simpa using len,?_⟩
    · rintro ⟨f,h,_,e⟩
      exact fail (fits_top.mp ⟨f,h,e⟩)
    · unfold cap
      rw [card_univ,card_univ]
      omega
  obtain ⟨s,hs,mn⟩ := exists_min_image B Finset.card ⟨_,init⟩
  obtain ⟨R,i,miss,hi,room⟩ := (mem_filter.mp hs).2
  have live : s.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at miss
    exact miss ⟨fun _ => Classical.arbitrary V,by simp,by simp,by simp⟩
  have fits (a : Finset W) (_ : a ⊆ s) (small : a.card < s.card) : Place H G a R := by
    by_contra no
    exact small.not_ge (mn _ (mem_filter.mpr
      ⟨mem_univ _,R,i,no,small.trans hi,by omega⟩))
  refine ⟨s,R,live,miss,by unfold cap at room; omega,fits,?_⟩
  intro a sub ne half
  have ha := card_pos.mpr ne
  have eq := card_sdiff_add_card_eq_card sub
  by_contra! h
  obtain ⟨T,_,no,cost⟩ := shrink bd miss (fits (s \ a) sdiff_subset (by omega))
  cases i with
  | zero => rw [pow_zero] at hi; omega
  | succ i =>
    rw [pow_succ] at hi
    rw [Nat.succ_mul] at room
    have hh := Nat.mul_le_mul_right d h
    exact (show a.card < s.card by omega).not_ge (mn _ (mem_filter.mpr
      ⟨mem_univ _,T,i,no,by omega,by omega⟩))

end Ramsey567.Split

namespace Ramsey567.Split
open Finset SimpleGraph
open scoped Classical
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
  {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every monotone integral target potential gives a simultaneous lower
bound on all vertex boundaries in a suitably chosen nonembedding. -/
theorem potential [Nonempty V] {d : ℕ} (f : Finset W → ℕ)
    (mono : ∀ a s, a ⊆ s → f a ≤ f s)
    (bd : ∀ x, G.degree x ≤ d) (fail : ¬H.IsContained Gᶜ) :
    ∃ (s : Finset W) (R : Finset V), s.Nonempty ∧ ¬Place H G s R ∧
      Fintype.card V + s.card + f s*d ≤ R.card + Fintype.card W + f univ*d ∧
      (∀ a ⊆ s, a.card < s.card → Place H G a R) ∧
      ∀ a ⊆ s, a.Nonempty → a.card < s.card → f s < f a + (boundary H s a).card := by
  let P (s : Finset W) := ∃ R : Finset V, ¬Place H G s R ∧
    Fintype.card V + s.card + f s*d ≤ R.card + Fintype.card W + f univ*d
  let B := univ.filter P
  have init : univ ∈ B := by
    refine mem_filter.mpr ⟨mem_univ _,univ,?_,by simp⟩
    rintro ⟨g,h,_,e⟩
    exact fail (fits_top.mp ⟨g,h,e⟩)
  obtain ⟨s,hs,mn⟩ := exists_min_image B Finset.card ⟨_,init⟩
  obtain ⟨R,miss,room⟩ := (mem_filter.mp hs).2
  have live : s.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at miss
    exact miss ⟨fun _ => Classical.arbitrary V,by simp,by simp,by simp⟩
  have fits (a : Finset W) (sub : a ⊆ s) (small : a.card < s.card) : Place H G a R := by
    by_contra no
    have le := Nat.mul_le_mul_right d (mono _ _ sub)
    exact small.not_ge (mn _ (mem_filter.mpr ⟨mem_univ _,R,no,by omega⟩))
  refine ⟨s,R,live,miss,room,fits,?_⟩
  intro a sub ne lt
  have ha := card_pos.mpr ne
  have eq := card_sdiff_add_card_eq_card sub
  by_contra! h
  obtain ⟨T,_,no,cost⟩ := shrink bd miss (fits (s \ a) sdiff_subset (by omega))
  have hh := Nat.mul_le_mul_right d h
  rw [add_mul] at hh
  exact lt.not_ge (mn _ (mem_filter.mpr ⟨mem_univ _,T,no,by omega⟩))

end Ramsey567.Split
