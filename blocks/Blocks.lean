module

public import Core567
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

open SimpleGraph Erdos567 Finset
namespace Ramsey567.Blocks

variable {V I W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma small_vertex (free : ¬K33.IsContained G) (s : Finset V) (hs : s.Nonempty)
    {r : ℕ} (hr : 0 < r) (size : 6*s.card^2 ≤ r^3) :
    ∃ x ∈ s, ∃ t : Finset V, t.card ≤ 3*r ∧ ∀ y ∈ s, G.Adj x y → y ∈ t := by
  classical
  let B := G.comap (Subtype.val : ↥s → V)
  have f : ¬K33.IsContained B := fun h =>
    free (h.trans (comap_mono G Subtype.val_injective).1)
  have scale : 2*3*Fintype.card ↥s^3 ≤ Fintype.card ↥s * r^3 := by
    rw [Fintype.card_coe]
    calc
      _ = s.card * (6*s.card^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ size
  obtain ⟨a,ha,low⟩ := trim (thin33 f) (by decide) scale hr
  rw [Fintype.card_coe] at ha
  have sp := card_pos.mpr hs
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < a.card by omega)
  refine ⟨x,x.property,(B.neighborFinset x).image Subtype.val,card_image_le.trans (low x hx).le,?_⟩
  intro y hy adj
  exact mem_image.mpr ⟨⟨y,hy⟩,(B.mem_neighborFinset _ _).mpr adj,rfl⟩

lemma peel (free : ¬K33.IsContained G) (s : Finset V)
    {r : ℕ} (hr : 0 < r) (size : 6*s.card^2 ≤ r^3) :
    ∃ out : V → Finset V, (∀ x, (out x).card ≤ 3*r) ∧
      ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → y ∈ out x ∨ x ∈ out y := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨v,hv,t,ht,cov⟩ := small_vertex free s h hr size
      have sub := erase_ssubset hv
      have bound : 6*(s.erase v).card^2 ≤ r^3 :=
        le_trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (card_le_card sub.1) _)) size
      obtain ⟨out,cap,hit⟩ := ih _ sub bound
      refine ⟨fun x => if x = v then t else out x, fun x => ?_, ?_⟩
      · dsimp only; split <;> [exact ht; exact cap x]
      intro x hx y hy adj
      by_cases a : x = v
      · subst x
        exact Or.inl (by simpa using cov y hy adj)
      by_cases b : y = v
      · subst y
        exact Or.inr (by simpa using cov x hx adj.symm)
      simpa only [ite_eq_right a,ite_eq_right b] using
        hit x (mem_erase.mpr ⟨a,hx⟩) y (mem_erase.mpr ⟨b,hy⟩) adj
    · exact ⟨fun _ => ∅,by simp,fun x hx => (h ⟨x,hx⟩).elim⟩

variable [Fintype V] [DecidableRel G.Adj] [DecidableEq I]

/-- Number of ordered two-edge paths whose two edges have different labels. -/
def mixed (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → V → I) : ℕ :=
  ∑ v, ∑ x ∈ G.neighborFinset v, ((G.neighborFinset v).filter fun y => c v y ≠ c v x).card

omit [Fintype V] in
private lemma row_bound (c : V → I) (s : Finset V) (D k : ℕ)
    (cap : ∀ x ∈ s, (s.filter fun y => c y = c x).card ≤ D) :
    k*s.card ≤ k*(k+D) + ∑ x ∈ s, (s.filter fun y => c y ≠ c x).card := by
  by_cases h : s.card ≤ k+D
  · exact (Nat.mul_le_mul_left k h).trans (Nat.le_add_right _ _)
  have h' (x) (hx : x ∈ s) : k ≤ (s.filter fun y => c y ≠ c x).card := by
    have e := card_filter_add_card_filter_not (s := s) (fun y => c y = c x)
    have a := cap x hx
    change (s.filter fun y => c y = c x).card + (s.filter fun y => c y ≠ c x).card = s.card at e
    omega
  exact (show k*s.card = ∑ _x ∈ s, k by simp [Nat.mul_comm]).le.trans
    ((sum_le_sum h').trans (Nat.le_add_left _ _))

/-- The block sizes need only control their individual degeneracy. No linearity
of the block system and no independence of the edge choices are needed. -/
theorem mixed_budget (free : ¬K33.IsContained G) (c : V → V → I)
    (sym : ∀ x y, G.Adj x y → c x y = c y x)
    (block : I → Finset V) (cover : ∀ x y, G.Adj x y → x ∈ block (c x y))
    {r : ℕ} (hr : 0 < r) (size : ∀ i, 6*(block i).card^2 ≤ r^3) (k : ℕ) :
    k * G.edgeSet.ncard ≤ Fintype.card V * (k*(k+3*r)) + mixed G c := by
  classical
  choose out cap hit using fun i => peel free (block i) hr (size i)
  let a (v : V) := (G.neighborFinset v).filter fun x => x ∈ out (c v x) v
  have sub (v) : a v ⊆ G.neighborFinset v := filter_subset _ _
  have bound (v) (x) (_ : x ∈ a v) : ((a v).filter fun y => c v y = c v x).card ≤ 3*r := by
    refine le_trans (card_le_card ?_) (cap (c v x) v)
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    rw [← he]
    exact (mem_filter.mp hy).2
  have edges : G.edgeSet.ncard ≤ ∑ v, (a v).card := by
    have row (v) : G.degree v ≤ (a v).card + (univ.filter fun y => v ∈ a y).card := by
      refine le_trans (card_le_card ?_) (card_union_le (a v) (univ.filter fun y => v ∈ a y))
      intro y hy
      have adj := (G.mem_neighborFinset v y).mp hy
      have e := sym v y adj
      have hyb := cover _ _ adj.symm
      rw [← e] at hyb
      rcases hit _ v (cover _ _ adj) y hyb adj with l|l
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,l⟩)
      · rw [e] at l
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
          ⟨(G.mem_neighborFinset y v).mpr adj.symm,l⟩⟩)
    have total := sum_le_sum (s := univ) (fun x _ => row x)
    rw [degree_mass, sum_add_distrib] at total
    have flip : (∑ v, (univ.filter fun y => v ∈ a y).card) = ∑ v, (a v).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      simp
    rw [flip] at total
    omega
  refine (Nat.mul_le_mul_left k edges).trans ?_
  rw [mul_sum]
  have h := sum_le_sum (s := univ) (fun v _ => row_bound (c v) (a v) (3*r) k (bound v))
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  unfold mixed
  refine sum_le_sum fun v _ => ?_
  refine le_trans (sum_le_sum (s := a v) (fun x _ =>
    card_le_card (filter_subset_filter (fun y => c v y ≠ c v x) (sub v)))) ?_
  exact sum_le_sum_of_subset_of_nonneg (sub v) (by intros; omega)

variable [Fintype W] [DecidableRel H.Adj]

private lemma cheap [Nonempty V] (pos : ∀ x, 0 < H.degree x)
    {d b : ℕ} (cap : ∀ v, G.degree v ≤ d) (scale : d*(d+1) ≤ b*Fintype.card V)
    (room : 2*(b+1)*H.edgeSet.ncard ≤ Fintype.card V) : H.IsContained Gᶜ := by
  classical
  by_contra fail
  obtain ⟨s,_,⟨x,hx⟩,low,mass⟩ := critical fail cap
  have sm := (card_le_univ s).trans (order_le pos)
  have h : Fintype.card V < s.card * (d+1) := by
    rw [mul_add,mul_one,add_comm]
    exact (low x hx).trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (card_le_card inter_subset_right)) _)
  have room' : 2*H.edgeSet.ncard*b < Fintype.card V + 1 - s.card := by
    linarith only [room,sm,Nat.sub_add_cancel
      (show s.card ≤ Fintype.card V+1 by nlinarith only [sm,room,Nat.zero_le (b*H.edgeSet.ncard)])]
  apply (Nat.mul_lt_mul_of_pos_left room' (Fintype.card_pos (α := V))).not_ge
  calc
    _ ≤ s.card*(d+1)*(Fintype.card V + 1 - s.card) := Nat.mul_le_mul_right _ h.le
    _ = s.card*(Fintype.card V + 1 - s.card)*(d+1) := by ring
    _ ≤ 2*H.edgeSet.ncard*d*(d+1) := Nat.mul_le_mul_right _ mass
    _ = 2*H.edgeSet.ncard*(d*(d+1)) := by ring
    _ ≤ 2*H.edgeSet.ncard*(b*Fintype.card V) := Nat.mul_le_mul_left _ scale
    _ = _ := by ring

/-- Average degree at most 2ak, where k is at most twice the square root
of the order, already suffices for arbitrary isolate-free opponents. -/
theorem pack_average (pos : ∀ x, 0 < H.degree x)
    {a k : ℕ} (hn : 0 < Fintype.card V) (hk : k^2 ≤ 4*Fintype.card V)
    (edges : G.edgeSet.ncard ≤ Fintype.card V * (a*k))
    (room : 4*(8*(4*a+1)^2+1)*H.edgeSet.ncard ≤ Fintype.card V) :
    H.IsContained Gᶜ := by
  classical
  let d := 4*a*k
  let T := univ.filter (fun v => d < G.degree v)
  let S := univ \ T
  have h : T.card * (d+1) ≤ 2 * G.edgeSet.ncard := by
    rw [← degree_mass G]
    calc
      _ = ∑ _v ∈ T, (d+1) := by simp
      _ ≤ ∑ v ∈ T, G.degree v := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have half : Fintype.card V ≤ 2*S.card := by
    have le : 2*T.card ≤ Fintype.card V := by
      apply le_of_mul_le_mul_right _ (show 0 < d+1 by omega)
      unfold d at *
      linarith only [h,edges,Nat.zero_le (Fintype.card V)]
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  let B := G.comap (Subtype.val : ↥S → V)
  let : Nonempty ↥S := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe]; omega)
  have cap (v : ↥S) : B.degree v ≤ d := by
    let f : SimpleGraph.Copy B G := ⟨⟨Subtype.val, fun e => e⟩, Subtype.val_injective⟩
    exact (f.degree_le v).trans (le_of_not_gt fun hh =>
      (mem_sdiff.mp v.property).2 (mem_filter.mpr ⟨mem_univ _,hh⟩))
  apply IsContained.trans _ (comap_mono G (f := (Subtype.val : ↥S → V)) Subtype.val_injective).2
  apply cheap pos cap (b := 8*(4*a+1)^2)
  · rw [Fintype.card_coe]
    calc
      _ ≤ (4*a+1)^2*k^2 := by
        unfold d
        by_cases e : k = 0
        · simp [e]
        rw [← mul_pow,pow_two]
        exact Nat.mul_le_mul (by nlinarith) (by nlinarith [show 1 ≤ k by omega])
      _ ≤ (4*a+1)^2*(4*(2*S.card)) :=
        Nat.mul_le_mul_left _ (hk.trans (Nat.mul_le_mul_left _ half))
      _ = _ := by ring
  · rw [Fintype.card_coe]
    linarith only [room,half]

def budget (L : ℕ) := 4*(8*(4*(10+L)+1)^2+1)

/-- Linear cost for every target when blocks have size at most N^(3/4)
and there are at most L N² ordered mixed paths, even in aggregate. -/
theorem localized (free : ¬K33.IsContained G) (c : V → V → I)
    (sym : ∀ x y, G.Adj x y → c x y = c y x)
    (block : I → Finset V) (cover : ∀ x y, G.Adj x y → x ∈ block (c x y))
    (size : ∀ i, (block i).card^4 ≤ Fintype.card V ^ 3)
    {L : ℕ} (few : mixed G c ≤ L * Fintype.card V ^ 2)
    (hn : 0 < Fintype.card V) (pos : ∀ x, 0 < H.degree x)
    (room : budget L * H.edgeSet.ncard ≤ Fintype.card V) :
    H.IsContained Gᶜ := by
  let n := Fintype.card V
  have ex : ∃ k : ℕ, n ≤ k^2 := ⟨n,by change 0 < n at hn; nlinarith⟩
  let k := Nat.find ex
  have lo : n ≤ k^2 := Nat.find_spec ex
  have kp : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega] at lo
    exact hn.not_ge lo
  have hi : k^2 ≤ 4*n := by
    by_cases h : k = 1
    · change 0 < n at hn
      rw [h]; omega
    have prev : (k-1)^2 < n := lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
    calc
      _ ≤ (2*(k-1))^2 := Nat.pow_le_pow_left (by omega) _
      _ = 4*(k-1)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ prev.le
  have localCap (i) : 6*(block i).card^2 ≤ (3*k)^3 := by
    have le : ((block i).card^2)^2 ≤ (k^3)^2 := by
      calc
        _ = (block i).card^4 := by ring
        _ ≤ n^3 := size i
        _ ≤ (k^2)^3 := Nat.pow_le_pow_left lo _
        _ = _ := by ring
    have h : (block i).card^2 ≤ k^3 := by
      by_contra! hlt
      exact le.not_gt (Nat.pow_lt_pow_left hlt (by decide))
    linarith only [h,Nat.zero_le (k^3)]
  apply pack_average pos hn hi (a := 10+L) _ room
  apply le_of_mul_le_mul_left _ kp
  calc
    _ ≤ n * (k*(k+3*(3*k))) + mixed G c :=
      mixed_budget free c sym block cover (by positivity) localCap k
    _ ≤ n * (k*(k+3*(3*k))) + L*n^2 := Nat.add_le_add_left few _
    _ ≤ n * (k*(k+3*(3*k))) + L*n*k^2 := by
      rw [pow_two n, ← mul_assoc L n n]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ lo) _
    _ = _ := by change _ = k * (n * ((10+L)*k)); ring

end Ramsey567.Blocks

namespace Ramsey567.Blocks

/-- All edge assignments to small blocks have many mixed paths. -/
def Dispersed {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) :=
  ∀ (I : Type) [DecidableEq I] (c : V → V → I), (∀ x y, G.Adj x y → c x y = c y x) →
    ∀ block : I → Finset V, (∀ x y, G.Adj x y → x ∈ block (c x y)) →
      (∀ i, (block i).card^4 ≤ Fintype.card V ^ 3) → L * Fintype.card V ^ 2 < mixed G c

/-- Uniform test for the remaining hosts. For every fixed L the reduction
loses only a constant depending on L. -/
theorem restricted (L : ℕ) : IsRamseySizeLinear K33 ↔
    ∃ C : ℕ, ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      (∀ x, 0 < H.degree x) → ∀ N : ℕ, 0 < N → C * H.edgeSet.ncard ≤ N →
        ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
          ¬K33.IsContained G → Dispersed G L → H.IsContained Gᶜ := by
  classical
  constructor
  · intro h
    obtain ⟨C,_,bound⟩ := (linear_iff K33).mp h
    refine ⟨C,fun n H _ pos N _ room G _ free _ => ?_⟩
    have le := (threshold K33 H).mpr fun X => or_iff_not_imp_left.mpr (bound _ H pos X)
    exact ((threshold K33 H).mp (le.trans room) G).resolve_left free
  rintro ⟨C,h⟩
  apply (linear_iff K33).mpr
  refine ⟨C+budget L+1,by omega,fun n H _ pos G free => ?_⟩
  let N := (C+budget L+1)*H.edgeSet.ncard
  by_cases hn : N = 0
  · have no : H.edgeSet.ncard = 0 := (Nat.mul_eq_zero.mp hn).resolve_left (by omega)
    have empty := order_le pos
    rw [Fintype.card_fin,no] at empty
    have hn' : n = 0 := by omega
    subst n
    exact ⟨⟨⟨Fin.elim0,fun {x} => Fin.elim0 x⟩,fun {x} => Fin.elim0 x⟩⟩
  by_cases disp : Dispersed G L
  · exact h n H pos N (Nat.pos_of_ne_zero hn)
      (Nat.mul_le_mul_right _ (by omega)) G free disp
  unfold Dispersed at disp
  push Not at disp
  obtain ⟨I,dec,c,sym,block,cover,size,few⟩ := disp
  exact localized free c sym block cover size few
    (by rw [Fintype.card_fin]; exact Nat.pos_of_ne_zero hn) pos
    (by rw [Fintype.card_fin]; exact Nat.mul_le_mul_right _ (by omega))

/-- This assumption alone would give a negative answer. It is an
unbounded-ratio hypothesis, not a certificate of a particular family. -/
theorem shapeB (fam : ∀ c : ℕ, 0 < c → ∃ N t : ℕ, ∃ G : SimpleGraph (Fin N),
    2 ≤ t ∧ c*t^2 ≤ N ∧ ¬K33.IsContained G ∧
    ∀ s : Finset (Fin N), Gᶜ.IsClique s → s.card < t) :
    ¬IsRamseySizeLinear K33 := by
  classical
  intro hl
  obtain ⟨c,hc,li⟩ := (linear_iff K33).mp hl
  obtain ⟨N,t,G,ht,sz,free,bad⟩ := fam c hc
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
  have hr := (threshold K33 H).mpr
    (fun C => or_iff_not_imp_left.mpr (li _ H pos C))
  have big := hr.trans ((Nat.mul_le_mul_left c small).trans sz)
  obtain ⟨f⟩ := ((threshold K33 H).mp big G).resolve_left free
  let g : Fin t → Fin N := f
  have inj : Function.Injective g := f.injective
  have cl : Gᶜ.IsClique (↑(univ.image g) : Set (Fin N)) := by
    intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact f.toHom.map_rel' (show H.Adj i j from fun h => ne (congrArg g h))
  have imposs := bad _ cl
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at imposs
  exact (lt_irrefl _ imposs)

/-- A positive-cost target and a nonempty red-free host for the tests. -/
theorem witnesses :
    (∀ x, 0 < (⊤ : SimpleGraph (Fin 2)).degree x) ∧
    ¬ K33.IsContained (⊥ : SimpleGraph (Fin 2)) := by
  constructor
  · intro x
    simp
  · intro h
    obtain ⟨a,b,_,_,e⟩ := k33_iff.mp h
    exact e 0 0

end Ramsey567.Blocks

namespace Ramsey567.Support

open Blocks
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
  {A G : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel G.Adj]

def Linearity (B : I → Finset V) :=
  ∀ i j x y, x ∈ B i → y ∈ B i → x ∈ B j → y ∈ B j → x ≠ y → i = j

def Confined (A : SimpleGraph V) (B : I → Finset V) :=
  ∀ f g : Fin 3 → V, Function.Injective f → Function.Injective g →
    (∀ i j, A.Adj (f i) (g j)) → ∃ h, (∀ i, f i ∈ B h) ∧ (∀ j, g j ∈ B h)

omit [Fintype I] in
theorem external (B : I → Finset V) (lin : Linearity B)
    (cl : ∀ i, A.IsClique (B i)) (loc : Confined A B)
    (i : I) (big : 5 ≤ (B i).card) (y : V) (hy : y ∉ B i) :
    (B i ∩ A.neighborFinset y).card ≤ 2 := by
  classical
  by_contra! h
  let S := B i ∩ A.neighborFinset y
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card ↥S by
      rw [Fintype.card_fin,Fintype.card_coe]; exact h)
  let g (j : Fin 3) := (e j).val
  have inj : Function.Injective g := Subtype.val_injective.comp e.injective
  have inside (j) : g j ∈ B i := (mem_inter.mp (e j).property).1
  let T := B i \ univ.image g
  have room : 2 ≤ T.card := by
    unfold T
    rw [card_sdiff_of_subset (show univ.image g ⊆ B i by
      intro x hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hx; exact inside j),
      card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (T.erase a).card by rw [card_erase_of_mem ha]; omega)
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  have ay : a ≠ y := fun e => hy (e ▸ (mem_sdiff.mp ha).1)
  have by' : b ≠ y := fun e => hy (e ▸ (mem_sdiff.mp hb).1)
  have adj (x) (hx : x ∈ T) (j) : A.Adj x (g j) :=
    cl i (mem_sdiff.mp hx).1 (inside j) (fun he =>
      (mem_sdiff.mp hx).2 (mem_image.mpr ⟨j,mem_univ _,he.symm⟩))
  let f (j : Fin 3) := if j = 0 then y else if j = 1 then a else b
  have fi : Function.Injective f := by
    intro u v
    unfold f
    fin_cases u <;> fin_cases v <;> simp [ay,ay.symm,by',by'.symm,hne,hne.symm]
  have edges (u j) : A.Adj (f u) (g j) := by
    unfold f
    split
    · exact (A.mem_neighborFinset _ _).mp (mem_inter.mp (e j).property).2
    · split <;> [exact adj a ha j; exact adj b hb j]
  obtain ⟨h',hf,hg⟩ := loc f g fi inj edges
  have eq := lin h' i _ _ (hg 0) (hg 1) (inside 0) (inside 1) (inj.ne (by decide))
  subst h'
  exact hy (hf 0)

def through (B : I → Finset V) (x : V) := univ.filter fun i => x ∈ B i

private lemma swap (B : I → Finset V) (w : V → ℕ) :
    (∑ x, (through B x).card * w x) = ∑ i, ∑ x ∈ B i, w x := by
  calc
    _ = ∑ x, ∑ _i ∈ through B x, w x := by simp
    _ = _ := by
      unfold through
      simp_rw [sum_filter]
      rw [sum_comm]
      simp

private lemma ambient (B : I → Finset V) (lin : Linearity B)
    (cl : ∀ i, A.IsClique (B i)) {b : ℕ} (size : ∀ i, (B i).card = b) (x : V) :
    (through B x).card * (b-1) ≤ A.degree x := by
  classical
  let s (i) := (B i).erase x
  have dis : Set.PairwiseDisjoint (through B x : Set I) s := by
    intro i hi j hj ne
    refine disjoint_left.mpr fun y hy hz => ?_
    exact ne (lin i j y x (mem_erase.mp hy).2 (mem_filter.mp hi).2
      (mem_erase.mp hz).2 (mem_filter.mp hj).2 (mem_erase.mp hy).1)
  have sub : (through B x).biUnion s ⊆ A.neighborFinset x := by
    intro y hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    exact (A.mem_neighborFinset x y).mpr
      (cl i (mem_filter.mp hi).2 (mem_erase.mp h).2 (mem_erase.mp h).1.symm)
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion dis]
  calc
    _ = ∑ _i ∈ through B x, (b-1) := by simp
    _ ≤ _ := sum_le_sum fun i hi => by
      unfold s
      rw [card_erase_of_mem (mem_filter.mp hi).2,size]

omit [Fintype I] in
private lemma cost (B : I → Finset V) (out : ∀ i y, y ∉ B i → (B i ∩ A.neighborFinset y).card ≤ 2)
    {b : ℕ} (size : ∀ i, (B i).card = b) (i : I) :
    (∑ x ∈ B i, A.degree x) ≤ 2*Fintype.card V + b*b := by
  classical
  calc
    _ = ∑ x ∈ B i, ∑ y : V, if A.Adj x y then 1 else 0 := by
      simp_rw [← card_filter,← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
    _ = ∑ y, (B i ∩ A.neighborFinset y).card := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← card_filter]
      congr 1
      ext x
      simp [adj_comm]
    _ ≤ ∑ y, (2 + if y ∈ B i then b else 0) := by
      refine sum_le_sum fun y _ => ?_
      by_cases hy : y ∈ B i
      · rw [ite_eq_left hy]
        exact (card_le_card inter_subset_left).trans (by rw [size]; omega)
      · rw [ite_eq_right hy,add_zero]
        exact out i y hy
    _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [size,Nat.mul_comm]

/-- Count intersections twice. The bound also holds when some points
belong to no blocks, and allows different numbers of blocks per point. -/
theorem incidence (B : I → Finset V) (lin : Linearity B)
    (cl : ∀ i, A.IsClique (B i)) (out : ∀ i y, y ∉ B i → (B i ∩ A.neighborFinset y).card ≤ 2)
    {b : ℕ} (size : ∀ i, (B i).card = b) :
    Fintype.card I*b*b*(b-1) ≤ Fintype.card V*(2*Fintype.card V + b*b) := by
  classical
  let r (x) := (through B x).card
  let n := Fintype.card V
  let a := Fintype.card I
  have mass : (∑ x, r x) = a*b := by
    simpa [size,r,a] using swap B (fun _ => 1)
  have moments : (∑ x, r x ^ 2)*(b-1) ≤ a*(2*n+b*b) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ x, r x * A.degree x := sum_le_sum fun x _ => by
        rw [sq,mul_assoc]
        exact Nat.mul_le_mul_left _ (ambient B lin cl size x)
      _ = ∑ i, ∑ x ∈ B i, A.degree x := swap B _
      _ ≤ ∑ _i : I, (2*n+b*b) := sum_le_sum fun i _ => cost B out size i
      _ = _ := by simp [a]
  have cs : (a*b)^2 ≤ n * ∑ x, r x^2 := by
    simpa [mass,n] using sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1:ℕ)) r
  change a*b*b*(b-1) ≤ n*(2*n+b*b)
  by_cases z : a = 0
  · simp [z]
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero z)
  calc
    _ = (a*b)^2*(b-1) := by ring
    _ ≤ (n * ∑ x, r x^2)*(b-1) := Nat.mul_le_mul_right _ cs
    _ = n*((∑ x, r x^2)*(b-1)) := by ring
    _ ≤ n*(a*(2*n+b*b)) := Nat.mul_le_mul_left _ moments
    _ = _ := by ring

/-- Edges retained within each block can be chosen adversarially. -/
theorem retained (B : I → Finset V) (free : ¬K33.IsContained G)
    (cover : ∀ x y, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i)
    {b r : ℕ} (size : ∀ i, (B i).card = b) (hr : 0 < r) (cap : 6*b^2 ≤ r^3) :
    G.edgeSet.ncard ≤ Fintype.card I*b*(3*r) := by
  classical
  choose out bound hit using fun i => peel free (B i) hr (show 6*(B i).card^2 ≤ r^3 by rwa [size])
  let D (x : V) := (through B x).biUnion fun i => out i x
  have row (x) : G.degree x ≤ (D x).card + (univ.filter fun y => x ∈ D y).card := by
    refine le_trans (card_le_card ?_) (card_union_le (D x) (univ.filter fun y => x ∈ D y))
    intro y hy
    have adj := (G.mem_neighborFinset _ _).mp hy
    obtain ⟨i,hx,hy⟩ := cover x y adj
    rcases hit i x hx y hy adj with h|h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
        mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hy⟩,h⟩⟩)
  have total := sum_le_sum (s := univ) (fun x _ => row x)
  rw [degree_mass, sum_add_distrib] at total
  have flip : (∑ v, (univ.filter fun y => v ∈ D y).card) = ∑ v, (D v).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    simp
  rw [flip] at total
  calc
    _ ≤ ∑ v, (D v).card := by omega
    _ ≤ ∑ v, (through B v).card * (3*r) := by
      refine sum_le_sum fun v _ => card_biUnion_le.trans ?_
      exact (sum_le_sum (s := through B v) (fun i _ => bound i v)).trans (by simp)
    _ = _ := by rw [swap B (fun _ => 3*r)]; simp [size,mul_assoc]

private lemma scales {n b a : ℕ} (big : 5 ≤ b)
    (lo : n^3 ≤ b^8) (hi : b^4 ≤ n^3)
    (count : a*b*b*(b-1) ≤ n*(2*n+b*b)) :
    ∃ k r : ℕ, 0 < r ∧ 6*b^2 ≤ r^3 ∧ k^2 ≤ 4*n ∧ a*b*(3*r) ≤ n*(72*k) := by
  have bpos : 0 < b := by omega
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    intro hz; rw [hz] at hi; exact (pow_pos bpos 4).not_ge hi)
  have ex (p t : ℕ) (hp : 0 < p) (ht : 0 < t) :
      ∃ k : ℕ, 0 < k ∧ t ≤ k^p ∧ k^p ≤ 2^p*t := by
    have q : ∃ k : ℕ, t ≤ k^p := ⟨t,Nat.le_self_pow hp.ne' _⟩
    let k := Nat.find q
    have hk : t ≤ k^p := Nat.find_spec q
    have kp : 0 < k := Nat.pos_of_ne_zero (by
      intro h; rw [h,zero_pow hp.ne'] at hk; omega)
    refine ⟨k,kp,hk,?_⟩
    by_cases h : k = 1
    · rw [h,one_pow]; exact Nat.mul_pos (by positivity) ht
    have prev : (k-1)^p < t := lt_of_not_ge (Nat.find_min q (show k-1 < k by omega))
    exact (Nat.pow_le_pow_left (show k ≤ 2*(k-1) by omega) p).trans
      ((mul_pow _ _ _).le.trans (Nat.mul_le_mul_left _ prev.le))
  obtain ⟨k,hk,low,high⟩ := ex 2 n (by decide) hn
  obtain ⟨r,hr,rl,rh⟩ := ex 3 (6*b^2) (by decide) (by positivity)
  have rc : r^3 ≤ 48*b^2 := by linarith only [rh]
  have first : r ≤ 4*k := by
    have aux : b^2 ≤ k^3 := by
      by_contra! h
      have hh := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
      linarith only [hh,hi,Nat.pow_le_pow_left low 3]
    by_contra! h
    linarith only [Nat.pow_lt_pow_left h (show 3 ≠ 0 by decide),rc,aux,Nat.zero_le (k^3)]
  have second : n*r ≤ 4*k*b^2 := by
    have aux : n^3 ≤ k^3*b^4 := by
      by_contra! h
      have hh := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
      linarith only [hh,Nat.mul_le_mul (Nat.pow_le_pow_left low 3) lo]
    have step : (n*r)^3 ≤ (4*k*b^2)^3 := by
      calc
        _ = n^3*r^3 := by ring
        _ ≤ k^3*b^4*(48*b^2) := Nat.mul_le_mul aux rc
        _ ≤ _ := by linarith only [Nat.zero_le (k^3*b^6)]
    exact le_of_not_gt fun h => step.not_gt (Nat.pow_lt_pow_left h (by decide))
  refine ⟨k,r,hr,rl,high,?_⟩
  have bound : a*b*b*b ≤ 2*(n*(2*n+b*b)) := by
    calc
      _ ≤ a*b*b*(2*(b-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(a*b*b*(b-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ count
  apply le_of_mul_le_mul_right _ (pow_pos bpos 2)
  calc
    _ = a*b*b*b*(3*r) := by ring
    _ ≤ 2*(n*(2*n+b*b))*(3*r) := Nat.mul_le_mul_right _ bound
    _ = 6*n*(2*(n*r)+r*b^2) := by ring
    _ ≤ 6*n*(2*(4*k*b^2)+(4*k)*b^2) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_left _ second) (Nat.mul_le_mul_right _ first))
    _ = _ := by ring

/-- Every exterior point sees at most two points in any block.
For N^(3/8) ≤ b ≤ N^(3/4), any K₃,₃-free subgraph of this union already
has a universal linear embedding bound for arbitrary opponents. -/
theorem exterior_pack {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (B : I → Finset V) (lin : Linearity B)
    (cl : ∀ i, A.IsClique (B i)) (out : ∀ i y, y ∉ B i → (B i ∩ A.neighborFinset y).card ≤ 2)
    {b : ℕ} (size : ∀ i, (B i).card = b) (big : 5 ≤ b)
    (lo : Fintype.card V ^ 3 ≤ b^8) (hi : b^4 ≤ Fintype.card V ^ 3)
    (free : ¬K33.IsContained G) (cover : ∀ x y, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i)
    (pos : ∀ x, 0 < H.degree x)
    (room : 4*(8*(4*72+1)^2+1)*H.edgeSet.ncard ≤ Fintype.card V) :
    H.IsContained Gᶜ := by
  obtain ⟨k,r,hr,rl,hk,bound⟩ := scales big lo hi (incidence B lin cl out size)
  have hn : 0 < Fintype.card V := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz] at hi
    exact (pow_pos (show 0 < b by omega) 4).not_ge hi)
  exact pack_average pos hn hk ((retained B free cover size hr rl).trans bound) room


/-- Linear full-clique support with all copies of K₃,₃ confined to a block.
For N^(3/8) ≤ b ≤ N^(3/4), any K₃,₃-free subgraph of this union already
has a universal linear embedding bound for arbitrary opponents. -/
theorem support_pack {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (B : I → Finset V) (lin : Linearity B)
    (cl : ∀ i, A.IsClique (B i)) (loc : Confined A B)
    {b : ℕ} (size : ∀ i, (B i).card = b) (big : 5 ≤ b)
    (lo : Fintype.card V ^ 3 ≤ b^8) (hi : b^4 ≤ Fintype.card V ^ 3)
    (free : ¬K33.IsContained G) (cover : ∀ x y, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i)
    (pos : ∀ x, 0 < H.degree x)
    (room : 4*(8*(4*72+1)^2+1)*H.edgeSet.ncard ≤ Fintype.card V) :
    H.IsContained Gᶜ :=
  exterior_pack B lin cl (fun i y => external B lin cl loc i (by rwa [size]) y)
    size big lo hi free cover pos room

end Ramsey567.Support
