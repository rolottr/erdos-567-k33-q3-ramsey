module

public import Core567
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

open SimpleGraph Finset Polynomial
namespace Ramsey567.Fiber

variable {E V : Type} [Field E] [Fintype E] [Algebra (ZMod 2) E]
  [FiniteDimensional (ZMod 2) E] {G : SimpleGraph V}

/-- In a binary field of dimension 2h+1, the sums of two small polynomials
cannot equal the product of two monic polynomials of degree h. -/
theorem separated {h : ℕ} (dim : Module.finrank (ZMod 2) E = 2*h+1) :
    ∃ (a : (Fin h → ZMod 2) → E) (Y : (Fin (2*h) → ZMod 2) → E),
      Function.Injective a ∧ Function.Injective Y ∧ (∀ i, a i ≠ 0) ∧
        ∀ i j u v, Y u + Y v ≠ a i * a j := by
  classical
  obtain ⟨t,ht⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) E
  have eq := (Field.primitive_element_iff_minpoly_degree_eq (ZMod 2) t).mp ht
  rw [dim] at eq
  let ev := (aeval t : (ZMod 2)[X] →ₐ[ZMod 2] E)
  have uniq {p q : (ZMod 2)[X]} (hp : p.degree ≤ ↑(2*h)) (hq : q.degree ≤ ↑(2*h))
      (he : ev p = ev q) : p = q := by
    by_contra hn
    have d := minpoly.degree_le_of_ne_zero (ZMod 2) t (sub_ne_zero.mpr hn)
      (by change ev (p-q) = 0; rw [map_sub,he,sub_self])
    rw [eq] at d
    have contra := d.trans ((degree_sub_le p q).trans (max_le hp hq))
    exact (Nat.not_succ_le_self _) (WithBot.coe_le_coe.mp contra)
  let A := (degreeLTEquiv (ZMod 2) h).toEquiv.symm.trans (monicEquivDegreeLT h).symm
  let Z := (degreeLTEquiv (ZMod 2) (2*h)).toEquiv.symm
  have da (i) : (A i).val.degree = ↑h := by
    rw [degree_eq_natDegree (A i).property.1.ne_zero,(A i).property.2]
  have low (i) : (A i).val.degree ≤ ↑(2*h) := by
    rw [da]; exact_mod_cast (show h ≤ 2*h by omega)
  have dz (i) : (Z i).val.degree < ↑(2*h) := mem_degreeLT.mp (Z i).property
  refine ⟨fun i => ev (A i).val,fun u => ev (Z u).val,?_,?_,?_,?_⟩
  · intro i j e
    exact A.injective (Subtype.ext (uniq (low i) (low j) e))
  · intro i j e
    exact Z.injective (Subtype.ext (uniq (dz i).le (dz j).le e))
  · intro i e
    exact (A i).property.1.ne_zero (uniq (low i) (by simp : (0 : (ZMod 2)[X]).degree ≤ ↑(2*h))
      (e.trans (map_zero ev).symm))
  · intro i j u v e
    have prod : ((A i).val * (A j).val).degree = ↑(2*h) := by
      rw [degree_mul,da,da,two_mul,Nat.cast_add]
    have small := (degree_add_le (Z u).val (Z v).val).trans_lt (max_lt (dz u) (dz v))
    have same := uniq small.le prod.le (by rw [map_add,map_mul]; exact e)
    rw [same,prod] at small
    exact (lt_irrefl _ small)

/-- The required fiber occurs at x=0 on the unthinned symplectic Tits
cone. Only the displayed edge implication on that fiber is needed. -/
theorem obstruction {h : ℕ} (dim : Module.finrank (ZMod 2) E = 2*h+1)
    (f : E → E → V)
    (inj : ∀ a b y z, a ≠ 0 → b ≠ 0 → f a y = f b z → a = b ∧ y = z)
    (edge : ∀ a b y z, a ≠ 0 → b ≠ 0 → G.Adj (f a y) (f b z) → y+z = a*b) :
    ∃ s : Finset V, Gᶜ.IsClique s ∧ 8*s.card^2 = (Fintype.card E)^3 := by
  classical
  obtain ⟨a,Y,ha,hy,hn,sep⟩ := separated dim
  let g (p : (Fin h → ZMod 2) × (Fin (2*h) → ZMod 2)) := f (a p.1) (Y p.2)
  have gi : Function.Injective g := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    obtain ⟨e1,e2⟩ := inj _ _ _ _ (hn i) (hn j) e
    exact Prod.ext (ha e1) (hy e2)
  refine ⟨univ.image g,?_,?_⟩
  · intro x hx y hy' ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy'
    exact ⟨ne,fun h => sep _ _ _ _ (edge _ _ _ _ (hn i.1) (hn j.1) h)⟩
  · rw [card_image_of_injective _ gi,card_univ,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := E),dim]
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rw [← pow_add,← pow_mul,← pow_mul,show 8 = 2^3 by decide,← pow_add]
    congr 1
    omega

/-- Standard affine Tits directions divided by a nonzero label. The
ambient vertex type may also contain a direction at infinity. -/
theorem symplectic [CharP E 2] {h : ℕ} (dim : Module.finrank (ZMod 2) E = 2*h+1)
    (label : E → E → E → V)
    (inj : ∀ a b y z, a ≠ 0 → b ≠ 0 →
      label 0 y a = label 0 z b → a = b ∧ y = z)
    (edge : ∀ a b x y u v, a ≠ 0 → b ≠ 0 → G.Adj (label x y a) (label u v b) →
      (x^(2^(h+1)+2) + x*y + y^(2^(h+1))) + (u^(2^(h+1)+2) + u*v + v^(2^(h+1)))
        + x*v + u*y = a*b) :
    ∃ s : Finset V, Gᶜ.IsClique s ∧ 8*s.card^2 = (Fintype.card E)^3 := by
  classical
  have sur : Function.Surjective (fun y : E => y^(2^(h+1))) := by
    apply Finite.surjective_of_injective
    exact (iterateFrobenius E 2 (h+1)).injective
  choose t ht using sur
  refine obstruction dim (fun a y => label 0 (t y) a) ?_ ?_
  · intro a b y z ha hb he
    obtain ⟨eq,eq'⟩ := inj _ _ _ _ ha hb he
    exact ⟨eq, by rw [← ht y,← ht z,eq']⟩
  · intro a b y z ha hb he
    simpa [ht] using edge a b 0 (t y) 0 (t z) ha hb he

end Ramsey567.Fiber
