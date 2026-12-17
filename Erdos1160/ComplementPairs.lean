module

public import Erdos1160.ConjugatorColumns
public import Erdos1160.PrimeClassSquareCoefficient
import all Erdos1160.ConjugatorColumns
import all Erdos1160.PrimeClassSquareCoefficient

/-!
# Products of involutions in the centralizer of a subgroup of prime order

Write the centralizer as P times K. Two involutions inverting P have
product in this centralizer. Left multiplication on the first factor by P
distributes the products evenly over the cosets of K.
-/

@[expose] public section

open Finset Subgroup
open scoped IsMulCommutative

namespace Erdos1160.CharacterRows

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]

def reversingClass (P : Subgroup G) (t : G) : Set G :=
  {a | a ∈ (ConjClasses.mk t).carrier ∧ ∀ x ∈ P, MulAut.conj a x = x⁻¹}

omit [Fintype G] in
private theorem translate_reverser (hp : 2 < p) {P : Subgroup G} {x t a : G}
    (hx : orderOf x = p) (hgen : zpowers x = P) (ha : a ∈ reversingClass P t)
    {y : G} (hy : y ∈ P) : y * a ∈ reversingClass P t := by
  have hxP : x ∈ P := hgen ▸ mem_zpowers _
  have h := conjugate_reverser hp x a hx (ha.2 x hxP) y (by rwa [hgen])
  refine ⟨ConjClasses.mem_carrier_iff_mk_eq.mpr
    ((ConjClasses.mk_eq_mk_iff_isConj.mpr h).symm.trans
      (ConjClasses.mem_carrier_iff_mk_eq.mp ha.1)), ?_⟩
  intro z hz
  have : Commute y z := by
    rw [← hgen] at hy hz
    exact congrArg Subtype.val (mul_comm (⟨y, hy⟩ : zpowers x) ⟨z, hz⟩)
  rw [map_mul, MulAut.mul_apply, ha.2 z hz, map_inv]
  change (y * z * y⁻¹)⁻¹ = _
  rw [this.eq, mul_inv_cancel_right]

omit [Fintype G] in
private theorem coset_reversers (P K : Subgroup G)
    (hK : K ≤ centralizer (P : Set G)) (hc : ¬ p ∣ Nat.card K)
    (x t : G) (hx : orderOf x = p) (hgen : zpowers x = P) (ht : orderOf t = 2)
    (k : K) {a b : G} (ha : a ∈ (ConjClasses.mk t).carrier)
    (hb : b ∈ (ConjClasses.mk t).carrier) (he : a * b = x * k.val) :
    a ∈ reversingClass P t ∧ b ∈ reversingClass P t := by
  have hxP : x ∈ P := hgen ▸ mem_zpowers _
  have hcomm (k : K) : Commute x k.val := mem_centralizer_iff.mp (hK k.property) x hxP
  obtain ⟨j, hj⟩ := extract_power K hc x hx hcomm
  have hj' := hj 1 k
  rw [ZMod.val_one, pow_one] at hj'
  rw [← he] at hj'
  have h₁ := inverse_of_class_involution t ht ha
  have h₂ := inverse_of_class_involution t ht hb
  have haa : a * a = 1 := by simpa only [h₁] using inv_mul_cancel a
  have hbb : b * b = 1 := by simpa only [h₂] using inv_mul_cancel b
  have hrev (z : G) (hz : MulAut.conj z (a * b) = (a * b)⁻¹) :
      ∀ w ∈ P, MulAut.conj z w = w⁻¹ := by
    have h : MulAut.conj z x = x⁻¹ := by rw [← hj', map_pow, hz, inv_pow]
    rw [← hgen]
    intro w hw
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hw
    rw [map_zpow, h, inv_zpow]
  refine ⟨⟨ha, hrev a ?_⟩, ⟨hb, hrev b ?_⟩⟩
  · change a * (a * b) * a⁻¹ = _
    rw [mul_inv_rev, h₁, h₂, ← mul_assoc a a, haa, one_mul]
  · change b * (a * b) * b⁻¹ = _
    rw [mul_inv_rev, h₁, h₂, mul_assoc b, mul_assoc a, hbb, mul_one]

private theorem central_product (P K : Subgroup G) (hP : Nat.card P = p)
    (hK : K ≤ centralizer (P : Set G))
    (hC : Nat.card (centralizer (P : Set G)) = p * Nat.card K)
    (hc : ¬ p ∣ Nat.card K) (x : G) (hxP : x ∈ P) :
    Function.Bijective (fun z : P × K =>
      (⟨z.1.val * (x * z.2.val), by
        let : IsCyclic P := isCyclic_of_prime_card hP
        have hs : P ≤ centralizer (P : Set G) := by
          intro a ha
          exact mem_centralizer_iff.mpr fun b hb =>
            congrArg Subtype.val (mul_comm (⟨b, hb⟩ : P) ⟨a, ha⟩)
        exact mul_mem (hs z.1.property) (mul_mem (hs hxP) (hK z.2.property))
      ⟩ : centralizer (P : Set G))) := by
  classical
  let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite (centralizer (P : Set G))
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_prod, hP, hC]⟩
  rintro ⟨a, b⟩ ⟨c, d⟩ he
  have hdis : Disjoint P K := disjoint_of_coprime_natCard
    (by rw [hP]; exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hc)
  have h : a.val * (x * b.val) = c.val * (x * d.val) := congrArg Subtype.val he
  rw [← mul_assoc, ← mul_assoc] at h
  have heq : (a * (⟨x, hxP⟩ : P), b) = (c * (⟨x, hxP⟩ : P), d) :=
    mul_injective_of_disjoint hdis h
  exact Prod.ext (mul_right_cancel (Prod.mk.inj heq).1) (Prod.mk.inj heq).2

/-- The average of the involution class product coefficients has a square numerator. -/
theorem coset_square_count (hp : 2 < p) (P K : Subgroup G) [Fintype K]
    (hP : Nat.card P = p) (hK : K ≤ centralizer (P : Set G))
    (hC : Nat.card (centralizer (P : Set G)) = p * Nat.card K)
    (hc : ¬ p ∣ Nat.card K) (x t : G) (hx : orderOf x = p)
    (hgen : zpowers x = P) (ht : orderOf t = 2) :
    p * ∑ k : K, MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t)
      (ConjClasses.mk (x * k.val)) = Nat.card (reversingClass P t) ^ 2 := by
  classical
  let I := (ConjClasses.mk t).carrier
  let W := reversingClass P t
  let F (k : K) := {q : G × G // q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 * q.2 = x * k.val}
  let A := P × Σ k : K, F k
  have hsplit := central_product P K hP hK hC hc x (hgen ▸ mem_zpowers _)
  have hpair (z : A) := coset_reversers P K hK hc x t hx hgen ht z.2.1
    z.2.2.property.1 z.2.2.property.2.1 z.2.2.property.2.2
  let f : A → W × W := fun z =>
    (⟨_, translate_reverser hp hx hgen (hpair z).1 z.1.property⟩, ⟨_, (hpair z).2⟩)
  have hi : Function.Injective f := by
    rintro ⟨a, k, ⟨u, v⟩, _, _, hu⟩ ⟨b, l, ⟨w, s⟩, _, _, hw⟩ he
    have h₁ : a.val * u = b.val * w := congrArg (fun z : W × W => z.1.val) he
    have h₂ : v = s := congrArg (fun z : W × W => z.2.val) he
    subst s
    change u * v = x * k.val at hu
    change w * v = x * l.val at hw
    have hb : (a, k) = (b, l) := by
      apply hsplit.1
      apply Subtype.ext
      change a.val * (x * k.val) = b.val * (x * l.val)
      rw [← hu, ← hw, ← mul_assoc, ← mul_assoc, h₁]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    obtain rfl := mul_left_cancel h₁
    rfl
  have hs : Function.Surjective f := by
    rintro ⟨a, b⟩
    have hmem : a.val * b.val ∈ centralizer (P : Set G) := by
      apply mem_centralizer_iff.mpr
      intro y hy
      have h : MulAut.conj (a.val * b.val) y = y := by
        rw [map_mul, MulAut.mul_apply, b.property.2 y hy, map_inv, a.property.2 y hy, inv_inv]
      exact (mul_inv_eq_iff_eq_mul.mp h).symm
    obtain ⟨⟨u, k⟩, he⟩ := hsplit.2 ⟨_, hmem⟩
    have h : u.val * (x * k.val) = a.val * b.val := congrArg Subtype.val he
    have ha := translate_reverser hp hx hgen a.property (P.inv_mem u.property)
    have heq : u.val⁻¹ * a.val * b.val = x * k.val := by
      rw [mul_assoc, ← h, inv_mul_cancel_left]
    exact ⟨⟨u, k, ⟨u.val⁻¹ * a.val, b.val⟩, ha.1, b.property.1, heq⟩,
      Prod.ext (Subtype.ext (mul_inv_cancel_left _ _)) rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)
  have hF (k : K) : Nat.card (F k) = MonoidAlgebra.classMulCoeff G (ConjClasses.mk t)
      (ConjClasses.mk t) (ConjClasses.mk (x * k.val)) :=
    (MonoidAlgebra.classMulCoeff_eq ConjClasses.mem_carrier_mk).symm
  unfold A at hcard
  rwa [Nat.card_prod, Nat.card_prod, Nat.card_sigma, hP, sum_congr rfl (fun k _ => hF k),
    ← sq] at hcard

end Erdos1160.CharacterRows
