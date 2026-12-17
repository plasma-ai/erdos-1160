module

public import Erdos1160.AbelianOrderTwentySeven
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Central charts from abelian quotients of order twenty-seven

Lifting the cyclic generators of the quotient leaves one central coordinate of
order three. Their powers and commutators specify the central corrections.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- A central chart with three quotient coordinates and one central coordinate. -/
def Order81CentralChart (G : Type*) [Group G] (m n p : ℕ) (a b c d e f : Fin 3) : Prop :=
  ∃ x y w z : G, (∀ t, Commute z t) ∧ orderOf z = 3 ∧
    x ^ m = z ^ (a : ℕ) ∧ y ^ n = z ^ (b : ℕ) ∧ w ^ p = z ^ (c : ℕ) ∧
    y * x = z ^ (d : ℕ) * x * y ∧ w * x = z ^ (e : ℕ) * x * w ∧
    w * y = z ^ (f : ℕ) * y * w ∧
    Function.Bijective (fun t : Fin m × Fin n × Fin p × Fin 3 =>
      x ^ (t.1 : ℕ) * y ^ (t.2.1 : ℕ) * w ^ (t.2.2.1 : ℕ) * z ^ (t.2.2.2 : ℕ))

private abbrev Cyclic (n : ℕ) := Multiplicative (ZMod n)

private abbrev ThreeFactors (m n p : ℕ) := Cyclic m × Cyclic n × Cyclic p

private def gen (n : ℕ) : Cyclic n := Multiplicative.ofAdd (1 : ZMod n)

private theorem gen_pow (n : ℕ) (k : ℕ) :
    (gen n ^ k).toAdd = (k : ZMod n) := by
  change k • (1 : ZMod n) = _
  exact nsmul_one k

private theorem gen_pow_order (n : ℕ) : gen n ^ n = 1 := by
  apply Multiplicative.toAdd.injective
  rw [gen_pow, ZMod.natCast_self]
  rfl

/-- Every element in the cyclic subgroup of order three has a bounded power coordinate. -/
theorem order81_exists_zpowers_three_word {G : Type*} [Group G] {z t : G}
    (hz : orderOf z = 3) (ht : t ∈ Subgroup.zpowers z) :
    ∃ a : Fin 3, z ^ (a : ℕ) = t := by
  classical
  have hzfin : IsOfFinOrder z := orderOf_pos_iff.mp (by omega)
  obtain ⟨k, hk, hkt⟩ := Finset.mem_image.mp (hzfin.mem_zpowers_iff_mem_range_orderOf.mp ht)
  exact ⟨⟨k, by simpa [hz] using hk⟩, hkt⟩

/-- Lifts of the three quotient generators give a bijection of ordered words. -/
theorem order81_chart_word_bijective {G : Type*} [Group G] [Finite G]
    {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
    (hG : Nat.card G = m * n * p * 3)
    (π : G →* (Multiplicative (ZMod m) × Multiplicative (ZMod n) × Multiplicative (ZMod p)))
    (x y w z : G) (hker : π.ker = Subgroup.zpowers z) (hz : orderOf z = 3)
    (hx : π x = (Multiplicative.ofAdd (1 : ZMod m), 1, 1))
    (hy : π y = (1, Multiplicative.ofAdd (1 : ZMod n), 1))
    (hw : π w = (1, 1, Multiplicative.ofAdd (1 : ZMod p))) :
    Function.Bijective (fun t : Fin m × Fin n × Fin p × Fin 3 =>
      x ^ (t.1 : ℕ) * y ^ (t.2.1 : ℕ) * w ^ (t.2.2.1 : ℕ) * z ^ (t.2.2.2 : ℕ)) := by
  classical
  change π x = (gen m, 1, 1) at hx
  change π y = (1, gen n, 1) at hy
  change π w = (1, 1, gen p) at hw
  let := Fintype.ofFinite G
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro g
    let v := π g
    let i : Fin m := ⟨v.1.toAdd.val, ZMod.val_lt _⟩
    let j : Fin n := ⟨v.2.1.toAdd.val, ZMod.val_lt _⟩
    let k : Fin p := ⟨v.2.2.toAdd.val, ZMod.val_lt _⟩
    let u := x ^ (i : ℕ) * y ^ (j : ℕ) * w ^ (k : ℕ)
    have heq : π u = π g := by
      change π (x ^ (i : ℕ) * y ^ (j : ℕ) * w ^ (k : ℕ)) = v
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, hx, hy, hw]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · apply Multiplicative.toAdd.injective
        simpa only [Prod.fst_mul, Prod.pow_fst, one_pow, mul_one, gen_pow, i] using
          ZMod.natCast_zmod_val v.1.toAdd
      · apply Multiplicative.toAdd.injective
        simpa only [Prod.snd_mul, Prod.pow_snd, Prod.fst_mul, Prod.pow_fst, one_pow,
          one_mul, mul_one, gen_pow, j] using ZMod.natCast_zmod_val v.2.1.toAdd
      · apply Multiplicative.toAdd.injective
        simpa only [Prod.snd_mul, Prod.pow_snd, one_pow, one_mul, gen_pow, k] using
          ZMod.natCast_zmod_val v.2.2.toAdd
    have ht : u⁻¹ * g ∈ Subgroup.zpowers z := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
    obtain ⟨l, hl⟩ := order81_exists_zpowers_three_word hz ht
    exact ⟨(i, j, k, l), by change u * z ^ (l : ℕ) = g; rw [hl]; simp⟩
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG, Nat.card_prod,
      Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin, Nat.card_fin]
    simp only [Nat.mul_assoc]

/-- A power that is trivial in the quotient lies in the cyclic kernel. -/
theorem order81_pow_mem_chart_kernel {G H : Type*} [Group G] [Group H] {π : G →* H}
    {x z : G} {n : ℕ} (hker : π.ker = Subgroup.zpowers z) (hx : (π x) ^ n = 1) :
    x ^ n ∈ Subgroup.zpowers z := by
  rw [← hker, MonoidHom.mem_ker, map_pow, hx]

/-- Commuting quotient images give a discrepancy recorded by one central coordinate. -/
theorem order81_commutation_chart_parameter {G H : Type*} [Group G] [CommGroup H]
    {π : G →* H} {z : G} (hker : π.ker = Subgroup.zpowers z) (hz : orderOf z = 3)
    (x y : G) : ∃ a : Fin 3, y * x = z ^ (a : ℕ) * x * y := by
  have hc : y * x * (x * y)⁻¹ ∈ Subgroup.zpowers z := by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul,
      mul_comm (π y) (π x), mul_inv_cancel]
  obtain ⟨a, ha⟩ := order81_exists_zpowers_three_word hz hc
  exact ⟨a, by rw [ha]; simp [mul_assoc]⟩

private theorem cyclic_quotient_chart {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 81) {z : G} (hz : orderOf z = 3) (hcentral : ∀ t, Commute z t)
    (π : G →* ThreeFactors 27 1 1) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.zpowers z) :
    ∃ a : Fin 3, Order81CentralChart G 27 1 1 a 0 0 0 0 0 := by
  obtain ⟨x, hx⟩ := hπ (gen 27, 1, 1)
  have hpow : (π x) ^ 27 = 1 := by rw [hx]; ext <;> simp [gen_pow_order]
  obtain ⟨a, ha⟩ := order81_exists_zpowers_three_word hz (order81_pow_mem_chart_kernel hker hpow)
  refine ⟨a, x, 1, 1, z, hcentral, hz, ha.symm, by simp, by simp, by simp, by simp,
    by simp, ?_⟩
  apply order81_chart_word_bijective hG π x 1 1 z hker hz hx
  all_goals
    rw [map_one]
    exact Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

private theorem mixed_quotient_chart {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 81) {z : G} (hz : orderOf z = 3) (hcentral : ∀ t, Commute z t)
    (π : G →* ThreeFactors 9 3 1) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.zpowers z) :
    ∃ a b d : Fin 3, Order81CentralChart G 9 3 1 a b 0 d 0 0 := by
  obtain ⟨x, hx⟩ := hπ (gen 9, 1, 1)
  obtain ⟨y, hy⟩ := hπ (1, gen 3, 1)
  have hxpow : (π x) ^ 9 = 1 := by rw [hx]; ext <;> simp [gen_pow_order]
  have hypow : (π y) ^ 3 = 1 := by rw [hy]; ext <;> simp [gen_pow_order]
  obtain ⟨a, ha⟩ := order81_exists_zpowers_three_word hz (order81_pow_mem_chart_kernel hker hxpow)
  obtain ⟨b, hb⟩ := order81_exists_zpowers_three_word hz (order81_pow_mem_chart_kernel hker hypow)
  obtain ⟨d, hd⟩ := order81_commutation_chart_parameter hker hz x y
  refine ⟨a, b, d, x, y, 1, z, hcentral, hz, ha.symm, hb.symm, by simp, hd, by simp,
    by simp, ?_⟩
  apply order81_chart_word_bijective hG π x y 1 z hker hz hx hy
  rw [map_one]
  exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))

private abbrev ElementaryQuotient := Multiplicative (Fin 3 → ZMod 3)

/-- An abelian quotient of order twenty-seven gives a cyclic chart, a mixed chart,
or an elementary abelian quotient map for the rank-three chart. -/
theorem order81_abelian_quotient_chart_exists {G : Type} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hG : Nat.card G = 81) (hK : Nat.card K = 3)
    (hcentral : K ≤ Subgroup.center G) (hab : ∀ a b : G ⧸ K, a * b = b * a) :
    (∃ a : Fin 3, Order81CentralChart G 27 1 1 a 0 0 0 0 0) ∨
    (∃ a b d : Fin 3, Order81CentralChart G 9 3 1 a b 0 d 0 0) ∨
    (∃ (z : G) (π : G →* Multiplicative (Fin 3 → ZMod 3)),
      (∀ t, Commute z t) ∧ orderOf z = 3 ∧ Function.Surjective π ∧
        π.ker = Subgroup.zpowers z) := by
  classical
  have hQ : Nat.card (G ⧸ K) = 27 := by
    have h := K.card_mul_index
    rw [hK, hG, K.index_eq_card] at h
    omega
  let Q := FiniteGrp.of (G ⧸ K)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 (by rw [hK])
  let z : G := u
  have hz : orderOf z = 3 := (Subgroup.orderOf_coe u).trans hu
  have hzcentral (t : G) : Commute z t :=
    (Subgroup.mem_center_iff.mp (hcentral u.property) t).symm
  have hzpowers : Subgroup.zpowers z = K :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr u.property)
      (by rw [Nat.card_zpowers, hz, hK])
  have hmap {T : Type} [Group T] (e : (G ⧸ K) ≃* T) :
      Function.Surjective (e.toMonoidHom.comp (QuotientGroup.mk' K)) ∧
        (e.toMonoidHom.comp (QuotientGroup.mk' K)).ker = Subgroup.zpowers z := by
    constructor
    · exact e.surjective.comp (QuotientGroup.mk'_surjective K)
    · rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk', hzpowers]
  obtain hC | hD | hE := abelian_order_twenty_seven_models Q hQ hab
  · left
    obtain ⟨e⟩ := hC
    let : Unique (Cyclic 1) := inferInstanceAs (Unique (ZMod 1))
    let i : Cyclic 27 ≃* Cyclic 27 × Cyclic 1 := MulEquiv.prodUnique.symm
    let j : Cyclic 27 × Cyclic 1 ≃* ThreeFactors 27 1 1 :=
      MulEquiv.prodUnique.symm.trans MulEquiv.prodAssoc
    let e' : (G ⧸ K) ≃* ThreeFactors 27 1 1 := e.trans (i.trans j)
    exact cyclic_quotient_chart hG hz hzcentral (e'.toMonoidHom.comp (QuotientGroup.mk' K))
      (hmap e').1 (hmap e').2
  · right
    left
    obtain ⟨e⟩ := hD
    let : Unique (Cyclic 1) := inferInstanceAs (Unique (ZMod 1))
    let i : Cyclic 9 × Cyclic 3 ≃* ThreeFactors 9 3 1 :=
      MulEquiv.prodUnique.symm.trans MulEquiv.prodAssoc
    let e' : (G ⧸ K) ≃* ThreeFactors 9 3 1 := e.trans i
    exact mixed_quotient_chart hG hz hzcentral (e'.toMonoidHom.comp (QuotientGroup.mk' K))
      (hmap e').1 (hmap e').2
  · right
    right
    obtain ⟨e⟩ := hE
    let e' : (G ⧸ K) ≃* ElementaryQuotient := e
    exact ⟨z, e'.toMonoidHom.comp (QuotientGroup.mk' K), hzcentral, hz, (hmap e').1, (hmap e').2⟩

end Erdos1160

/--
info: 'Erdos1160.order81_abelian_quotient_chart_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order81_abelian_quotient_chart_exists
