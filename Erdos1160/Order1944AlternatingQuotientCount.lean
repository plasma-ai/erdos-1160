module

public import Erdos1160.OddPartThreeSplitCount
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Erdos1160.EightAutomorphismOrder
import Erdos1160.OrderEight
import Erdos1160.OrderEightAutomorphismCount
import Erdos1160.PrimeActionConjugacy

/-!
# Counting order-24 central covers of the alternating group

A quotient onto the alternating group with kernel of order two rules out
the trivial action of the group of order three. Only two Sylow two models
admit a nontrivial action, and each has one class of such actions.
-/

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

private abbrev C3 := Multiplicative (ZMod 3)

private theorem alternating_four_central_cube_eq_one (a : alternatingGroup (Fin 4)) :
    a ^ 3 = 1 → (∀ b, a * b = b * a) → a = 1 := by
  suffices ∀ a : alternatingGroup (Fin 4), a ^ 3 = 1 → (∀ b, a * b = b * a) → a = 1 from this a
  decide +kernel

private theorem no_direct_product_of_alternating_quotient
    {Q K : Type*} [Group Q] [Group K] (π : Q →* alternatingGroup (Fin 4))
    (hπ : Function.Surjective π) (hK : Nat.card π.ker = 2) :
    ¬ Nonempty (Q ≃* K × C3) := by
  rintro ⟨e⟩
  let t : C3 := Multiplicative.ofAdd (1 : ZMod 3)
  let a := e.symm (1, t)
  have ha : e a = (1, t) := e.apply_symm_apply _
  have ht : t ^ 3 = 1 := by decide +kernel
  have htne : t ≠ 1 := by decide +kernel
  have ha3 : a ^ 3 = 1 := by
    apply e.injective
    rw [map_pow, ha, map_one]
    exact Prod.ext (one_pow _) ht
  have han : a ≠ 1 := by
    intro h
    apply htne
    have he : e a = (1, 1) := by rw [h, map_one]; rfl
    exact congrArg Prod.snd (ha.symm.trans he)
  have hacomm (x : Q) : a * x = x * a := by
    apply e.injective
    rw [map_mul, map_mul, ha]
    exact Prod.ext (by simp) (mul_comm _ _)
  have hπa : π a = 1 := by
    apply alternating_four_central_cube_eq_one
    · rw [← map_pow, ha3, map_one]
    · intro b
      obtain ⟨x, rfl⟩ := hπ b
      rw [← map_mul, ← map_mul, hacomm]
  have ha2 : orderOf a ∣ 2 := by
    rw [← hK]
    exact π.ker.orderOf_dvd_natCard (MonoidHom.mem_ker.mpr hπa)
  have ha1 : orderOf a ∣ 1 :=
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr ha3) ha2
  exact han (orderOf_eq_one_iff.mp (Nat.dvd_one.mp ha1))

/-- At most two isomorphism classes of groups of order 24 have a normal Sylow
two subgroup and a central kernel of order two over the alternating group. -/
theorem gWith_order1944_alternating_quotients_le :
    gWith (fun Q => HasNormalSylowTwo Q ∧ ∃ π : Q →* alternatingGroup (Fin 4),
      Function.Surjective π ∧ Nat.card π.ker = 2 ∧ π.ker ≤ Subgroup.center Q) 24 ≤ 2 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let M (b : Bool) : FiniteGrp.{0} :=
    bif b then FiniteGrp.of (QuaternionGroup 2) else FiniteGrp.of (Multiplicative (Fin 3 → ZMod 2))
  have hM (b : Bool) : Nat.card (M b) = 8 := by
    cases b
    · change Nat.card (Multiplicative (Fin 3 → ZMod 2)) = 8
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
      decide
    · change Nat.card (QuaternionGroup 2) = 8
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hC : Nat.card C3 = 3 := by simp [C3]
  have hactions (b : Bool) :=
    exists_three_action_representatives (M b) (nine_not_dvd_card_mulAut_order_eight (hM b))
  let ψ (b : Bool) := (hactions b).choose
  let (K : Type) [Group K] [Finite K] (φ : C3 →* MulAut K) : Finite (K ⋊[φ] C3) :=
    Finite.of_equiv (K × C3) SemidirectProduct.equivProd.symm
  let F (b : Bool) := cls (FiniteGrp.of (M b ⋊[ψ b] C3))
  have hcover : classesWith (fun Q => HasNormalSylowTwo Q ∧
      ∃ π : Q →* alternatingGroup (Fin 4), Function.Surjective π ∧
        Nat.card π.ker = 2 ∧ π.ker ≤ Subgroup.center Q) 24 ⊆ Set.range F := by
    rintro _ ⟨Q, ⟨hQ, ⟨P, hP⟩, π, hπ, hπker, _⟩, rfl⟩
    obtain ⟨φ, ⟨e⟩⟩ := odd_part_three_split_of_normal_sylow_two (a := 3) P hQ hP
    have hPcard : Nat.card P = 8 := (sylow_two_order_and_index_of_card_three_mul (a := 3) P hQ).1
    have htransport (K : Type) [Group K] (f : P ≃* K) :
        ∃ ξ : C3 →* MulAut K, Nonempty (Q ≃* K ⋊[ξ] C3) :=
      ⟨_, ⟨e.trans (SemidirectProduct.congr' (φ₁ := φ) f (MulEquiv.refl C3))⟩⟩
    have hbad (K : Type) [Group K] (hAut : ¬ 3 ∣ Nat.card (MulAut K)) (f : P ≃* K) : False := by
      obtain ⟨ξ, ⟨v⟩⟩ := htransport K f
      have hξ := prime_action_eq_one_of_not_dvd hC hAut ξ
      subst ξ
      exact no_direct_product_of_alternating_quotient π hπ hπker ⟨v.trans mulEquivProd⟩
    have hgood (b : Bool) (f : P ≃* M b) : cls Q ∈ Set.range F := by
      obtain ⟨ξ, ⟨v⟩⟩ := htransport (M b) f
      obtain ⟨t, ⟨w⟩⟩ := (hactions b).choose_spec ξ
      cases t
      · exact (no_direct_product_of_alternating_quotient π hπ hπker
          ⟨v.trans (w.trans mulEquivProd)⟩).elim
      · exact ⟨b, (cls_eq_iff _ _).2 ⟨(v.trans w).symm⟩⟩
    rcases order_eight_models P hPcard with f | f | f | f | f
    · exact (hbad _ three_not_dvd_card_mulAut_cyclic_eight f.some).elim
    · exact (hbad _ three_not_dvd_card_mulAut_cyclic_four_times_two f.some).elim
    · exact hgood false f.some
    · exact (hbad _ three_not_dvd_card_mulAut_dihedral_four f.some).elim
    · exact hgood true f.some
  calc
    _ ≤ (Set.range F).ncard := Set.ncard_le_ncard hcover (Set.finite_range F)
    _ ≤ Nat.card Bool := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]

/-- info: 'Erdos1160.gWith_order1944_alternating_quotients_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_order1944_alternating_quotients_le

end Erdos1160
