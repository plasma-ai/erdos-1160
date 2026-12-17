module

public import Mathlib.GroupTheory.Nilpotent

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160

variable {H : Type*} [Group H] [Finite H]

private noncomputable def primarySylow (p : (Nat.card H).primeFactors) : Sylow p H :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  default

private theorem primarySylow_card_product :
    (∏ p : (Nat.card H).primeFactors, Nat.card (primarySylow p : Sylow p H)) = Nat.card H := by
  calc
    _ = ∏ p : (Nat.card H).primeFactors, (p : ℕ) ^ (Nat.card H).factorization p := by
      apply Finset.prod_congr rfl
      intro p _
      let : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      exact (primarySylow p : Sylow p H).card_eq_multiplicity
    _ = _ := (Nat.prod_primeFactors_coe_pow_factorization Nat.card_pos.ne').symm

variable [Group.IsNilpotent H]

private theorem iSup_primarySylow_eq_top :
    (⨆ p : (Nat.card H).primeFactors, ((primarySylow p : Sylow p H) : Subgroup H)) = ⊤ := by
  classical
  let I := (Nat.card H).primeFactors
  let P (p : I) : Subgroup H := (primarySylow p : Sylow p H).toSubgroup
  let (p : I) : Fintype (P p) := Fintype.ofFinite _
  have hcomm : Pairwise fun p q : I => ∀ x y : H, x ∈ P p → y ∈ P q → Commute x y :=
    by
      intro p q hpq
      let : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      let : Fact (Nat.Prime (q : ℕ)) := ⟨Nat.prime_of_mem_primeFactors q.property⟩
      have hpq' : (p : ℕ) ≠ q := fun hp => hpq (Subtype.ext hp)
      apply Subgroup.commute_of_normal_of_disjoint _ _ (inferInstance : (P p).Normal)
        (inferInstance : (P q).Normal)
      exact IsPGroup.disjoint_of_ne p q hpq' _ _
        (primarySylow p : Sylow p H).isPGroup' (primarySylow q : Sylow q H).isPGroup'
  have hcoprime : Pairwise fun p q : I => Nat.Coprime (Fintype.card (P p)) (Fintype.card (P q)) := by
    intro p q hpq
    let : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    let : Fact (Nat.Prime (q : ℕ)) := ⟨Nat.prime_of_mem_primeFactors q.property⟩
    have hpq' : (p : ℕ) ≠ q := fun hp => hpq (Subtype.ext hp)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact IsPGroup.coprime_card_of_ne p q hpq' _ _
      (primarySylow p : Sylow p H).isPGroup' (primarySylow q : Sylow q H).isPGroup'
  let f := Subgroup.noncommPiCoprod hcomm
  have hi : Function.Injective f :=
    Subgroup.injective_noncommPiCoprod_of_iSupIndep (Subgroup.independent_of_coprime_order hcomm hcoprime)
  have hc : Nat.card (∀ p : I, P p) = Nat.card H := by
    rw [Nat.card_pi]
    exact primarySylow_card_product
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr ⟨hi, hc⟩
  change (⨆ p : I, P p) = ⊤
  rw [← Subgroup.noncommPiCoprod_range (hcomm := hcomm)]
  exact f.range_eq_top_of_surjective hf.surjective

private theorem primarySylow_characteristic (p : (Nat.card H).primeFactors) :
    (primarySylow p : Sylow p H).Characteristic := by
  let : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  exact Sylow.characteristic_of_normal (primarySylow p) inferInstance

private noncomputable def primaryRestriction :
    MulAut H →* (∀ p : (Nat.card H).primeFactors, MulAut (primarySylow p : Sylow p H)) :=
  letI (p : (Nat.card H).primeFactors) := primarySylow_characteristic (H := H) p
  MonoidHom.pi fun p => MulAut.characteristic (primarySylow p : Sylow p H).toSubgroup

private theorem primaryRestriction_injective : Function.Injective (primaryRestriction (H := H)) := by
  intro a b hab
  have hle : (⨆ p : (Nat.card H).primeFactors, ((primarySylow p : Sylow p H) : Subgroup H)) ≤
      a.toMonoidHom.eqLocus b.toMonoidHom := by
    refine iSup_le fun p x hx => ?_
    have h := congrFun hab p
    exact congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hx⟩)
  ext x
  exact hle (iSup_primarySylow_eq_top (H := H) ▸ Subgroup.mem_top x)

/-- Bounds for the Sylow two-subgroups of the primary automorphism groups multiply
to a bound for the Sylow two-subgroups of the full automorphism group. -/
theorem card_sylow_two_mulAut_le_of_prime_components (c : ℕ)
    (h : ∀ (p : (Nat.card H).primeFactors) (P : Sylow p H) (T : Sylow 2 (MulAut P)),
      Nat.card T ≤ Nat.card P ^ c)
    (S : Sylow 2 (MulAut H)) : Nat.card S ≤ Nat.card H ^ c := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let I := (Nat.card H).primeFactors
  let P (p : I) : Sylow p H := primarySylow p
  let (p : I) := primarySylow_characteristic (H := H) p
  let (p : I) : Finite (MulAut (P p)) :=
    Finite.of_injective (fun e : MulAut (P p) => (e : P p → P p)) DFunLike.coe_injective
  let f (p : I) : MulAut H →* MulAut (P p) := MulAut.characteristic (P p).toSubgroup
  have hT (p : I) : ∃ T : Sylow 2 (MulAut (P p)), S.toSubgroup.map (f p) ≤ T :=
    (S.isPGroup'.map (f p)).exists_le_sylow
  choose T hT using hT
  let j : S →* (∀ p : I, T p) := MonoidHom.pi fun p =>
    ((f p).domRestrict S.toSubgroup).codRestrict (T p).toSubgroup
      (fun a => hT p (Subgroup.mem_map_of_mem (f p) a.property))
  have hj : Function.Injective j := by
    intro a b hab
    apply Subtype.ext
    apply primaryRestriction_injective
    funext p
    exact congrArg Subtype.val (congrFun hab p)
  calc
    _ ≤ Nat.card (∀ p : I, T p) := Nat.card_le_card_of_injective j hj
    _ = ∏ p : I, Nat.card (T p) := Nat.card_pi
    _ ≤ ∏ p : I, Nat.card (P p) ^ c := Finset.prod_le_prod fun p _ => h p (P p) (T p)
    _ = (∏ p : I, Nat.card (P p)) ^ c := Finset.prod_pow _ _ _
    _ = _ := congrArg (· ^ c) primarySylow_card_product

end Erdos1160

/-- info: 'Erdos1160.card_sylow_two_mulAut_le_of_prime_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_mulAut_le_of_prime_components
