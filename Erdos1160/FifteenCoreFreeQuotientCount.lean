module

public import Erdos1160.OddHallQuotientCatalog
import Erdos1160.SelfCentralizingOddHall
import all Erdos1160.OrderOneTwentyNormalFifteen
import Erdos1160.OrderFifteenCyclic

/-! # Solvable quotients with trivial two-core and odd part fifteen -/

@[expose] public section

open Subgroup Finset
namespace Erdos1160

namespace FifteenCoreFree

private abbrev Model := OrderEightParent 1

private local instance : Fintype Model := inferInstanceAs (Fintype (Fin 8))
private local instance : DecidableEq Model := inferInstanceAs (DecidableEq (Fin 8))

private def code (k : ℕ) (s : Finset Model) : Prop :=
  s.card = k ∧ 1 ∈ s ∧ ∀ x ∈ s, ∀ y ∈ s, x*y ∈ s

private instance (k : ℕ) (s : Finset Model) : Decidable (code k s) := by
  unfold code
  infer_instance

private theorem card_codes :
    (univ.filter (code 2)).card = 3 ∧
    (univ.filter (code 4)).card = 3 ∧
    (univ.filter (code 8)).card = 1 := by decide +kernel

private theorem quotient_count (b : ℕ) :
    gWith (fun G => Group.IsSolvable G ∧ ∀ K : Subgroup G, K.Normal → IsPGroup 2 K → K = ⊥)
      (2 ^ b * 15) ≤ (univ.filter (code (2^b))).card := by
  classical
  let A := CyclicPrime 15
  let S : Sylow 2 (MulAut A) := default
  let f := orderEightProductAutFifteen.symm.toMonoidHom.comp S.toSubgroup.subtype
  have hf : Function.Injective f := orderEightProductAutFifteen.symm.injective.comp Subtype.val_injective
  let T := {U : Subgroup S // Nat.card U = 2^b}
  let model (U : T) := cls (oddHallCatalogModel S U.val)
  have hcover : classesWith (fun G => Group.IsSolvable G ∧
      ∀ K : Subgroup G, K.Normal → IsPGroup 2 K → K = ⊥) (2^b*15) ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hs, hfree⟩, rfl⟩
    let : Group.IsSolvable G := hs
    obtain ⟨H, hn, hH, _, hc⟩ := exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen
      (a := b) (q := 15) (Or.inr rfl) hG hfree
    let : H.Normal := hn
    let : IsCyclic H := isCyclic_of_card_fifteen hH
    let e : H ≃* A := mulEquivOfCyclicCardEq (hH.trans card_fifteen.symm)
    obtain ⟨U, ⟨u⟩⟩ := exists_mulEquiv_oddHallCatalogModel S H hG hH (by decide) hc e
    have hu := (Nat.card_congr u.toEquiv).symm.trans hG
    change Nat.card (A ⋊[oddHallCatalogAction S U] U) = 2^b*15 at hu
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, show Nat.card A = 15 from card_fifteen] at hu
    exact ⟨⟨U,by omega⟩,(cls_eq_iff _ _).2 ⟨u.symm⟩⟩
  let enc (U : T) : ↥(univ.filter (code (2^b))) := by
    let J := U.val.map f
    let s := (J : Set Model).toFinset
    refine ⟨s,mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩⟩
    · exact (Set.toFinset_card _).trans ((Nat.card_eq_fintype_card.symm).trans
        ((card_map_of_injective hf).trans U.property))
    · exact Set.mem_toFinset.mpr J.one_mem
    · intro x hx y hy
      exact Set.mem_toFinset.mpr (J.mul_mem (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy))
  have hinj : Function.Injective enc := by
    intro U V h
    apply Subtype.ext
    apply Subgroup.map_injective hf
    have he := congrArg Subtype.val h
    change ((U.val.map f : Set Model).toFinset) = ((V.val.map f : Set Model).toFinset) at he
    exact SetLike.coe_injective (Set.toFinset_inj.mp he)
  exact (Set.ncard_le_ncard hcover (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans
      ((Nat.card_le_card_of_injective enc hinj).trans_eq (by rw [Nat.card_eq_fintype_card,Fintype.card_coe])))

theorem quotient_count_one : gWith (fun G => Group.IsSolvable G ∧
    ∀ K : Subgroup G, K.Normal → IsPGroup 2 K → K = ⊥) 30 ≤ 3 :=
  (quotient_count 1).trans_eq card_codes.1

theorem quotient_count_two : gWith (fun G => Group.IsSolvable G ∧
    ∀ K : Subgroup G, K.Normal → IsPGroup 2 K → K = ⊥) 60 ≤ 3 :=
  (quotient_count 2).trans_eq card_codes.2.1

theorem quotient_count_three : gWith (fun G => Group.IsSolvable G ∧
    ∀ K : Subgroup G, K.Normal → IsPGroup 2 K → K = ⊥) 120 ≤ 1 :=
  (quotient_count 3).trans_eq card_codes.2.2

end FifteenCoreFree
end Erdos1160
