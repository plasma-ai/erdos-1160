module

public import Erdos1160.Order2100Radical
public import Erdos1160.OrderThreeHundredCentral

import Erdos1160.OrderThreeHundredSylow
import all Erdos1160.OrderThreeHundredSixtyRadicalFree

/-!
# The nonsolvable groups of order 2100

The normal subgroup of order seven has a nonsolvable complement of order
300. Its cyclic factor of order five and its alternating factor both act
trivially on the normal subgroup.
-/

@[expose] public section

namespace Erdos1160

private abbrev FiveTimesAlternating := CyclicPrime 5 × alternatingGroup (Fin 5)

private theorem order300_nonsolvable_model {H : Type} [Group H] [Finite H]
    (hH : Nat.card H = 300) (hns : ¬ Group.IsSolvable H) :
    Nonempty (H ≃* FiveTimesAlternating) := by
  rcases order_three_hundred_sylow_five_cases hH with ⟨P, hPn, hP⟩ | ⟨K, _, hK, ⟨e⟩⟩
  · let : P.Normal := hPn
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let : Group.IsNilpotent P := (IsPGroup.of_card (p := 5) (n := 2) hP).isNilpotent
    have hc : Nat.card (H ⧸ P) = 12 := by
      have h := P.card_mul_index
      rw [hP, hH, P.index_eq_card] at h
      omega
    let : Group.IsSolvable (H ⧸ P) := isSolvable_of_card_dvd_seventy_two (hc.symm ▸ (by decide : 12 ∣ 72))
    exact (hns (Group.isSolvable_of_subgroup_quotient P)).elim
  · exact order_three_hundred_mulEquiv_cyclic_five_prod_alternating_five hH K hK e

private theorem order2100_action_eq_one {H K : Type} [Group H] [Group K] [Finite K]
    (e : H ≃* FiveTimesAlternating) (hK : Nat.card K = 7) (φ : H →* MulAut K) : φ = 1 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : IsCyclic K := isCyclic_of_prime_card hK
  have hAut : Nat.card (MulAut K) = 6 := by rw [IsCyclic.card_mulAut, hK]; decide
  let A := alternatingGroup (Fin 5)
  let : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  have hA : Nat.card A = 60 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have hC : Nat.card (CyclicPrime 5) = 5 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let ψ := φ.comp e.symm.toMonoidHom
  let α : A →* MulAut K := ψ.comp (MonoidHom.inr (CyclicPrime 5) A)
  let β : CyclicPrime 5 →* MulAut K := ψ.comp (MonoidHom.inl (CyclicPrime 5) A)
  have hker := (IsSimpleGroup.eq_bot_or_eq_top_of_normal α.ker).resolve_left fun h => by
    have hd := Subgroup.card_dvd_of_injective α (α.ker_eq_bot_iff.mp h)
    rw [hA, hAut] at hd
    exact (by decide : ¬ 60 ∣ 6) hd
  have ha (x : A) : α x = 1 := MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top x)
  have hb (x : CyclicPrime 5) : β x = 1 := by
    apply orderOf_eq_one_iff.mp
    exact Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 5 6)
      ((orderOf_map_dvd β x).trans ((orderOf_dvd_natCard x).trans (dvd_of_eq hC)))
      ((orderOf_dvd_natCard (β x)).trans (dvd_of_eq hAut))
  have hψ (z : FiveTimesAlternating) : ψ z = 1 := by
    rcases z with ⟨x, y⟩
    rw [show (x, y) = (x, (1 : A)) * (1, y) by simp, map_mul]
    exact (congrArg₂ (· * ·) (hb x) (ha y)).trans (one_mul _)
  exact MonoidHom.ext fun x => by simpa [ψ] using hψ (e x)

/-- Every nonsolvable group of order 2100 is the direct product of the
cyclic groups of orders seven and five and the alternating group on five letters. -/
theorem order2100_nonsolvable_model (G : FiniteGrp.{0}) (hG : Nat.card G = 2100)
    (hns : ¬ Group.IsSolvable G) :
    Nonempty (G ≃* CyclicPrime 7 × (CyclicPrime 5 × alternatingGroup (Fin 5))) := by
  obtain ⟨K, hKn, hK⟩ := order2100_has_normal_seven G hG hns
  let : K.Normal := hKn
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Group.IsNilpotent K := (IsPGroup.of_card (p := 7) (n := 1) hK).isNilpotent
  have hi : K.index = 300 := by have hh := K.card_mul_index; rw [hG, hK] at hh; omega
  obtain ⟨H, hc⟩ := Subgroup.exists_right_complement'_of_coprime (show (Nat.card K).Coprime K.index by
    rw [hK, hi]; decide)
  have hH : Nat.card H = 300 := hc.symm.index_eq_card.symm.trans hi
  have hnH : ¬ Group.IsSolvable H := by
    intro hs
    let : Group.IsSolvable H := hs
    let η : H ≃* G ⧸ K := hc.symm.QuotientMulEquiv.symm
    let : Group.IsSolvable (G ⧸ K) := Group.isSolvable_of_surjective (f := η.toMonoidHom) η.surjective
    exact hns (Group.isSolvable_of_subgroup_quotient K)
  obtain ⟨eH⟩ := order300_nonsolvable_model hH hnH
  obtain ⟨φ, ⟨e⟩⟩ : ∃ φ : H →* MulAut K, Nonempty (G ≃* K ⋊[φ] H) :=
    ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hc).symm⟩⟩
  rw [order2100_action_eq_one eH hK φ] at e
  let eK : K ≃* CyclicPrime 7 := mulEquivOfPrimeCardEq hK (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  exact ⟨e.trans (SemidirectProduct.mulEquivProd.trans (eK.prodCongr eH))⟩

/-- At most one isomorphism class of order 2100 is nonsolvable. -/
theorem gWith_order2100_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 2100 ≤ 1 := by
  let D := FiniteGrp.of (CyclicPrime 7 × (CyclicPrime 5 × alternatingGroup (Fin 5)))
  have hsub : classesWith (fun G => ¬ Group.IsSolvable G) 2100 ⊆ {cls D} := by
    rintro _ ⟨G, ⟨hG, hns⟩, rfl⟩
    exact (cls_eq_iff G D).mpr (order2100_nonsolvable_model G hG hns)
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- Exactly one isomorphism class of order 2100 is nonsolvable. -/
theorem gWith_order2100_nonsolvable_eq_one : gWith (fun G => ¬ Group.IsSolvable G) 2100 = 1 := by
  let A := alternatingGroup (Fin 5)
  let : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  let D := FiniteGrp.of (CyclicPrime 7 × (CyclicPrime 5 × A))
  have hcardA : Nat.card A = 60 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have hcardC (p : ℕ) : Nat.card (CyclicPrime p) = p := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcard : Nat.card D = 2100 := by
    change Nat.card (CyclicPrime 7 × (CyclicPrime 5 × A)) = 2100
    rw [Nat.card_prod, Nat.card_prod, hcardC, hcardC, hcardA]
  have hns : ¬ Group.IsSolvable D := by
    intro hs
    let : Group.IsSolvable D := hs
    let π : D →* A := (MonoidHom.snd (CyclicPrime 5) A).comp (MonoidHom.snd (CyclicPrime 7) _)
    have hπ : Function.Surjective π := fun a => ⟨(1, 1, a), rfl⟩
    have hsA := Group.isSolvable_of_surjective (f := π) hπ
    let : IsMulCommutative A := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hsA)
    have hp : (Nat.card A).Prime := IsSimpleGroup.prime_card
    rw [hcardA] at hp
    exact (by decide : ¬ Nat.Prime 60) hp
  have hmem : cls D ∈ classesWith (fun G => ¬ Group.IsSolvable G) 2100 := ⟨D, ⟨hcard, hns⟩, rfl⟩
  exact Nat.le_antisymm gWith_order2100_nonsolvable_le
    (Set.ncard_pos (classesWith_finite _ _) |>.mpr ⟨_, hmem⟩)

end Erdos1160

/-- info: 'Erdos1160.gWith_order2100_nonsolvable_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order2100_nonsolvable_eq_one
