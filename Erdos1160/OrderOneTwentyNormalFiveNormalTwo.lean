module

public import Erdos1160.NormalPrime
import all Erdos1160.OrderTwentyFourNormalTwoActions
import Erdos1160.EightAutomorphismOrder
import Erdos1160.OrderEightAutomorphismCount
import Erdos1160.OrderEightPrimeActions
import Erdos1160.SylowCore
import Erdos1160.TrivialThreeAction

/-!
# Order-24 complements with normal Sylow two and nonnormal Sylow three

Only two parents of order eight admit a nontrivial action of order three.
Each resulting group has at most two actions on the cyclic group of order five.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Finset

namespace Erdos1160

private theorem normal_closure_of_sylow_three_index_le_two {H : Type} [Group H] [Finite H]
    [Fact (Nat.Prime 3)] (hH : Nat.card H = 24) (hn : ¬ HasNormalThree (FiniteGrp.of H))
    (A : Sylow 3 H) (hA : Nat.card A = 3) :
    (Subgroup.normalClosure (A : Set H)).index ≤ 2 := by
  change ¬ ∃ N : Subgroup H, N.Normal ∧ Nat.card N = 3 at hn
  let N := Subgroup.normalClosure (A : Set H)
  let : N.Normal := Subgroup.normalClosure_normal
  have hAN : (A : Subgroup H) ≤ N := Subgroup.subset_normalClosure
  have h3 : 3 ∣ Nat.card N := hA ▸ Subgroup.card_dvd_of_le hAN
  have hd : Nat.card N ∣ 24 := hH ▸ N.card_subgroup_dvd_card
  have hcases : ∀ n : Fin 25, 3 ∣ n.val → n.val ∣ 24 →
      n.val = 3 ∨ n.val = 6 ∨ 12 ≤ n.val := by decide +kernel
  have hbound := Nat.le_of_dvd (by decide : 0 < 24) hd
  have hN : 12 ≤ Nat.card N := by
    rcases hcases ⟨Nat.card N, by omega⟩ h3 hd with h | h | h
    · exact (hn ⟨N, inferInstance, h⟩).elim
    · let B : Sylow 3 N := default
      obtain ⟨hB, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul B
        (a := 1) (k := 2) h (by decide)
      let : (B : Subgroup N).Characteristic :=
        B.characteristic_of_normal (Subgroup.normal_of_index_eq_two hi)
      exact (hn ⟨(B : Subgroup N).map N.subtype, inferInstance,
        (Subgroup.card_map_of_injective N.subtype_injective).trans hB⟩).elim
    · exact h
  have hc := N.card_mul_index
  rw [hH] at hc
  change N.index ≤ 2
  by_contra! hi
  have hmul := Nat.mul_le_mul hN hi
  omega

/-- When a group of order 24 has nonnormal Sylow three, its actions on
the cyclic group of order five factor through a quotient of order at most two. -/
theorem card_actions_of_order_twenty_four_on_five_le_two (H : Type) [Group H] [Finite H]
    (hH : Nat.card H = 24) (hn : ¬ HasNormalThree (FiniteGrp.of H)) :
    Nat.card (H →* MulAut (CyclicPrime 5)) ≤ 2 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hAut : Nat.card (MulAut (CyclicPrime 5)) = 4 := by
    rw [IsCyclic.card_mulAut, show Nat.card (CyclicPrime 5) = 5 by simp [CyclicPrime],
      Nat.totient_prime Nat.prime_five]
  let A : Sylow 3 H := default
  have hA : Nat.card A = 3 := by
    simpa only [pow_one] using (sylow_card_index_of_card_eq_prime_pow_mul A
      (a := 1) (k := 8) hH (by decide)).1
  let N := Subgroup.normalClosure (A : Set H)
  have hi : N.index ≤ 2 := normal_closure_of_sylow_three_index_le_two hH hn A hA
  have hkill (φ : H →* MulAut (CyclicPrime 5)) : N ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    let a : A := ⟨x, hx⟩
    have hdA : orderOf (φ x) ∣ 3 := hA ▸
      (orderOf_map_dvd (φ.comp (A : Subgroup H).subtype) a).trans (orderOf_dvd_natCard a)
    have hdAut : orderOf (φ x) ∣ 4 := hAut ▸ orderOf_dvd_natCard (φ x)
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 3 4) hdA hdAut))
  let lift (φ : H →* MulAut (CyclicPrime 5)) := QuotientGroup.lift N φ (hkill φ)
  have hinj : Function.Injective lift := by
    intro f h he
    apply MonoidHom.ext
    intro x
    exact DFunLike.congr_fun he ((QuotientGroup.mk' N) x)
  let : Finite (MulAut (CyclicPrime 5)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 5) => (e : CyclicPrime 5 → CyclicPrime 5)) DFunLike.coe_injective
  let : Finite ((H ⧸ N) →* MulAut (CyclicPrime 5)) := Finite.of_injective
    (fun f : (H ⧸ N) →* MulAut (CyclicPrime 5) => (f : (H ⧸ N) → MulAut (CyclicPrime 5)))
    DFunLike.coe_injective
  calc
    _ ≤ Nat.card ((H ⧸ N) →* MulAut (CyclicPrime 5)) := Nat.card_le_card_of_injective lift hinj
    _ ≤ Nat.card (H ⧸ N) := card_actions_on_prime_le 5 (H ⧸ N)
    _ = N.index := N.index_eq_card.symm
    _ ≤ 2 := hi

private theorem order_eight_parent_supports_nontrivial_three_action [Fact (Nat.Prime 3)]
    (i : Fin 5) (φ : CyclicPrime 3 →* MulAut (OrderEightParent i)) (hn : φ ≠ 1) :
    i = 2 ∨ i = 4 := by
  have hThree : Nat.card (CyclicPrime 3) = 3 := by simp [CyclicPrime]
  have hexclude {P Q : Type} [Group P] [Group Q] (e : P ≃* Q)
      (hQ : ¬ 3 ∣ Nat.card (MulAut Q)) (f : CyclicPrime 3 →* MulAut P) : f = 1 := by
    apply prime_action_eq_one_of_not_dvd hThree _ f
    rwa [Nat.card_congr (MulAut.congr e).toEquiv]
  fin_cases i
  · exact (hn (hexclude orderEightParentCyclic three_not_dvd_card_mulAut_cyclic_eight φ)).elim
  · exact (hn (hexclude orderEightParentCyclicProduct
      three_not_dvd_card_mulAut_cyclic_four_times_two φ)).elim
  · exact Or.inl rfl
  · exact (hn (hexclude orderEightParentDihedral three_not_dvd_card_mulAut_dihedral_four φ)).elim
  · exact Or.inr rfl

/-- Four models cover all cyclic-five extensions by groups of order 24
with normal Sylow two and nonnormal Sylow three. -/
theorem exists_models_order_twenty_four_normal_eight_nonnormal_three_actions_on_five :
    ∃ (M : Type) (_ : Finite M) (model : M → FiniteGrp.{0}), Nat.card M ≤ 4 ∧
      ∀ (H : Type) [Group H] [Finite H], Nat.card H = 24 →
        (∃ P : Subgroup H, P.Normal ∧ Nat.card P = 8) →
        ¬ HasNormalThree (FiniteGrp.of H) →
        ∀ φ : H →* MulAut (CyclicPrime 5),
          ∃ i, Nonempty ((CyclicPrime 5 ⋊[φ] H) ≃* model i) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hThree : Nat.card (CyclicPrime 3) = 3 := by simp [CyclicPrime]
  have hEight (i : Fin 5) : Nat.card (OrderEightParent i) = 8 := by
    change Nat.card (Fin 8) = 8
    simp
  choose β hβ using fun i : Fin 5 => exists_prime_action_representatives (p := 3)
    hThree (nine_not_dvd_card_mulAut_order_eight (hEight i))
  let Src (i : Fin 5) := OrderEightParent i ⋊[β i] CyclicPrime 3
  let (i : Fin 5) : Finite (Src i) :=
    Finite.of_equiv (OrderEightParent i × CyclicPrime 3) SemidirectProduct.equivProd.symm
  let J := {i : Fin 5 // i = 2 ∨ i = 4}
  let I := {i : J // ¬ HasNormalThree (FiniteGrp.of (Src i.val))}
  let : Fintype I := Fintype.ofFinite I
  let F (i : I) := Src i.val.val →* MulAut (CyclicPrime 5)
  let : Finite (MulAut (CyclicPrime 5)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 5) => (e : CyclicPrime 5 → CyclicPrime 5)) DFunLike.coe_injective
  let (i : I) : Finite (F i) := Finite.of_injective
    (fun f : F i => ((f : Src i.val.val →* MulAut (CyclicPrime 5)) :
      Src i.val.val → MulAut (CyclicPrime 5))) DFunLike.coe_injective
  let (i : I) (φ : F i) : Finite (CyclicPrime 5 ⋊[φ] Src i.val.val) :=
    Finite.of_equiv (CyclicPrime 5 × Src i.val.val) SemidirectProduct.equivProd.symm
  let M := Sigma F
  let model (m : M) := FiniteGrp.of (CyclicPrime 5 ⋊[m.2] Src m.1.val.val)
  have hSrc (i : Fin 5) : Nat.card (Src i) = 24 := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hEight, hThree]
  refine ⟨M, inferInstance, model, ?_, ?_⟩
  · have hI : Nat.card I ≤ 2 :=
      (Nat.card_le_card_of_injective (fun i : I => i.val) Subtype.val_injective).trans_eq
        (show Nat.card J = 2 by rw [Nat.card_eq_fintype_card]; decide +kernel)
    calc
      Nat.card M = ∑ i : I, Nat.card (F i) := Nat.card_sigma
      _ ≤ ∑ _i : I, 2 := Finset.sum_le_sum fun i _ =>
        card_actions_of_order_twenty_four_on_five_le_two _ (hSrc _) i.property
      _ = Nat.card I * 2 := by simp [Nat.card_eq_fintype_card]
      _ ≤ 4 := Nat.mul_le_mul_right 2 hI
  intro H _ _ hH hP hn φ
  obtain ⟨P, hPnormal, hPcard⟩ := hP
  let : P.Normal := hPnormal
  obtain ⟨i, ψ, ⟨e₁⟩⟩ := order_twenty_four_normal_eight_split H hH P hPcard
  have hi := order_eight_parent_supports_nontrivial_three_action i ψ
    (three_action_ne_one_of_not_hasNormalThree (G := FiniteGrp.of H) ψ e₁ hn)
  obtain ⟨b, ⟨e₂⟩⟩ := hβ i ψ
  cases b
  · exact (hn (hasNormalThree_of_trivial_three_action (G := FiniteGrp.of H) (e₁.trans e₂))).elim
  · let eH : H ≃* Src i := e₁.trans e₂
    have hSrcn : ¬ HasNormalThree (FiniteGrp.of (Src i)) := by
      rintro ⟨N, hN, hNc⟩
      exact hn ⟨N.map eH.symm.toMonoidHom, hN.map _ eH.symm.surjective,
        (Subgroup.card_map_of_injective eH.symm.injective).trans hNc⟩
    let j : I := ⟨⟨i, hi⟩, hSrcn⟩
    let φ' : F j := (MulAut.congr (MulEquiv.refl (CyclicPrime 5))).toMonoidHom.comp
      (φ.comp eH.symm.toMonoidHom)
    exact ⟨⟨j, φ'⟩, ⟨SemidirectProduct.congr' (MulEquiv.refl _) eH⟩⟩

end Erdos1160

/-- info: 'Erdos1160.card_actions_of_order_twenty_four_on_five_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_actions_of_order_twenty_four_on_five_le_two

/-- info: 'Erdos1160.exists_models_order_twenty_four_normal_eight_nonnormal_three_actions_on_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_models_order_twenty_four_normal_eight_nonnormal_three_actions_on_five
