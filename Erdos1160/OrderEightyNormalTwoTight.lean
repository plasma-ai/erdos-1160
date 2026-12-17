module

public import Erdos1160.OrderEighty
import Erdos1160.BinaryFrattiniOddActions
import Erdos1160.OrderFortyEightNormalThree
import all Erdos1160.OddPartThreeSplitCount

/-!
# A sharp normal Sylow two count at order eighty

An automorphism of order five forces the Frattini quotient of the Sylow two
subgroup to have rank four. The Sylow two subgroup is then elementary abelian.
Its nontrivial actions form one semidirect product class.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory SemidirectProduct

namespace Erdos1160

private theorem elementary_of_five_dvd_mulAut_order_sixteen {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 16) (h5 : 5 ∣ Nat.card (MulAut P)) :
    Nonempty (P ≃* Multiplicative (Fin 4 → ZMod 2)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hPG : IsPGroup 2 P := IsPGroup.of_card (n := 4) hP
  have hQ := card_frattini_quotient_two_pow_rank hPG
  have hD := (frattini P).card_quotient_dvd_card
  rw [hQ, hP] at hD
  have hR : Group.rank P ≤ 4 :=
    (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hD
  have hGL := odd_prime_pow_dvd_glCard_of_dvd_mulAut hPG Nat.prime_five (by decide)
    (t := 1) (by simpa only [pow_one] using h5)
  have hR4 : Group.rank P = 4 := by
    generalize Group.rank P = r at hR hGL ⊢
    interval_cases r <;> first | rfl | exact ((by decide +kernel : ¬ _ ∣ _) hGL).elim
  have hQ16 : Nat.card (P ⧸ frattini P) = 16 := by rw [hQ, hR4]; rfl
  have hF := (frattini P).card_mul_index
  rw [(frattini P).index_eq_card, hQ16, hP] at hF
  have hF0 : frattini P = ⊥ := (frattini P).eq_bot_of_card_eq (by omega)
  obtain ⟨e⟩ := frattini_binary_coordinates hPG
  have e' : (P ⧸ frattini P) ≃* Multiplicative (Fin 4 → ZMod 2) := by
    rw [← hR4]
    exact e
  exact ⟨QuotientGroup.quotientBot.symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hF0.symm).trans e')⟩

private theorem has_normal_five_of_product {P : Type} [Group P] (G : FiniteGrp.{0})
    (e : G ≃* P × Multiplicative (ZMod 5)) : HasNormalPrime 5 G := by
  let C := Multiplicative (ZMod 5)
  let K := (⊥ : Subgroup P).prod (⊤ : Subgroup C)
  have hcard : Nat.card K = 5 := by
    rw [Nat.card_congr ((⊥ : Subgroup P).prodEquiv (⊤ : Subgroup C)).toEquiv,
      Nat.card_prod, Subgroup.card_bot, Subgroup.card_top, one_mul]
    simp [C]
  exact ⟨K.map e.symm.toMonoidHom, Subgroup.Normal.map inferInstance _ e.symm.surjective,
    (Subgroup.card_map_of_injective e.symm.injective).trans hcard⟩

private theorem order_eighty_normal_sylow_two_model :
    ∃ Y : FiniteGrp.{0}, ∀ (G : FiniteGrp.{0}), Nat.card G = 80 → HasNormalSylowTwo G →
      (∃ P : FiniteGrp.{0}, Nat.card P = 16 ∧ Nonempty (G ≃* P × Multiplicative (ZMod 5))) ∨
        Nonempty (G ≃* Y) := by
  classical
  let C := Multiplicative (ZMod 5)
  let E := Multiplicative (Fin 4 → ZMod 2)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hC : Nat.card C = 5 := by simp [C]
  have hE : Nat.card E = 16 := by simp [E]
  obtain ⟨ψ, hψ⟩ := exists_five_action_representatives E hE
  let : Finite (E ⋊[ψ] C) := Finite.of_equiv (E × C) SemidirectProduct.equivProd.symm
  refine ⟨FiniteGrp.of (E ⋊[ψ] C), ?_⟩
  intro G hG hnormal
  obtain ⟨P, hn⟩ := hnormal
  have hP : Nat.card P = 16 ∧ P.index = 5 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 5) hG (by decide)
  obtain ⟨φ, ⟨e⟩⟩ := split_of_normal_sylow_two_prime (p := 5) (a := 4) P (by decide) hP hn
  by_cases hφ : φ = 1
  · subst φ
    exact Or.inl ⟨FiniteGrp.of P, hP.1, ⟨e.trans mulEquivProd⟩⟩
  · have hAut : 5 ∣ Nat.card (MulAut P) := by
      by_contra h
      exact hφ (prime_action_eq_one_of_not_dvd hC h φ)
    obtain ⟨u⟩ := elementary_of_five_dvd_mulAut_order_sixteen hP.1 hAut
    let φ' : C →* MulAut E := (MulAut.congr u).toMonoidHom.comp
      (φ.comp (MulEquiv.refl C).symm.toMonoidHom)
    let v : (P ⋊[φ] C) ≃* (E ⋊[φ'] C) := SemidirectProduct.congr' u (MulEquiv.refl C)
    obtain ⟨b, ⟨w⟩⟩ := hψ φ'
    cases b
    · exact Or.inl ⟨FiniteGrp.of E, hE, ⟨e.trans (v.trans (w.trans mulEquivProd))⟩⟩
    · exact Or.inr ⟨e.trans (v.trans w)⟩

/-- The normal Sylow two family outside the normal order-five family contributes
at most one isomorphism class at order eighty. -/
theorem normal_sylow_two_non_normal_five_eighty_classes_le_one :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalPrime 5 G) 80 ≤ 1 := by
  obtain ⟨Y, hY⟩ := order_eighty_normal_sylow_two_model
  have hsub : classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalPrime 5 G) 80 ⊆ {cls Y} := by
    rintro _ ⟨G, ⟨hG, h2, h5⟩, rfl⟩
    rcases hY G hG h2 with ⟨P, _, ⟨e⟩⟩ | h
    · exact (h5 (has_normal_five_of_product G e)).elim
    · exact Set.mem_singleton_iff.mpr ((cls_eq_iff G Y).mpr h)
  change (classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalPrime 5 G) 80).ncard ≤ 1
  simpa only [Set.ncard_singleton] using Set.ncard_le_ncard hsub (Set.finite_singleton _)

/-- At most fifteen isomorphism classes at order eighty have normal Sylow two. -/
theorem normal_sylow_two_eighty_classes_le_fifteen : gWith HasNormalSylowTwo 80 ≤ 15 := by
  classical
  obtain ⟨Y, hY⟩ := order_eighty_normal_sylow_two_model
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 16}
  let : Finite X := (classes_finite 16).to_subtype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hP (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  let C := Multiplicative (ZMod 5)
  let F (x : X) := cls (FiniteGrp.of (P x × C))
  have hsub : classesWith HasNormalSylowTwo 80 ⊆ Set.range F ∪ {cls Y} := by
    rintro _ ⟨G, ⟨hG, h2⟩, rfl⟩
    rcases hY G hG h2 with ⟨P₀, h0, ⟨e⟩⟩ | h
    · let x : X := ⟨cls P₀, P₀, h0, rfl⟩
      obtain ⟨u⟩ := (cls_eq_iff P₀ (P x)).mp (hP x).symm
      exact Or.inl ⟨x, (cls_eq_iff _ _).mpr ⟨(e.trans (u.prodCongr (MulEquiv.refl C))).symm⟩⟩
    · exact Or.inr (Set.mem_singleton_iff.mpr ((cls_eq_iff G Y).mpr h))
  have hX : Nat.card X = g 16 := by rw [Nat.card_coe_set_eq]; rfl
  have hF : (Set.range F).ncard ≤ 14 :=
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans
      (hX ▸ g_sixteen_le_fourteen)
  calc
    _ ≤ (Set.range F ∪ {cls Y}).ncard :=
      Set.ncard_le_ncard hsub ((Set.finite_range F).union (Set.finite_singleton _))
    _ ≤ (Set.range F).ncard + ({cls Y} : Set _).ncard := Set.ncard_union_le _ _
    _ ≤ 15 := by simpa only [Set.ncard_singleton] using Nat.add_le_add_right hF 1

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_non_normal_five_eighty_classes_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_non_normal_five_eighty_classes_le_one

/-- info: 'Erdos1160.normal_sylow_two_eighty_classes_le_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_eighty_classes_le_fifteen
