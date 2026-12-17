module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
import all Erdos1160.OrderFiftySix
import Erdos1160.BinaryFrattiniOddActions

/-!
# Groups of order fifty-six without normal Sylow seven

An automorphism of order seven forces the Frattini quotient of an order-eight
kernel to have rank three. Its nontrivial actions form one semidirect product
class.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory SemidirectProduct

namespace Erdos1160

private theorem elementary_of_seven_dvd_mulAut_order_eight {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 8) (h7 : 7 ∣ Nat.card (MulAut P)) :
    Nonempty (P ≃* Multiplicative (Fin 3 → ZMod 2)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hPG : IsPGroup 2 P := IsPGroup.of_card (n := 3) hP
  have hQ := card_frattini_quotient_two_pow_rank hPG
  have hD := (frattini P).card_quotient_dvd_card
  rw [hQ, hP] at hD
  have hR : Group.rank P ≤ 3 :=
    (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hD
  have hGL := odd_prime_pow_dvd_glCard_of_dvd_mulAut hPG Nat.prime_seven (by decide)
    (t := 1) (by simpa only [pow_one] using h7)
  have hR3 : Group.rank P = 3 := by
    generalize Group.rank P = r at hR hGL ⊢
    interval_cases r <;> first | rfl | exact ((by decide +kernel : ¬ _ ∣ _) hGL).elim
  have hQ8 : Nat.card (P ⧸ frattini P) = 8 := by rw [hQ, hR3]; rfl
  have hF := (frattini P).card_mul_index
  rw [(frattini P).index_eq_card, hQ8, hP] at hF
  have hF0 : frattini P = ⊥ := (frattini P).eq_bot_of_card_eq (by omega)
  obtain ⟨e⟩ := frattini_binary_coordinates hPG
  have e' : (P ⧸ frattini P) ≃* Multiplicative (Fin 3 → ZMod 2) := by
    rw [← hR3]
    exact e
  exact ⟨QuotientGroup.quotientBot.symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hF0.symm).trans e')⟩

private theorem has_normal_seven_of_product {P : Type} [Group P] (G : FiniteGrp.{0})
    (e : G ≃* P × Multiplicative (ZMod 7)) : HasNormalPrime 7 G := by
  let C := Multiplicative (ZMod 7)
  let K := (⊥ : Subgroup P).prod (⊤ : Subgroup C)
  have hcard : Nat.card K = 7 := by
    rw [Nat.card_congr ((⊥ : Subgroup P).prodEquiv (⊤ : Subgroup C)).toEquiv,
      Nat.card_prod, Subgroup.card_bot, Subgroup.card_top, one_mul]
    simp [C]
  exact ⟨K.map e.symm.toMonoidHom, Subgroup.Normal.map inferInstance _ e.symm.surjective,
    (Subgroup.card_map_of_injective e.symm.injective).trans hcard⟩

private theorem order_fifty_six_normal_sylow_two_model :
    ∃ Y : FiniteGrp.{0}, ∀ (G : FiniteGrp.{0}), Nat.card G = 56 → HasNormalSylowTwo G →
      (∃ P : FiniteGrp.{0}, Nat.card P = 8 ∧ Nonempty (G ≃* P × Multiplicative (ZMod 7))) ∨
        Nonempty (G ≃* Y) := by
  classical
  let C := Multiplicative (ZMod 7)
  let E := Multiplicative (Fin 3 → ZMod 2)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hC : Nat.card C = 7 := by simp [C]
  have hE : Nat.card E = 8 := by simp [E]
  obtain ⟨ψ, hψ⟩ := exists_seven_action_representatives E hE
  let : Finite (E ⋊[ψ] C) := Finite.of_equiv (E × C) SemidirectProduct.equivProd.symm
  refine ⟨FiniteGrp.of (E ⋊[ψ] C), ?_⟩
  intro G hG hnormal
  obtain ⟨P, hn⟩ := hnormal
  have hP : Nat.card P = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 7) hG (by decide)).1
  obtain ⟨φ, ⟨e⟩⟩ := split_of_normal_sylow_two_order_fifty_six P hG hn
  by_cases hφ : φ = 1
  · subst φ
    exact Or.inl ⟨FiniteGrp.of P, hP, ⟨e.trans mulEquivProd⟩⟩
  · have hAut : 7 ∣ Nat.card (MulAut P) := by
      by_contra h
      exact hφ (prime_action_eq_one_of_not_dvd hC h φ)
    obtain ⟨u⟩ := elementary_of_seven_dvd_mulAut_order_eight hP hAut
    let φ' : C →* MulAut E := (MulAut.congr u).toMonoidHom.comp
      (φ.comp (MulEquiv.refl C).symm.toMonoidHom)
    let v : (P ⋊[φ] C) ≃* (E ⋊[φ'] C) := SemidirectProduct.congr' u (MulEquiv.refl C)
    obtain ⟨b, ⟨w⟩⟩ := hψ φ'
    cases b
    · exact Or.inl ⟨FiniteGrp.of E, hE, ⟨e.trans (v.trans (w.trans mulEquivProd))⟩⟩
    · exact Or.inr ⟨e.trans (v.trans w)⟩

/-- The normal Sylow two family outside the normal order-seven family contributes
at most one isomorphism class at order fifty-six. -/
theorem normal_sylow_two_non_normal_seven_fifty_six_classes_le_one :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalPrime 7 G) 56 ≤ 1 := by
  obtain ⟨Y, hY⟩ := order_fifty_six_normal_sylow_two_model
  have hsub : classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalPrime 7 G) 56 ⊆ {cls Y} := by
    rintro _ ⟨G, ⟨hG, h2, h7⟩, rfl⟩
    rcases hY G hG h2 with ⟨P, _, ⟨e⟩⟩ | h
    · exact (h7 (has_normal_seven_of_product G e)).elim
    · exact Set.mem_singleton_iff.mpr ((cls_eq_iff G Y).mpr h)
  change (classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalPrime 7 G) 56).ncard ≤ 1
  simpa only [Set.ncard_singleton] using Set.ncard_le_ncard hsub (Set.finite_singleton _)

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_non_normal_seven_fifty_six_classes_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_non_normal_seven_fifty_six_classes_le_one
