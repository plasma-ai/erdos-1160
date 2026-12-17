module

public import Erdos1160.Order8640FreeOrbitRows
public import Erdos1160.Order8640SharedDegree
public import Erdos1160.WeightedCosetCount

@[expose] public section

open Subgroup Equiv MulAction Erdos1160.WeightedCosets
namespace Erdos1160.Order8640

theorem forty_small_model {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
    (H : Subgroup G) (hH : Nat.card H = 40) (m : A ≃* H) (ρ : G →* Perm (Fin 27)) (hρ : Function.Injective ρ) :
    ∃ (w : Word (Rows40.Mark A) 27) (F : G →* Perm (Fin 27)), Function.Injective F ∧
      H.map F = actionRange A (Space (Rows40.row A) (decode 27 w)) 27 := by
  let X := Fin 27
  let f := ρ.comp (H.subtype.comp m.toMonoidHom)
  let _ : MulAction A X := MulAction.compHom X f
  have hA := (Nat.card_congr m.toEquiv).trans hH
  obtain ⟨w,e,he⟩ := action_models (Rows40.row A) (by decide : 0 < 1)
    (by rw [Nat.card_fin] : Nat.card (Fin 27) = 1*27) (fun x => by
      let K := stabilizer A x
      obtain ⟨i,g,hr,hi⟩ := Rows40.covers A hA K
      refine ⟨i,g,?_,?_⟩
      · rw [stabilizer_smul_eq_stabilizer_map_conj]; exact hr
      · rw [hr,index_eq_card_div,card_map_of_injective (MulAut.conj g).injective,one_mul]
        exact K.index_eq_card_div.symm.trans hi)
  exact ⟨w,transport_range H m 27 (Nat.card_fin _) ρ hρ e he⟩

theorem forty_free_model {G A : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group A] [Finite A]
    (H : Subgroup G) (hH : Nat.card H = 40) (m : A ≃* H)
    (K : Subgroup G) (hK : K ≠ ⊤) (hi : K.index = 45) (hc : Nat.card K = 192) :
    ∃ (w : Word (Rows40.FreeMark A) 9) (F : G →* Perm (Fin 45)), Function.Injective F ∧
      H.map F = actionRange A (Space (Rows40.freeRow A) (decode 9 w)) 45 := by
  let X := G ⧸ K
  let ρ := toPermHom G X
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore).resolve_right
    (fun he => hK (top_le_iff.mp (he ▸ K.normalCore_le)))
  have hρ : Function.Injective ρ := (MonoidHom.ker_eq_bot_iff ρ).mp (K.normalCore_eq_ker.symm.trans hcore)
  let φ := H.subtype.comp m.toMonoidHom
  let _ : MulAction A X := MulAction.compHom X φ
  have hX : Nat.card X = 45 := K.index_eq_card.symm.trans hi
  have hA := (Nat.card_congr m.toEquiv).trans hH
  obtain ⟨w,e,he⟩ := action_models (Rows40.freeRow A) (by decide : 0 < 5) (n := 9)
    hX (fun x => by
      let S := stabilizer A x
      let T := stabilizer G x
      let ψ : S →* T :=
        { toFun := fun a => ⟨φ a,a.property⟩
          map_one' := Subtype.ext φ.map_one
          map_mul' := fun a b => Subtype.ext (φ.map_mul _ _) }
      have hψ : Function.Injective ψ := fun a b hh => Subtype.ext
        (m.injective (Subtype.ext (congrArg (fun t : T => (t : G)) hh)))
      have hprod := Nat.card_congr (orbitProdStabilizerEquivGroup G x)
      have horb : orbit G x = Set.univ := Set.eq_univ_of_forall (fun y => exists_smul_eq G x y)
      rw [Nat.card_prod,horb,Nat.card_coe_set_eq,Set.ncard_univ,hX] at hprod
      have hG := K.card_mul_index
      rw [hc,hi] at hG
      have hT : Nat.card T = 192 := by change Nat.card (stabilizer G x) = 192; omega
      have h5 : ¬ 5 ∣ Nat.card S := fun h => (by decide : ¬ 5 ∣ 192) (hT ▸ h.trans (card_dvd_of_injective ψ hψ))
      obtain ⟨i,g,hr,hd⟩ := Rows40.free_covers A hA S h5
      refine ⟨i,g,?_,?_⟩
      · rw [stabilizer_smul_eq_stabilizer_map_conj]; exact hr
      · rw [hr,index_eq_card_div,card_map_of_injective (MulAut.conj g).injective]
        exact S.index_eq_card_div.symm.trans hd)
  exact ⟨w,transport_range H m 45 hX ρ hρ e he⟩

end Erdos1160.Order8640
