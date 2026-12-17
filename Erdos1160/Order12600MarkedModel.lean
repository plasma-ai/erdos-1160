module

public import Erdos1160.Order12600StabilizerRows
public import Erdos1160.WeightedCosetCount
import Mathlib.Algebra.Group.Action.Option

/-! # The marked permutation range of an order-300 point stabilizer -/

@[expose] public section

open Subgroup Equiv MulAction Erdos1160.WeightedCosets
namespace Erdos1160.Order12600

private theorem base_only {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (H : Subgroup G) (hm : IsCoatom H) (m : A ≃* H) (y : G ⧸ H)
    (hy : ∀ a : A, (m a : G) • y = y) : y = ((1 : G) : G ⧸ H) := by
  have hH : Nat.card H = 300 := (Nat.card_congr m.toEquiv).symm.trans card_A
  have hnorm : normalizer (H : Set G) = H := by
    by_contra hn
    have ht := hm.2 _ (lt_of_le_of_ne H.le_normalizer (Ne.symm hn))
    let : H.Normal := normalizer_eq_top_iff.mp ht
    have hb := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H).resolve_right hm.1
    rw [hb,card_bot] at hH
    omega
  induction y using Quotient.inductionOn' with
  | _ g =>
    have hg : g ∈ normalizer (H : Set G) := Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer.mp (by
      intro u
      obtain ⟨a,rfl⟩ := m.surjective u
      exact hy a)
    rw [hnorm] at hg
    exact QuotientGroup.eq.mpr (by simpa using hg)

theorem marked_model {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (H : Subgroup G) (hm : IsCoatom H) (m : A ≃* H) (hi : H.index = 42) :
    ∃ (w : Word Mark 41) (F : G →* Perm (Fin 42)), Function.Injective F ∧
      H.map F = actionRange A (Option (Space row (decode 41 w))) 42 := by
  classical
  let X := G ⧸ H
  let x : X := QuotientGroup.mk 1
  let Y := {y : X // y ≠ x}
  let ρ := toPermHom G X
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hm.1 (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hρ : Function.Injective ρ := (MonoidHom.ker_eq_bot_iff ρ).mp (H.normalCore_eq_ker.symm.trans hcore)
  have hbase (a : A) : (m a : G) • x = x := by
    change QuotientGroup.mk ((m a : G)*1) = (QuotientGroup.mk 1 : X)
    exact QuotientGroup.eq.mpr (by simp)
  let act (a : A) (y : Y) : Y := ⟨(m a : G) • y.val, fun h =>
    y.property ((MulAction.injective (m a : G)) (h.trans (hbase a).symm))⟩
  let _ : MulAction A Y :=
    { smul := act
      one_smul := fun y => Subtype.ext (by change (m 1 : G) • y.val = y.val; simp)
      mul_smul := fun a b y => Subtype.ext (by
        change (m (a*b) : G) • y.val = (m a : G) • (m b : G) • y.val
        simp [mul_smul]) }
  have hX : Nat.card X = 42 := H.index_eq_card.symm.trans hi
  have hY : Nat.card Y = 1*41 := by
    have hh := Nat.card_congr (Equiv.optionSubtypeNe x)
    change Nat.card (Option Y) = Nat.card X at hh
    rw [Finite.card_option,hX] at hh; omega
  obtain ⟨w,e,he⟩ := action_models row (by decide : 0 < 1) hY (fun y => by
    let K := stabilizer A y
    have hk : K ≠ ⊤ := by
      intro ht
      apply y.property
      apply base_only H hm m y.val
      intro a
      have ha : a ∈ K := ht ▸ mem_top a
      exact congrArg Subtype.val (show a • y = y from ha)
    have hle : K.index ≤ 41 := by
      rw [show K.index = _ from index_stabilizer A y, ← show Nat.card Y = 41 from hY]
      exact Set.ncard_le_card _
    obtain ⟨i,hr,hd⟩ := covers K hk hle
    exact ⟨i,1,by simpa using hr,by rw [hr,hd,one_mul]⟩)
  let f := e.optionCongr.trans (Equiv.optionSubtypeNe x)
  have hf (a : A) (y) : f (a • y) = ρ (m a : G) (f y) := by
    cases y with
    | none => exact (hbase a).symm
    | some y => exact congrArg Subtype.val (he a y)
  exact ⟨w,transport_range H m 42 hX ρ hρ f hf⟩

end Erdos1160.Order12600
