module

public import Erdos1160.WeightedCosetCount
public import Erdos1160.Order8640OrbitBudgets
import all Erdos1160.Order2520MoverGeneration
import Mathlib.Algebra.Group.Action.Option

/-! # The permutation models attached to the two larger maximal subgroups -/

@[expose] public section

open Subgroup Equiv MulAction Erdos1160.WeightedCosets
namespace Erdos1160.Order8640

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem avoids_five {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
    (P : Sylow 5 G) (hP : Nat.card P = 5) (H : Subgroup G) (hN : normalizer (P : Set G) ≤ H)
    (m : A ≃* H) (x : G ⧸ H) (hx : x ≠ ((1 : G) : G ⧸ H)) (K : Subgroup A)
    (hfix : ∀ a : K, (m (a : A) : G) • x = x) : ¬ 5 ∣ Nat.card K := by
  intro hd
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := K) 5 hd
  let z : H := m (u : A)
  have hz : orderOf z = 5 := (m.orderOf_eq _).trans ((Subgroup.orderOf_coe u).trans hu)
  have hZ : Nat.card (zpowers z) = 5^1 := (Nat.card_zpowers z).trans hz
  obtain ⟨S,hS⟩ := (IsPGroup.of_card hZ).exists_le_sylow
  let R := P.subtype (P.le_normalizer.trans hN)
  obtain ⟨a,ha⟩ := exists_smul_eq H S R
  let t : H := MulAut.conj a z
  have htR : t ∈ R := ha ▸ (show t ∈ a • S from ⟨z,hS (mem_zpowers z),rfl⟩)
  have ht : (t : G) ∈ P := htR
  have htg : orderOf (t : G) = 5 :=
    (Subgroup.orderOf_coe t).trans (((MulAut.conj a).orderOf_eq z).trans hz)
  have hzp : zpowers (t : G) = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr ht)
    (by rw [hP,Nat.card_zpowers,htg])
  have hf : (t : G) • ((a : G) • x) = (a : G) • x := by
    change ((a : G) * (z : G) * (a : G)⁻¹) • ((a : G) • x) = _
    rw [mul_smul,inv_smul_smul,mul_smul,hfix u]
  have he := (Order2520.coset_fixed_by_normalized_sylow P H hN _ hzp _).mp hf
  apply hx
  apply MulAction.injective (a : G)
  exact he.trans (by
    change (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk ((a : G)*1)
    exact QuotientGroup.eq.mpr (by simp))

theorem pointed_model {G A : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group A] [Finite A]
    (P : Sylow 5 G) (hP : Nat.card P = 5) (H : Subgroup G) (hH : H ≠ ⊤) (hN : normalizer (P : Set G) ≤ H)
    (m : A ≃* H) {d r : ℕ} (hi : H.index = d) (hd : 5*r+1 = d)
    (I : ℕ → Type) (row : ((j : ℕ) × I j) → Subgroup A)
    (marks : ∀ K : Subgroup A, ¬ 5 ∣ Nat.card K → K.index ≤ 5*r →
      ∃ (i : (j : ℕ) × I j) (g : A), row i = K.map (MulAut.conj g).toMonoidHom ∧ K.index = 5*(i.1+1)) :
    ∃ (w : Word I r) (F : G →* Perm (Fin d)), Function.Injective F ∧
      H.map F = actionRange A (Option (Space row (decode r w))) d := by
  classical
  let X := G ⧸ H
  let x : X := QuotientGroup.mk 1
  let Y := {y : X // y ≠ x}
  let ρ := toPermHom G X
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hH (top_le_iff.mp (he ▸ H.normalCore_le)))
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
  have hX : Nat.card X = d := H.index_eq_card.symm.trans hi
  have hY : Nat.card Y = 5*r := by
    have hh := Nat.card_congr (Equiv.optionSubtypeNe x)
    change Nat.card (Option Y) = Nat.card X at hh
    rw [Finite.card_option,hX] at hh; omega
  obtain ⟨w,e,he⟩ := action_models row (by decide : 0 < 5) hY (fun y => by
    let K := stabilizer A y
    have h5 := avoids_five P hP H hN m y.val y.property K (fun a => congrArg Subtype.val a.property)
    have hle : K.index ≤ 5*r := by
      rw [show K.index = _ from index_stabilizer A y, ← hY]
      exact Set.ncard_le_card _
    obtain ⟨i,g,hr,hi⟩ := marks K h5 hle
    refine ⟨i,g,?_,?_⟩
    · rw [stabilizer_smul_eq_stabilizer_map_conj]; exact hr
    · rw [hr, index_eq_card_div, card_map_of_injective (MulAut.conj g).injective]; exact K.index_eq_card_div.symm.trans hi)
  let f := e.optionCongr.trans (Equiv.optionSubtypeNe x)
  have hf (a : A) (y) : f (a • y) = ρ (m a : G) (f y) := by
    cases y with
    | none => exact (hbase a).symm
    | some y => exact congrArg Subtype.val (he a y)
  exact ⟨w,transport_range H m d hX ρ hρ f hf⟩

end Erdos1160.Order8640
