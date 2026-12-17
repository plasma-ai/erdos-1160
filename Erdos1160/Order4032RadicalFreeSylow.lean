module

public import Erdos1160.Order2016RadicalQuotient
import all Erdos1160.Order2016RadicalQuotient
import all Erdos1160.OrderFourHundredThirtyTwoSylow
import Erdos1160.OrderOneHundredSixtyEightNormalizer
import Erdos1160.SylowSevenEvenAction

/-!
# The Sylow seven action of a radical-free order-4032 group
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

local instance order4032RadicalFreePrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem order4032_four_dvd_sylow_seven_centralizer {G : Type*} [Group G] [Finite G]
    (P : Sylow 7 G) (hP : Nat.card P = 7)
    (hN : Nat.card (Subgroup.normalizer (P : Set G)) = 112) :
    4 ∣ Nat.card (Subgroup.centralizer (P : Set G)) := by
  let C := Subgroup.centralizer (P : Set G)
  let a := (P : Subgroup G).normalizerMonoidHom
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : Finite (MulAut P) := Finite.of_injective
    (fun f : MulAut P => (f : P → P)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut P) = 6 := by rw [IsCyclic.card_mulAut, hP]; decide
  have hr₆ : Nat.card a.range ∣ 6 := hAut ▸ a.range.card_subgroup_dvd_card
  have hker : Nat.card a.ker = Nat.card C := by
    rw [Subgroup.normalizerMonoidHom_ker]
    exact Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (P : Set G))).toEquiv
  have hprod : Nat.card C * Nat.card a.range = 112 := by
    rw [← hker]
    exact (Subgroup.card_ker_mul_card_range a).trans hN
  have hr₁₁₂ : Nat.card a.range ∣ 112 := ⟨Nat.card C, by simpa only [mul_comm] using hprod.symm⟩
  have hr₂ : Nat.card a.range ∣ 2 := Nat.dvd_gcd hr₁₁₂ hr₆
  change 4 ∣ Nat.card C
  rcases (Nat.dvd_prime Nat.prime_two).mp hr₂ with hr | hr <;> rw [hr] at hprod <;> omega

private theorem no_faithful_order4032_action_degree_thirty_six {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 4032) (hP : ∀ P : Sylow 7 G, Nat.card P = 7)
    (hdeg : Nat.card (Sylow 7 G) = 36)
    (hf : Function.Injective (MulAction.toPermHom G (Sylow 7 G))) : False := by
  classical
  let : Fintype (Sylow 7 G) := Fintype.ofFinite _
  let s := Perm.sign.comp (MulAction.toPermHom G (Sylow 7 G))
  let L := s.ker
  apply no_faithful_sylow_seven_action_degree_thirty_six_of_even_centralizers hP hdeg hf L
  · intro P
    let C := Subgroup.centralizer (P : Set G)
    let d := s.comp C.subtype
    have hN : Nat.card (Subgroup.normalizer (P : Set G)) = 112 := by
      have h := (Subgroup.normalizer (P : Set G)).card_mul_index
      rw [← P.card_eq_index_normalizer, hdeg, hG] at h
      omega
    have hC : 4 ∣ Nat.card C := order4032_four_dvd_sylow_seven_centralizer P (hP P) hN
    have hUnits : Nat.card ℤˣ = 2 := Nat.card_eq_fintype_card.trans Fintype.card_units_int
    have hdR : Nat.card d.range ∣ 2 := hUnits ▸ d.range.card_subgroup_dvd_card
    have hdK : d.ker = (C ⊓ L : Subgroup G).subgroupOf C := by
      ext x
      exact ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩
    have hprod := Subgroup.card_ker_mul_card_range d
    rw [hdK, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv] at hprod
    change 2 ∣ Nat.card (C ⊓ L : Subgroup G)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdR with hr | hr <;> rw [hr] at hprod <;> omega
  · intro t
    exact MonoidHom.mem_ker.mp t.property

/-- The degree of the faithful Sylow action of every radical-free group of order 4032 is at least 64. -/
theorem order4032_radical_free_sylow_seven_ge (G : FiniteGrp.{0}) (hG : Nat.card G = 4032)
    (hR : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥) :
    64 ≤ Nat.card (Sylow 7 G) := by
  classical
  let f := MulAction.toPermHom G (Sylow 7 G)
  let P : Sylow 7 G := default
  have hP (Q : Sylow 7 G) : Nat.card Q = 7 ∧ Q.index = 576 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 576) hG (by decide)
  have hF (hc : 1 < Nat.card (Sylow 7 G)) : Function.Injective f := by
    have hnd : ¬ 7 ∣ Nat.card f.ker := sylow_order_not_dvd_card_action_kernel (a := 1) (fun Q => (hP Q).1) hc
    have hKG : Nat.card f.ker ∣ 4032 := hG ▸ f.ker.card_subgroup_dvd_card
    have hKd : Nat.card f.ker ∣ 2 ^ 6 * 3 ^ 2 :=
      (Nat.prime_seven.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_right hKG
    exact (MonoidHom.ker_eq_bot_iff f).mp (hR f.ker inferInstance (isSolvable_of_card_dvd_two_prime_powers hKd))
  have test : ∀ n ∈ (576 : ℕ).divisors, n ≡ 1 [MOD 7] → n = 1 ∨ n = 8 ∨ n = 36 ∨ 64 ≤ n := by decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨(hP P).2 ▸ P.card_dvd_index, by decide⟩) (card_sylow_modEq_one 7 G) with h | h | h | h
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : P.toSubgroup.Normal := P.normal_of_subsingleton
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hc := (hP P).1
    rw [hR P.toSubgroup inferInstance inferInstance, card_bot] at hc
    contradiction
  · let e : Sylow 7 G ≃ Fin 8 := (Finite.equivFin _).trans (finCongr h)
    let u := e.permCongrHom.toMonoidHom.comp f
    have hu := e.permCongrHom.injective.comp (hF (by rw [h]; decide))
    let N := normalizer (P : Set G)
    have hn : Nat.card N ≤ 42 := calc
      _ = Nat.card (N.map u) := (card_map_of_injective hu).symm
      _ ≤ _ := card_le_of_le (Subgroup.le_normalizer_map u)
      _ ≤ 42 := card_normalizer_order_seven_perm_eight_le _ ((card_map_of_injective hu).trans (hP P).1)
    have hh := N.card_mul_index
    rw [← P.card_eq_index_normalizer, h, hG] at hh
    omega
  · exact (no_faithful_order4032_action_degree_thirty_six hG (fun Q => (hP Q).1) h (hF (by rw [h]; decide))).elim
  · exact h

end Erdos1160
