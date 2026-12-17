module

public import Erdos1160.CentralThreeOverAlternatingFive
import Erdos1160.SylowCore
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Transfer

/-!
# Splitting a central extension of the alternating group on five letters

The Sylow three subgroup of the extension is abelian. Transfer to this
subgroup is injective on the central kernel and kills the commutator subgroup.
The commutator subgroup maps onto the alternating quotient.
-/

@[expose] public section

open scoped IsMulCommutative

namespace Erdos1160

/-- An extension of the alternating group on five letters by a normal subgroup
of order three is the direct product. -/
theorem order_one_hundred_eighty_mulEquiv_cyclic_three_prod_alternating_five {G : Type*}
    [Group G] [Finite G] (hG : Nat.card G = 180) (K : Subgroup G) [K.Normal]
    (hK : Nat.card K = 3)
    (e : G ⧸ K ≃* alternatingGroup (Fin 5)) :
    Nonempty (G ≃* Multiplicative (ZMod 3) × alternatingGroup (Fin 5)) := by
  have hcenter := le_center_of_card_three_quotient_alternating_five hK e
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  obtain ⟨hP, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 20) hG (by decide)
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP
  let f : G →* P := MonoidHom.transfer (MonoidHom.id P)
  have hpow (z : G) (hz : z ∈ K) : (f z : G) = z ^ 20 := by
    have hkey (k : ℕ) (a : G) (_ : a⁻¹ * z ^ k * a ∈ P) : a⁻¹ * z ^ k * a = z ^ k :=
      ((show Commute a z from Subgroup.mem_center_iff.mp (hcenter hz) a).pow_right k).inv_mul_cancel
    change (MonoidHom.transfer (MonoidHom.id P) z : G) = z ^ 20
    rw [MonoidHom.transfer_eq_pow _ _ hkey]
    exact congrArg (z ^ ·) hindex
  let q : G →* alternatingGroup (Fin 5) := e.toMonoidHom.comp (QuotientGroup.mk' K)
  have hq : Function.Surjective q := e.surjective.comp (QuotientGroup.mk'_surjective K)
  let F := f.rangeRestrict.prod q
  have hF_inj : Function.Injective F := by
    apply (MonoidHom.ker_eq_bot_iff F).mp
    apply le_antisymm ?_ bot_le
    intro x hx
    have hxF : F x = 1 := MonoidHom.mem_ker.mp hx
    have hxq : q x = 1 := congrArg Prod.snd hxF
    have hxK : x ∈ K := (QuotientGroup.eq_one_iff x).mp (e.injective (by
      change q x = e 1
      rwa [map_one]))
    have hxf : (f x : G) = 1 :=
      congrArg (fun y : f.range × alternatingGroup (Fin 5) => ((y.1 : P) : G)) hxF
    have hx20 : x ^ 20 = 1 := (hpow x hxK).symm.trans hxf
    have hx3 : x ^ 3 = 1 := by
      have hp3 : (⟨x, hxK⟩ : K) ^ 3 = 1 := by simpa only [hK] using
        (pow_card_eq_one' (x := (⟨x, hxK⟩ : K)))
      exact congrArg K.subtype hp3
    have hdvd : orderOf x ∣ 1 := Nat.dvd_gcd
      (orderOf_dvd_of_pow_eq_one hx20) (orderOf_dvd_of_pow_eq_one hx3)
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd))
  have hqcomm : (commutator G).map q = ⊤ :=
    (map_commutator_of_surjective hq).trans (commutator_alternatingGroup_eq_top (by simp))
  have hqker : f.ker.map q = ⊤ := top_le_iff.mp (hqcomm ▸
    Subgroup.map_mono (f := q) (Abelianization.commutator_subset_ker f))
  have hF_surj : Function.Surjective F := by
    rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := f.rangeRestrict_surjective a
    have hb : (q x)⁻¹ * b ∈ f.ker.map q := by rw [hqker]; trivial
    obtain ⟨y, hy, hyq⟩ := Subgroup.mem_map.mp hb
    refine ⟨x * y, Prod.ext ?_ ?_⟩
    · change f.rangeRestrict (x * y) = a
      rw [map_mul, hx, show f.rangeRestrict y = 1 from Subtype.ext (MonoidHom.mem_ker.mp hy), mul_one]
    · change q (x * y) = b
      rw [map_mul, hyq, mul_inv_cancel_left]
  let μ := MulEquiv.ofBijective F ⟨hF_inj, hF_surj⟩
  have hA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
    decide
  have hprod := Nat.card_congr μ.toEquiv
  rw [hG, Nat.card_prod, hA5] at hprod
  have hFcard : Nat.card f.range = 3 := by omega
  have hC : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨μ.trans ((mulEquivOfPrimeCardEq hFcard hC).prodCongr (MulEquiv.refl _))⟩

/--
info: 'Erdos1160.order_one_hundred_eighty_mulEquiv_cyclic_three_prod_alternating_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_one_hundred_eighty_mulEquiv_cyclic_three_prod_alternating_five

end Erdos1160
