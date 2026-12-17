module

public import Erdos1160.Order6048PointedModel
import Erdos1160.PrimeOrderPermutationInventory
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Subgroup Equiv MulAction

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 220000 in
theorem gWith_order6048_pointed_le :
    gWith Order6048Pointed28 6048 ≤ 783557503911509845067674140 := by
  classical
  let C := cls '' {G : FiniteGrp.{0} | Nat.card G = 27}
  let : Finite C := (classes_finite 27).to_subtype
  let : Fintype C := Fintype.ofFinite _
  have hrep (c : C) : ∃ R : FiniteGrp.{0}, Nat.card R = 27 ∧ cls R = c.val := c.property
  let R (c : C) := (hrep c).choose
  let F (c : C) := HasPointedGeneratorModel (R c) (Fin 27) 7
  have hc := Higman.gWith_le_sum_of_order_cover (P := Order6048Pointed28) F (n := 6048) (by
    intro G hG h
    obtain ⟨P,hp,hmodel⟩ := order6048_pointed_exists_model G hG h
    let c : C := ⟨cls (FiniteGrp.of P), FiniteGrp.of P, hp, rfl⟩
    have he : cls (R c) = cls (FiniteGrp.of P) := (hrep c).choose_spec.2
    obtain ⟨u⟩ := (cls_eq_iff (R c) (FiniteGrp.of P)).mp he
    exact ⟨c, hmodel (R c) u⟩)
  let E := {t : Perm (Option (Fin 27)) // orderOf t = 7}
  let e := (Finite.equivFin (Option (Fin 27))).trans (finCongr (show Nat.card (Option (Fin 27)) = 28 by rw [Finite.card_option, Nat.card_fin]))
  let f (t : E) : {s : Perm (Fin 28) // orderOf s = 7} :=
    ⟨e.permCongrHom t.val, (orderOf_injective e.permCongrHom.toMonoidHom e.permCongrHom.injective t.val).trans t.property⟩
  have ht : Nat.card E ≤ 5320390302735944670748800 := by
    have h := card_prime_order_permutations_le_type_sum (d := 28) Nat.prime_seven
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact ((Nat.card_le_card_of_injective f (fun a b he => Subtype.ext (e.permCongrHom.injective (congrArg Subtype.val he)))).trans h).trans (by decide +kernel)
  have hb (c : C) : gWith (F c) 6048 ≤ 156711500782301969013534828 := by
    have h := gWith_pointed_generator_mul_factorial_le (R c) (Fin 27) 7 6048
    have ha := card_noFixedAction_of_order_twenty_seven_le (R c) (hrep c).choose_spec.1 (Fin 27) (by rw [Nat.card_fin])
    rw [Nat.card_fin 27, show orderTwentySevenActionBudget 27 = 320730430720490354506342400000 by rfl] at ha
    rw [Nat.card_fin 27, show Nat.factorial 27 = 10888869450418352160768000000 by decide +kernel] at h
    have hh := h.trans (Nat.mul_le_mul ha ht)
    change gWith (F c) 6048 * 10888869450418352160768000000 ≤ _ at hh
    clear * - hh
    omega
  calc
    _ ≤ ∑ c : C, gWith (F c) 6048 := hc
    _ ≤ ∑ _c : C, 156711500782301969013534828 := Finset.sum_le_sum fun c _ => hb c
    _ = Nat.card C * 156711500782301969013534828 := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ (show Nat.card C ≤ 5 from (Nat.card_coe_set_eq _).le.trans g_twenty_seven_le_five)

end Erdos1160.SeedThirteen
