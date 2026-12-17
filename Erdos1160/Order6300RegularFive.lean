module

public import Erdos1160.RegularPrimeGeneratorModel
public import Erdos1160.Order6300SmallAction

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160.SeedThirteen

theorem order6300_regular_five_of_index (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6300)
    (H : Subgroup G) (hi : H.index = 25) : HasRegularPrimeGeneratorModel 25 7 G := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 5 G := default
  have hp : Nat.card P = 25 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 252) hG (by decide)).1
  let X := G ⧸ H
  have hX : Nat.card X = 25 := H.index_eq_card.symm.trans hi
  let e : X ≃ Fin 25 := (Finite.equivFin X).trans (finCongr hX)
  let y := e.symm 0
  let u := toPermHom G X
  let f := e.permCongrHom.toMonoidHom.comp u
  have hproper : H ≠ ⊤ := by intro he; rw [he, index_top] at hi; contradiction
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hproper (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hf : Function.Injective f := e.permCongrHom.injective.comp
    (u.ker_eq_bot_iff.mp (H.normalCore_eq_ker.symm.trans hc))
  have hstab : Nat.card (stabilizer G y) = 252 := by
    have he := (stabilizer G y).card_mul_index
    rw [index_stabilizer, orbit_eq_univ, Set.ncard_univ, hX, hG] at he
    omega
  let D := P.toSubgroup.map f
  have hD : Nat.card D = 25 := (card_map_of_injective hf).trans hp
  have hact : Function.Bijective (fun a : D => a.val 0) := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, hD.trans (Nat.card_fin 25).symm⟩
    rintro ⟨_, ⟨a, ha, rfl⟩⟩ ⟨_, ⟨b, hb, rfl⟩⟩ he
    have hq : a • y = b • y := e.injective he
    have hmem : a⁻¹ * b ∈ stabilizer G y := by
      rw [mem_stabilizer_iff, mul_smul, ← hq, inv_smul_smul]
    have ho := Nat.dvd_gcd (hp ▸ P.toSubgroup.orderOf_dvd_natCard (P.toSubgroup.mul_mem (P.toSubgroup.inv_mem ha) hb))
      (hstab ▸ (stabilizer G y).orderOf_dvd_natCard hmem)
    have heq : a⁻¹ * b = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho)
    exact Subtype.ext (congrArg f (inv_mul_eq_one.mp heq))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 (hG ▸ (by decide : 7 ∣ 6300))
  have hj := congrArg (fun K : Subgroup G => K.map f) (order6300_sylow_five_join_seven_eq_top G hG P z hz)
  rw [Subgroup.map_sup, MonoidHom.map_zpowers, ← MonoidHom.range_eq_map] at hj
  exact ⟨D, hD, hact, f z, (orderOf_injective f hf _).trans hz, ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hj.symm)⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order6300_regular_five_le :
    gWith (HasRegularPrimeGeneratorModel 25 7) 6300 ≤ 628093856979257328000 := by
  have hx : Nat.card {z : Perm (Fin 25) // orderOf z = 7} ≤ 314046928489628664000 := by
    have h := card_prime_order_permutations_le_type_sum (d := 25) Nat.prime_seven
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  have h := gWith_regular_prime_generator_model_le 25 7 6300
  rw [show g 25 = 2 from g_prime_sq Nat.prime_five] at h
  exact h.trans ((Nat.mul_le_mul_left 2 hx).trans_eq (by decide))

end Erdos1160.SeedThirteen
