module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.Data.ZMod.Basic
import Erdos1160.SylowCore
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Transfer

/-!
# Splitting an order-300 extension of the alternating group on five letters

The normal subgroup of order five is central. Transfer to an abelian
Sylow five subgroup is injective on the kernel and kills the commutator
subgroup, which maps onto the alternating quotient.
-/

@[expose] public section

set_option autoImplicit false

open scoped IsMulCommutative

namespace Erdos1160

private theorem alternating_five_card : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

private theorem prime_kernel_le_center_of_alternating_five_quotient {G : Type*} [Group G]
    {p : ℕ} (hp : p.Prime) (hSmall : p.totient < 60)
    {K : Subgroup G} [K.Normal] (hK : Nat.card K = p)
    (e : G ⧸ K ≃* alternatingGroup (Fin 5)) : K ≤ Subgroup.center G := by
  let : Fact p.Prime := ⟨hp⟩
  let : Finite K := Nat.finite_of_card_ne_zero (hK ▸ hp.ne_zero)
  let : IsCyclic K := isCyclic_of_prime_card hK
  let : Finite (MulAut K) := Finite.of_injective
    (fun a : MulAut K => (a : K → K)) DFunLike.coe_injective
  let : IsSimpleGroup (G ⧸ K) := e.isSimpleGroup
  have hAut : Nat.card (MulAut K) = p.totient := by rw [IsCyclic.card_mulAut, hK]
  have hQ : Nat.card (G ⧸ K) = 60 := (Nat.card_congr e.toEquiv).trans alternating_five_card
  have hker : K ≤ (MulAut.conjNormal (H := K)).ker := by
    intro k hk
    apply MonoidHom.mem_ker.mpr
    rw [MulAut.conjNormal_val (h := (⟨k, hk⟩ : K))]
    apply MulEquiv.ext
    intro x
    exact (show Commute (⟨k, hk⟩ : K) x from
      (IsCyclic.isMulCommutative (α := K)).is_comm.comm _ _).mul_inv_cancel
  let f := QuotientGroup.lift K (MulAut.conjNormal (H := K)) hker
  have hf : f.ker = ⊤ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top f.ker with h | h
    · have hle := Nat.card_le_card_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp h)
      rw [hQ, hAut] at hle
      exact (hSmall.not_ge hle).elim
    · exact h
  intro k hk
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : f (QuotientGroup.mk' K g) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [hf]
    exact Subgroup.mem_top _
  change MulAut.conjNormal (H := K) g = 1 at hg
  have hc : g * k * g⁻¹ = k :=
    congrArg (fun z : K => (z : G)) (DFunLike.congr_fun hg (⟨k, hk⟩ : K))
  exact mul_inv_eq_iff_eq_mul.mp hc

private theorem split_prime_extension_of_alternating_five {G : Type*} [Group G] [Finite G]
    {p i : ℕ} (hp : p.Prime) (hi : ¬ p ∣ i) (hG : Nat.card G = p ^ 2 * i)
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = p) (hcenter : K ≤ Subgroup.center G)
    (e : G ⧸ K ≃* alternatingGroup (Fin 5)) :
    Nonempty (G ≃* Multiplicative (ZMod p) × alternatingGroup (Fin 5)) := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.choice inferInstance
  obtain ⟨hP, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hG hi
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP
  let f : G →* P := MonoidHom.transfer (MonoidHom.id P)
  have hpow (z : G) (hz : z ∈ K) : (f z : G) = z ^ i := by
    have hkey (k : ℕ) (a : G) (_ : a⁻¹ * z ^ k * a ∈ P) : a⁻¹ * z ^ k * a = z ^ k :=
      ((show Commute a z from Subgroup.mem_center_iff.mp (hcenter hz) a).pow_right k).inv_mul_cancel
    change (MonoidHom.transfer (MonoidHom.id P) z : G) = z ^ i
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
    have hxi : x ^ i = 1 := (hpow x hxK).symm.trans hxf
    have hxp : x ^ p = 1 := by
      have hxKp : (⟨x, hxK⟩ : K) ^ p = 1 := by
        simpa only [hK] using (pow_card_eq_one' (x := (⟨x, hxK⟩ : K)))
      exact congrArg K.subtype hxKp
    have hcop := (hp.coprime_iff_not_dvd.mpr hi).symm
    have hdvd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hxi) (orderOf_dvd_of_pow_eq_one hxp)
    rw [hcop.gcd_eq_one] at hdvd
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
  have hSize : Nat.card G = p * 60 := by
    rw [← K.card_mul_index, hK, K.index_eq_card, Nat.card_congr e.toEquiv, alternating_five_card]
  have hProd := Nat.card_congr μ.toEquiv
  rw [hSize, Nat.card_prod, alternating_five_card] at hProd
  have hFcard : Nat.card f.range = p := by omega
  have hC : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨μ.trans ((mulEquivOfPrimeCardEq hFcard hC).prodCongr (MulEquiv.refl _))⟩

/-- An extension of the alternating group on five letters by a normal subgroup
of order five is the direct product. -/
theorem order_three_hundred_mulEquiv_cyclic_five_prod_alternating_five {G : Type*}
    [Group G] [Finite G] (hG : Nat.card G = 300) (K : Subgroup G) [K.Normal]
    (hK : Nat.card K = 5) (e : G ⧸ K ≃* alternatingGroup (Fin 5)) :
    Nonempty (G ≃* Multiplicative (ZMod 5) × alternatingGroup (Fin 5)) :=
  split_prime_extension_of_alternating_five Nat.prime_five (i := 12) (by decide) hG K hK
    (prime_kernel_le_center_of_alternating_five_quotient Nat.prime_five (by decide) hK e) e

/--
info: 'Erdos1160.order_three_hundred_mulEquiv_cyclic_five_prod_alternating_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_three_hundred_mulEquiv_cyclic_five_prod_alternating_five

end Erdos1160
