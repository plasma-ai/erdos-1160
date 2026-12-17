module

public import Erdos1160.SylowCore

import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.Transfer

/-!
# The normal Sylow nineteen subgroup at order 380

If the Sylow nineteen subgroup is self-normalizing, transfer gives a
normal complement of order 20. Such a complement has no automorphism
of order nineteen because its characteristic Sylow five subgroup is
fixed pointwise.
-/

@[expose] public section

open MulAction

namespace Erdos1160

private theorem order_nineteen_automorphism_trivial {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 20) (a : MulAut N) (ha : a ^ 19 = 1) : a = 1 := by
  by_contra hne
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let A := Subgroup.zpowers a
  let F := FixedPoints.subgroup A N
  have hA : Nat.card A = 19 := (Nat.card_zpowers a).trans (orderOf_eq_prime ha hne)
  have hpg : IsPGroup 19 A := IsPGroup.of_card (n := 1) (by simpa using hA)
  have hmod := hpg.card_modEq_card_fixedPoints N
  change Nat.card N % 19 = Nat.card F % 19 at hmod
  rw [hN] at hmod
  have hFle : Nat.card F ≤ 20 := hN ▸ F.card_le_card_group
  have hF : Nat.card F = 1 := by
    have hcases : Nat.card F = 1 ∨ Nat.card F = 20 := by omega
    refine hcases.resolve_right fun hcard => hne (MulEquiv.ext fun x => ?_)
    have htop : F = ⊤ := F.eq_top_of_le_card (hN.trans hcard.symm).le
    have hx : x ∈ F := htop ▸ Subgroup.mem_top x
    exact (FixedPoints.mem_subgroup A N x).mp hx ⟨a, Subgroup.mem_zpowers a⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let S : Sylow 5 N := default
  obtain ⟨hS, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul S
    (a := 1) (k := 4) hN (by decide)
  have hd : Nat.card (Sylow 5 N) ∣ 4 := hidx ▸ S.card_dvd_index
  have hcount : Nat.card (Sylow 5 N) = 1 := by
    have htest : ∀ d : Fin 5, d.val ∣ 4 → d.val ≡ 1 [MOD 5] → d.val = 1 := by decide +kernel
    exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 5 N)
  let : Subsingleton (Sylow 5 N) := Finite.card_le_one_iff_subsingleton.mp hcount.le
  let : (S : Subgroup N).Characteristic := S.characteristic_of_normal S.normal_of_subsingleton
  let : IsCyclic S := isCyclic_of_prime_card hS
  let f := MulAut.characteristic (S : Subgroup N)
  have hAut : Nat.card (MulAut S) = 4 := by rw [IsCyclic.card_mulAut, hS]; decide
  have hfa : f a = 1 := by
    by_contra h
    have hp : f a ^ 19 = 1 := by rw [← map_pow, ha, map_one]
    have hdvd := orderOf_dvd_natCard (f a)
    rw [orderOf_eq_prime hp h, hAut] at hdvd
    exact (by decide : ¬ 19 ∣ 4) hdvd
  have hSF : (S : Subgroup N) ≤ F := by
    intro x hx
    rw [FixedPoints.mem_subgroup]
    intro b
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp b.property
    change (b : MulAut N) x = x
    have hx' : a x = x := congrArg Subtype.val (DFunLike.congr_fun hfa (⟨x, hx⟩ : S))
    rw [← hi]
    exact mem_fixedBy_zpow (show x ∈ fixedBy N a from hx') i
  have h := Subgroup.card_le_of_le hSF
  rw [hS, hF] at h
  omega

/-- Every group of order 380 has a normal subgroup of order nineteen. -/
theorem order380_has_normal_nineteen {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 380) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 19 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let P : Sylow 19 G := default
  obtain ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 1) (k := 20) hG (by decide)
  have hd : Nat.card (Sylow 19 G) ∣ 20 := hidx ▸ P.card_dvd_index
  have htest : ∀ d : Fin 21, d.val ∣ 20 → d.val ≡ 1 [MOD 19] → d.val = 1 ∨ d.val = 20 := by
    decide +kernel
  have hc := htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩
    hd (card_sylow_modEq_one 19 G)
  change Nat.card (Sylow 19 G) = 1 ∨ Nat.card (Sylow 19 G) = 20 at hc
  rcases hc with h1 | h20
  · let : Subsingleton (Sylow 19 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact ⟨P, P.normal_of_subsingleton, hP⟩
  have hpn : Nat.card (Subgroup.normalizer (P : Set G)) = 19 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, h20, hG] at h
    omega
  have heq : Subgroup.normalizer (P : Set G) = (P : Subgroup G) :=
    (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (hpn.trans hP.symm).le).symm
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hcent : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) := by
    rw [heq]
    exact Subgroup.le_centralizer (H := (P : Subgroup G))
  let N := (MonoidHom.transferSylow P hcent).ker
  have hcomp : N.IsComplement' (P : Subgroup G) := MonoidHom.ker_transferSylow_isComplement' P hcent
  have hN : Nat.card N = 20 := hcomp.index_eq_card.symm.trans hidx
  have hpN : (P : Subgroup G) ≤ Subgroup.normalizer (N : Set G) :=
    N.normalizer_eq_top ▸ le_top
  let f := N.normalizerMonoidHom.comp (Subgroup.inclusion hpN)
  have hpc : (P : Subgroup G) ≤ Subgroup.centralizer (N : Set G) := by
    intro x hx
    have hxpow : (⟨x, hx⟩ : P) ^ 19 = 1 := by
      have hpw := pow_card_eq_one' (x := (⟨x, hx⟩ : P))
      change (⟨x, hx⟩ : P) ^ Nat.card (P : Subgroup G) = 1 at hpw
      simpa only [hP, pow_one] using hpw
    have hy : f ⟨x, hx⟩ = 1 := order_nineteen_automorphism_trivial hN _ (by
      rw [← map_pow, hxpow, map_one])
    have hker : (⟨x, hpN hx⟩ : Subgroup.normalizer (N : Set G)) ∈ N.normalizerMonoidHom.ker :=
      MonoidHom.mem_ker.mpr hy
    rw [Subgroup.normalizerMonoidHom_ker] at hker
    exact hker
  have hn : N ≤ Subgroup.normalizer (P : Set G) :=
    (Subgroup.le_centralizer_iff.mp hpc).trans (Subgroup.centralizer_le_normalizer _)
  have hnP : (P : Subgroup G).Normal := Subgroup.normalizer_eq_top_iff.mp
    (top_unique (hcomp.sup_eq_top ▸ sup_le hn Subgroup.le_normalizer))
  exact ⟨P, hnP, hP⟩

end Erdos1160

/-- info: 'Erdos1160.order380_has_normal_nineteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order380_has_normal_nineteen
