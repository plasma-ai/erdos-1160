module

public import Erdos1160.HigmanCount
public import Erdos1160.SolvablePrimePowerCore

import Erdos1160.BinaryFrattiniOddActions
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.SelfCentralizingOddHall

/-!
# Normal odd subgroups from a binary automorphism obstruction

When the odd core vanishes, the binary core contains its centralizer.
Conjugation then embeds an odd Sylow subgroup into its automorphism group.
-/

@[expose] public section

namespace Erdos1160

/-- An obstruction to the full odd part in binary linear groups forces a
nontrivial normal odd subgroup of a solvable group. -/
theorem exists_nontrivial_normal_prime_power_of_binary_gl_obstruction
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {p a e : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hG : Nat.card G = 2 ^ a * p ^ e)
    (hGL : ∀ d ≤ a, ¬ p ^ e ∣ Higman.glCard d) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ IsPGroup p N := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : p.Prime := Fact.out
  have hcop : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  by_contra hno
  have htrivial (N : Subgroup G) (hn : N.Normal) (hN : IsPGroup p N) : N = ⊥ := by
    by_contra hne
    exact hno ⟨N, hn, hne, hN⟩
  let P : Sylow 2 G := default
  let R := P.normalCore
  have hRnil (N : Subgroup G) (hn : N.Normal) (hnil : Group.IsNilpotent N) : N ≤ R := by
    let : N.Normal := hn
    let : Group.IsNilpotent N := hnil
    have hnd := not_dvd_card_normal_nilpotent_of_normal_pgroup_eq_bot N htrivial
    have hNc := (hp.coprime_iff_not_dvd.mpr hnd).symm
    have hd : Nat.card N ∣ 2 ^ a :=
      (hNc.pow_right e).dvd_of_dvd_mul_right (hG ▸ N.card_subgroup_dvd_card)
    obtain ⟨b, _, hN⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact Subgroup.normal_le_normalCore.mpr ((IsPGroup.of_card hN).le_sylow_of_normal P)
  have hRC := centralizer_le_of_contains_normal_nilpotent R hRnil
  have hP : Nat.card P = 2 ^ a :=
    (sylow_card_index_of_card_eq_prime_pow_mul P hG ((hp.odd_of_ne_two hp2).pow.not_two_dvd_nat)).1
  have hRd : Nat.card R ∣ 2 ^ a := hP ▸ Subgroup.card_dvd_of_le P.normalCore_le
  obtain ⟨b, hb, hR⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hRd
  let S : Sylow p G := default
  have hpnot : ¬ p ∣ 2 ^ a := hp.coprime_iff_not_dvd.mp (hcop.pow_right a)
  have hS : Nat.card S = p ^ e :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (hG.trans (Nat.mul_comm _ _)) hpnot).1
  have hdisjoint : Disjoint (S : Subgroup G) R :=
    Subgroup.disjoint_of_coprime_natCard (by rw [hS, hR]; exact hcop.pow _ _)
  let f := (MulAut.conjNormal (H := R)).comp (S : Subgroup G).subtype
  have hf : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    apply bot_unique
    intro x hx
    have hxC : (x : G) ∈ Subgroup.centralizer (R : Set G) := by
      rw [← conjNormal_ker_eq_centralizer R]
      exact hx
    have hxBot : (x : G) ∈ (⊥ : Subgroup G) := hdisjoint.le_bot ⟨x.property, hRC hxC⟩
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp hxBot))
  have hdiv : p ^ e ∣ Nat.card (MulAut R) := hS ▸ Subgroup.card_dvd_of_injective f hf
  exact hGL (Group.rank R) ((rank_le_of_card_two_pow R hR).trans hb)
    (odd_prime_pow_dvd_glCard_of_dvd_mulAut (IsPGroup.of_card hR) hp hp2 hdiv)

end Erdos1160

/--
info: 'Erdos1160.exists_nontrivial_normal_prime_power_of_binary_gl_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_nontrivial_normal_prime_power_of_binary_gl_obstruction
