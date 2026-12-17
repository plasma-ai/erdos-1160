module

public import Erdos1160.PrimePowerSylowAutBound
public import Erdos1160.InnerAutomorphismQuotient

import all Erdos1160.PrimeIndexExtensionCount
import Erdos1160.FrattiniQuotientStructure

/-!
# Sylow two bounds for order-thirty-two outer automorphisms

The rank-sensitive Frattini action bound is retained before quotienting
by inner automorphisms. A center of size at most four removes at least
three powers of two from the Sylow bound.
-/

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160

/-- At order thirty-two the defining-prime automorphism bound keeps the
actual generator rank. -/
theorem card_sylow_mulAut_order_thirty_two_le_by_rank {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 32) (T : Sylow 2 (MulAut N)) :
    Nat.card T ≤ 2 ^ ((5 - Group.rank N) * Group.rank N + (Group.rank N).choose 2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  let Φ := frattini N
  let d := Group.rank N
  let f := frattiniQuotientMulAut N
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 5) hN
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  have hQ : Nat.card (N ⧸ Φ) = 2 ^ d := card_frattini_quotient_two_pow_rank hp
  have hd : d ≤ 5 := by
    have h := Φ.card_quotient_dvd_card
    rw [hQ, hN] at h
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp h
  have hΦ : Nat.card Φ = 2 ^ (5 - d) := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < (2 : ℕ)) d)
    calc
      Nat.card Φ * 2 ^ d = Nat.card N := by
        rw [← hQ, ← Φ.index_eq_card]
        exact Φ.card_mul_index
      _ = 2 ^ (5 - d) * 2 ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hd]
        exact hN
  have hker : Nat.card f.ker ≤ 2 ^ ((5 - d) * d) := by
    calc
      _ ≤ Nat.card Φ ^ d := Nat.le_of_dvd (pow_pos Nat.card_pos _)
        (card_ker_frattiniQuotientMulAut_dvd N)
      _ = _ := by rw [hΦ, pow_mul]
  let V := Multiplicative (Fin d → ZMod 2)
  let : Finite (MulAut V) :=
    Finite.of_injective (fun u : MulAut V => (u : V → V)) DFunLike.coe_injective
  let g : T →* MulAut V := ((MulAut.congr e).toMonoidHom.comp f).domRestrict T.toSubgroup
  have hgker : Nat.card g.ker ≤ Nat.card f.ker := by
    let ι : g.ker → f.ker := fun a => ⟨a.val.val, by
      have ha := MonoidHom.mem_ker.mp a.property
      change MulAut.congr e (f a.val.val) = 1 at ha
      exact MonoidHom.mem_ker.mpr ((MulAut.congr e).injective (ha.trans (map_one _).symm))⟩
    exact Nat.card_le_card_of_injective ι (fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => (z : MulAut N)) h)))
  have hgP : IsPGroup 2 g.range := T.isPGroup'.of_surjective g.rangeRestrict
    g.rangeRestrict_surjective
  obtain ⟨S, hS⟩ := hgP.exists_le_sylow
  have hgrange : Nat.card g.range ≤ 2 ^ d.choose 2 := by
    rw [← card_sylow_mulAut_prime_coordinates S]
    exact Nat.card_le_card_of_injective (Subgroup.inclusion hS) (Subgroup.inclusion_injective hS)
  calc
    Nat.card T = Nat.card g.ker * Nat.card g.range := (Subgroup.card_ker_mul_card_range g).symm
    _ ≤ 2 ^ ((5 - d) * d) * 2 ^ d.choose 2 := Nat.mul_le_mul (hgker.trans hker) hgrange
    _ = _ := by rw [← pow_add]

/-- A center of size at most four accounts for at least eight inner
automorphisms in the preimage of each outer Sylow subgroup. -/
theorem eight_mul_card_sylow_outer_order_thirty_two_le {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 32) (hZ : Nat.card (center N) ≤ 4)
    (S : Sylow 2 (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range)) :
    8 * Nat.card S ≤ 2 ^ ((5 - Group.rank N) * Group.rank N + (Group.rank N).choose 2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  let J := (MulAut.conj : N →* MulAut N).range
  let π := QuotientGroup.mk' J
  let P := S.toSubgroup.comap π
  have hJ : IsPGroup 2 J := (IsPGroup.of_card (n := 5) hN).of_surjective
    (MulAut.conj : N →* MulAut N).rangeRestrict
    (MulAut.conj : N →* MulAut N).rangeRestrict_surjective
  have hker : IsPGroup 2 π.ker := by
    change IsPGroup 2 (QuotientGroup.mk' J).ker
    rw [QuotientGroup.ker_mk']
    exact hJ
  obtain ⟨T, hPT⟩ := (S.isPGroup'.comap_of_ker_isPGroup π hker).exists_le_sylow
  let f : P →* S := (π.comp P.subtype).codRestrict S.toSubgroup (fun x => x.property)
  have hf : Function.Surjective f := by
    intro s
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective J s.val
    have haP : a ∈ P := by
      change π a ∈ S.toSubgroup
      rw [ha]
      exact s.property
    exact ⟨⟨a, haP⟩, Subtype.ext ha⟩
  have hfRange : Nat.card f.range = Nat.card S := by
    rw [MonoidHom.range_eq_top.mpr hf, Nat.card_congr Subgroup.topEquiv.toEquiv]
  let ι : J → f.ker := fun a => by
    have ha : π a.val = 1 := (QuotientGroup.eq_one_iff _).mpr a.property
    have haP : a.val ∈ P := by
      change π a.val ∈ S.toSubgroup
      rw [ha]
      exact S.toSubgroup.one_mem
    refine ⟨⟨a.val, haP⟩, MonoidHom.mem_ker.mpr ?_⟩
    exact Subtype.ext ha
  have hι : Function.Injective ι := fun a b h =>
    Subtype.ext (congrArg (fun w : f.ker => w.val.val) h)
  have hcenter : Nat.card (center N) * Nat.card J = 32 := by
    rw [← ker_conj_eq_center N, ← hN]
    exact Subgroup.card_ker_mul_card_range (MulAut.conj : N →* MulAut N)
  have hJcard : 8 ≤ Nat.card J := by
    have h := Nat.mul_le_mul_right (Nat.card J) hZ
    rw [hcenter] at h
    omega
  calc
    8 * Nat.card S ≤ Nat.card f.ker * Nat.card f.range :=
      Nat.mul_le_mul (hJcard.trans (Nat.card_le_card_of_injective ι hι)) hfRange.ge
    _ = Nat.card P := Subgroup.card_ker_mul_card_range f
    _ ≤ Nat.card T := Nat.card_le_card_of_injective (Subgroup.inclusion hPT)
      (Subgroup.inclusion_injective hPT)
    _ ≤ _ := card_sylow_mulAut_order_thirty_two_le_by_rank hN T

end Erdos1160
