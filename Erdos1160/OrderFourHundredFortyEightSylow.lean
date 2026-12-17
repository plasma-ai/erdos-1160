module

public import Erdos1160.PrimeOddPartSolvable
import Erdos1160.FrattiniAutomorphism
import Erdos1160.FrattiniCoordinates
import Erdos1160.SevenReflectionSmallTwo
public import Mathlib.GroupTheory.Transfer

/-!
# Sylow subgroups of groups of order four hundred forty-eight

A nonnormal Sylow two subgroup has a core of order thirty-two. A
Sylow seven subgroup has one, eight, or sixty-four conjugates. In the
last case it is self-normalizing and transfer gives a normal complement.
For eight conjugates, the Frattini quotient of the core rules out
inversion in the Sylow seven normalizer, so transfer also applies.
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

private theorem exists_normal_sylow_two_of_transfer [Fact (Nat.Prime 7)] [Fact (Nat.Prime 2)]
    (P : Sylow 7 G) (hG : Nat.card G = 448)
    (hcentral : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G)) :
    ∃ Q : Sylow 2 G, (Q : Subgroup G).Normal := by
  let N := (MonoidHom.transferSylow P hcentral).ker
  have hcomp : N.IsComplement' (P : Subgroup G) :=
    MonoidHom.ker_transferSylow_isComplement' P hcentral
  have hP : P.index = 64 := (sylow_card_index_of_card_eq_two_pow_mul_prime P
    (a := 6) (by decide) hG).2
  have hN : Nat.card N = 64 := hcomp.index_eq_card.symm.trans hP
  have hpow : Nat.card N = 2 ^ (Nat.card G).factorization 2 := by rw [hN, hG]; decide +kernel
  exact ⟨Sylow.ofCard N hpow, inferInstanceAs N.Normal⟩

private theorem sylow_two_core_order [Fact (Nat.Prime 2)]
    (P : Sylow 2 G) (hG : Nat.card G = 448) :
    (P : Subgroup G).Normal ∨ Nat.card P.normalCore = 32 := by
  obtain ⟨b, hb, hquot, _⟩ := exists_card_sylow_core_quotient P
    (a := 6) (k := 7) hG (by decide)
  have hdvd := card_sylow_two_core_quotient_dvd_of_small_odd_prime P
    (p := 7) (a := 6) (by decide) hG
  rw [hquot] at hdvd
  have hb' : b = 0 ∨ b = 1 := by
    interval_cases b <;> first | decide | norm_num at hdvd
  have hidx : P.normalCore.index = 2 ^ b * 7 := P.normalCore.index_eq_card.trans hquot
  have hprod := P.normalCore.card_mul_index
  rw [hidx, hG] at hprod
  rcases hb' with rfl | rfl
  · left
    have hK : Nat.card P.normalCore = 64 := by omega
    have hP : Nat.card P = 64 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 6) (k := 7) hG (by decide)).1
    have heq := Subgroup.eq_of_le_of_card_ge (Subgroup.normalCore_le (P : Subgroup G))
      (hP.trans hK.symm).le
    exact heq ▸ inferInstanceAs P.normalCore.Normal
  · right
    omega

/-- Every group of order four hundred forty-eight has a normal Sylow subgroup. -/
theorem order_four_hundred_forty_eight_has_normal_sylow (hG : Nat.card G = 448) :
    (∃ P : Subgroup G, P.Normal ∧ Nat.card P = 7) ∨
      (∃ Q : Sylow 2 G, (Q : Subgroup G).Normal) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := Classical.choice inferInstance
  let Q : Sylow 2 G := Classical.choice inferInstance
  have hP : Nat.card P = 7 ∧ P.index = 64 :=
    sylow_card_index_of_card_eq_two_pow_mul_prime P (a := 6) (by decide) hG
  have hdiv : Nat.card (Sylow 7 G) ∣ 2 ^ 6 := by
    change Nat.card (Sylow 7 G) ∣ 64
    exact hP.2 ▸ P.card_dvd_index
  have hmod := card_sylow_modEq_one (p := 7) (G := G)
  change Nat.card (Sylow 7 G) % 7 = 1 % 7 at hmod
  have hcases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 ∨
      Nat.card (Sylow 7 G) = 64 := by
    obtain ⟨d, hd, hcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
    rw [hcard] at hmod ⊢
    interval_cases d <;> first | decide | norm_num at hmod
  by_cases h64 : Nat.card (Sylow 7 G) = 64
  · let H := Subgroup.normalizer (P : Set G)
    have hHidx : H.index = 64 := P.card_eq_index_normalizer.symm.trans h64
    have hH : Nat.card H = 7 := by
      have hh := H.card_mul_index
      rw [hHidx, hG] at hh
      omega
    have hEq : (P : Subgroup G) = H := Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer
      (hH.trans hP.1.symm).le
    let : IsCyclic P := isCyclic_of_prime_card hP.1
    have hcentral : H ≤ Subgroup.centralizer (P : Set G) := by
      rw [← hEq]
      exact Subgroup.le_centralizer (H := (P : Subgroup G))
    exact Or.inr (exists_normal_sylow_two_of_transfer P hG hcentral)
  have hcount : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 :=
    hcases.imp id (fun h => h.resolve_right h64)
  rcases hcount with hcount | hcount
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp hcount.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, hP.1⟩
  rcases sylow_two_core_order Q hG with hQ | hK
  · exact Or.inr ⟨Q, hQ⟩
  let K := Q.normalCore
  let H := Subgroup.normalizer (P : Set G)
  let C := Subgroup.centralizer (P : Set G)
  let : IsCyclic P := isCyclic_of_prime_card hP.1
  have hHidx : H.index = 8 := P.card_eq_index_normalizer.symm.trans hcount
  have hH : Nat.card H = 56 := by
    have hh := H.card_mul_index
    rw [hHidx, hG] at hh
    omega
  by_cases hcentral : H ≤ C
  · exact Or.inr (exists_normal_sylow_two_of_transfer P hG hcentral)
  obtain ⟨s, hs⟩ : ∃ s : H, (P : Subgroup G).normalizerMonoidHom s ≠ 1 := by
    by_contra! h
    apply hcentral
    intro x hx
    have hxker : (⟨x, hx⟩ : H) ∈ (P : Subgroup G).normalizerMonoidHom.ker := h ⟨x, hx⟩
    rwa [Subgroup.normalizerMonoidHom_ker] at hxker
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP.1])
  have hrr : (r : G) ^ 7 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (by rw [Subgroup.orderOf_coe, hr])
  have hgen : Subgroup.zpowers (r : G) = (P : Subgroup G) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr r.property)
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hr]
    exact hP.1.le
  let α := (P : Subgroup G).normalizerMonoidHom s
  have hα : α ≠ 1 := hs
  have haut : Nat.card (MulAut P) = 6 := by rw [IsCyclic.card_mulAut, hP.1]; decide
  have hαH : orderOf α ∣ 56 := hH ▸
    (orderOf_map_dvd (P : Subgroup G).normalizerMonoidHom s).trans (orderOf_dvd_natCard s)
  have hαaut : orderOf α ∣ 6 := haut ▸ orderOf_dvd_natCard α
  have hαpow : α ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd hαH hαaut)
  have hαfun : Function.Involutive α := by
    intro x
    simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using
      congrArg (fun a : MulAut P => a x) hαpow
  let : Fact (Nat.card P).Prime := ⟨by rw [hP.1]; exact Nat.prime_seven⟩
  let F : Subgroup P := α.toMonoidHom.eqLocus (MonoidHom.id P)
  have hF : F = ⊥ := by
    refine F.eq_bot_or_eq_top_of_prime_card.resolve_right ?_
    intro htop
    apply hα
    apply MulEquiv.ext
    intro x
    have hx : x ∈ F := htop ▸ Subgroup.mem_top x
    exact hx
  have hrF : α r * r ∈ F := by
    change α (α r * r) = α r * r
    rw [map_mul, hαfun, mul_comm' r (α r)]
  have hr1 : α r * r = 1 := by rwa [hF, Subgroup.mem_bot] at hrF
  have hra : α r = r⁻¹ := mul_eq_one_iff_eq_inv.mp hr1
  have hconj : (s : G) * (r : G) * (s : G)⁻¹ = (r : G)⁻¹ :=
    congrArg Subtype.val hra
  let c : G →* MulAut K := MulAut.conjNormal
  have hc : c (r : G) ≠ 1 := by
    intro he
    have hcentral : K ≤ C := by
      change K ≤ Subgroup.centralizer ((P : Subgroup G) : Set G)
      rw [← hgen, Subgroup.le_centralizer_iff, Subgroup.zpowers_le]
      apply Subgroup.mem_centralizer_iff.mpr
      intro x hx
      have hx' := congrArg (fun e : MulAut K => (e (⟨x, hx⟩ : K) : G)) he
      change (r : G) * x * (r : G)⁻¹ = x at hx'
      exact (mul_inv_eq_iff_eq_mul.mp hx').symm
    have hd := Subgroup.card_dvd_of_le
      (hcentral.trans (Subgroup.centralizer_le_normalizer (P : Set G)))
    change Nat.card K ∣ Nat.card H at hd
    rw [show Nat.card K = 32 from hK, hH] at hd
    exact (by decide : ¬ 32 ∣ 56) hd
  have hτ : orderOf (c (r : G)) = 7 := orderOf_eq_prime (by rw [← map_pow, hrr, map_one]) hc
  have hKp : IsPGroup 2 K := IsPGroup.of_card (n := 5) hK
  let T := K ⧸ frattini K
  let f := frattiniQuotientMulAut K
  let φ : G →* MulAut T := f.comp c
  have hτne : φ (r : G) ≠ 1 := by
    intro he
    let t : f.ker := ⟨c (r : G), he⟩
    have ht : orderOf t = 7 := (Subgroup.orderOf_coe t).symm.trans hτ
    obtain ⟨d, hd⟩ := (isPGroup_ker_frattiniQuotientMulAut K hKp).exists_card_eq
    have hdvd : 7 ∣ 2 ^ d := ht ▸ hd ▸ orderOf_dvd_natCard t
    exact (by decide : ¬ 7 ∣ 2) (Nat.prime_seven.dvd_of_dvd_pow hdvd)
  have hφτ : orderOf (φ (r : G)) = 7 :=
    orderOf_eq_prime (by rw [← map_pow, hrr, map_one]) hτne
  have hφστ : MulAut.conj (φ (s : G)) (φ (r : G)) = (φ (r : G))⁻¹ := by
    rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, hconj, map_inv]
  have hT : Nat.card T ∣ 32 := hK ▸ (frattini K).card_quotient_dvd_card
  obtain ⟨e⟩ := frattini_binary_coordinates hKp
  let : IsMulCommutative T := ⟨⟨fun x y => e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  exact (no_seven_inversion_on_small_two_of_dvd_thirty_two hT hφτ hφστ).elim

/-- info: 'Erdos1160.order_four_hundred_forty_eight_has_normal_sylow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_four_hundred_forty_eight_has_normal_sylow

end Erdos1160
