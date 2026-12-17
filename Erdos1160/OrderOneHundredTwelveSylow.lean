module

public import Erdos1160.PrimeOddPartSolvable
public import Mathlib.GroupTheory.Transfer

/-!
# Sylow subgroups of groups of order one hundred twelve

The Sylow two coset image has order seven or fourteen. In the latter
case, the kernel has order eight. If the Sylow seven subgroup is
nonnormal, its normalizer has order fourteen. Either the normalizer
centralizes the Sylow seven subgroup, or conjugation restricts to a
dihedral action on the kernel of order eight.
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

private theorem exists_normal_sylow_two_of_transfer [Fact (Nat.Prime 7)] [Fact (Nat.Prime 2)]
    (P : Sylow 7 G) (hG : Nat.card G = 112)
    (hcentral : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G)) :
    ∃ Q : Sylow 2 G, (Q : Subgroup G).Normal := by
  let N := (MonoidHom.transferSylow P hcentral).ker
  have hcomp : N.IsComplement' (P : Subgroup G) :=
    MonoidHom.ker_transferSylow_isComplement' P hcentral
  have hP : P.index = 16 := (sylow_card_index_of_card_eq_two_pow_mul_prime P
    (a := 4) (by decide) hG).2
  have hN : Nat.card N = 16 := hcomp.index_eq_card.symm.trans hP
  have hpow : Nat.card N = 2 ^ (Nat.card G).factorization 2 := by rw [hN, hG]; decide +kernel
  exact ⟨Sylow.ofCard N hpow, inferInstanceAs N.Normal⟩

private theorem sylow_two_core_order [Fact (Nat.Prime 2)]
    (P : Sylow 2 G) (hG : Nat.card G = 112) :
    (P : Subgroup G).Normal ∨ Nat.card P.normalCore = 8 := by
  obtain ⟨b, hb, hquot, _⟩ := exists_card_sylow_core_quotient P
    (a := 4) (k := 7) hG (by decide)
  have hdvd := card_sylow_two_core_quotient_dvd_of_small_odd_prime P
    (p := 7) (a := 4) (by decide) hG
  rw [hquot] at hdvd
  have hb' : b = 0 ∨ b = 1 := by
    interval_cases b <;> first | decide | norm_num at hdvd
  have hidx : P.normalCore.index = 2 ^ b * 7 := P.normalCore.index_eq_card.trans hquot
  have hprod := P.normalCore.card_mul_index
  rw [hidx, hG] at hprod
  rcases hb' with rfl | rfl
  · left
    have hK : Nat.card P.normalCore = 16 := by omega
    have hP : Nat.card P = 16 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 7) hG (by decide)).1
    have heq := Subgroup.eq_of_le_of_card_ge (Subgroup.normalCore_le (P : Subgroup G))
      (hP.trans hK.symm).le
    exact heq ▸ inferInstanceAs P.normalCore.Normal
  · right
    omega

/-- At order one hundred twelve, either a Sylow subgroup is normal or there
is a dihedral action on a normal subgroup of order eight. -/
theorem order_one_hundred_twelve_sylow_or_dihedral_action (hG : Nat.card G = 112) :
    (∃ P : Subgroup G, P.Normal ∧ Nat.card P = 7) ∨
    (∃ Q : Sylow 2 G, (Q : Subgroup G).Normal) ∨
    ∃ (K : Subgroup G) (τ σ : MulAut K), Nat.card K = 8 ∧ orderOf τ = 7 ∧
      σ ^ 2 = 1 ∧ MulAut.conj σ τ = τ⁻¹ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := Classical.choice inferInstance
  let Q : Sylow 2 G := Classical.choice inferInstance
  have hP : Nat.card P = 7 ∧ P.index = 16 :=
    sylow_card_index_of_card_eq_two_pow_mul_prime P (a := 4) (by decide) hG
  have hdiv : Nat.card (Sylow 7 G) ∣ 16 := hP.2 ▸ P.card_dvd_index
  have hle := Nat.le_of_dvd (by decide : 0 < 16) hdiv
  have hmod := card_sylow_modEq_one (p := 7) (G := G)
  change Nat.card (Sylow 7 G) % 7 = 1 % 7 at hmod
  have hcount : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by
    have hcases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 ∨
        Nat.card (Sylow 7 G) = 15 := by omega
    exact hcases.imp id (fun h => h.resolve_right fun h' => (by decide : ¬ 15 ∣ 16) (h' ▸ hdiv))
  rcases hcount with hcount | hcount
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp hcount.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, hP.1⟩
  rcases sylow_two_core_order Q hG with hQ | hK
  · exact Or.inr (Or.inl ⟨Q, hQ⟩)
  let K := Q.normalCore
  let H := Subgroup.normalizer (P : Set G)
  let C := Subgroup.centralizer (P : Set G)
  let : IsCyclic P := isCyclic_of_prime_card hP.1
  have hHidx : H.index = 8 := P.card_eq_index_normalizer.symm.trans hcount
  have hH : Nat.card H = 14 := by
    have hh := H.card_mul_index
    rw [hHidx, hG] at hh
    omega
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [hH]; decide)
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP.1])
  let α := (P : Subgroup G).normalizerMonoidHom s
  have hss : (s : G) ^ 2 = 1 := by
    exact orderOf_dvd_iff_pow_eq_one.mp (by rw [Subgroup.orderOf_coe, hs])
  have hrr : (r : G) ^ 7 = 1 := by
    exact orderOf_dvd_iff_pow_eq_one.mp (by rw [Subgroup.orderOf_coe, hr])
  have hgen : Subgroup.zpowers (r : G) = (P : Subgroup G) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr r.property)
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hr]
    exact hP.1.le
  by_cases hα : α = 1
  · have hsC : (s : G) ∈ C := by
      have hk : s ∈ (P : Subgroup G).normalizerMonoidHom.ker := hα
      rwa [Subgroup.normalizerMonoidHom_ker] at hk
    let t : C := ⟨(s : G), hsC⟩
    have ht : orderOf t = 2 :=
      (Subgroup.orderOf_coe t).symm.trans ((Subgroup.orderOf_coe s).trans hs)
    have hC2 : 2 ∣ Nat.card C := ht ▸ orderOf_dvd_natCard t
    have hC7 := Subgroup.card_dvd_of_le (Subgroup.le_centralizer (H := (P : Subgroup G)))
    rw [show Nat.card (P : Subgroup G) = 7 from hP.1] at hC7
    have hC14 : 14 ∣ Nat.card C :=
      (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd hC2 hC7
    have hle := Subgroup.centralizer_le_normalizer (P : Set G)
    have heq := Subgroup.eq_of_le_of_card_ge hle (hH ▸ Nat.le_of_dvd (Nat.card_pos (α := C)) hC14)
    exact Or.inr (Or.inl (exists_normal_sylow_two_of_transfer P hG heq.ge))
  have hαpow : α ^ 2 = 1 := by
    change (P : Subgroup G).normalizerMonoidHom s ^ 2 = 1
    rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp (by rw [hs] : orderOf s ∣ 2), map_one]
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
    rw [show Nat.card K = 8 from hK, hH] at hd
    exact (by decide : ¬ 8 ∣ 14) hd
  have hτ : orderOf (c (r : G)) = 7 := orderOf_eq_prime (by rw [← map_pow, hrr, map_one]) hc
  have hσ : c (s : G) ^ 2 = 1 := by rw [← map_pow, hss, map_one]
  have hστ : MulAut.conj (c (s : G)) (c (r : G)) = (c (r : G))⁻¹ := by
    rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, hconj, map_inv]
  exact Or.inr (Or.inr ⟨K, c (r : G), c (s : G), hK, hτ, hσ, hστ⟩)

end Erdos1160
