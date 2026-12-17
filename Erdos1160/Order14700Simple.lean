module

public import Erdos1160.Order14700LineGeometry
public import Erdos1160.RegularSylowComplement
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.OrderOneThousandEightInvolutionIncidence
import all Erdos1160.Order1680SimpleNormalizers

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.SeedFourteen

private theorem five_dvd_fixed_seven {G : Type} [Group G] [Finite G] [Fact (Nat.Prime 5)]
    [Fact (Nat.Prime 7)] (R : Subgroup G) (hR : Nat.card R = 5) (t : G)
    (hc : t ∈ centralizer (R : Set G)) (hN : ∀ S : Sylow 7 G, ¬5 ∣ Nat.card (normalizer (S : Set G))) :
    5 ∣ Nat.card (fixedBy (Sylow 7 G) t) := by
  let F : SubMulAction R (Sylow 7 G) :=
    ⟨fixedBy (Sylow 7 G) t, fun a {S} hS => by
      apply mem_fixedBy.mpr
      change t • ((a : G) • S) = (a : G) • S
      rw [← mul_smul, ← mem_centralizer_iff.mp hc a a.property, mul_smul, mem_fixedBy.mp hS]⟩
  have hnone : fixedPoints R F = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro S hS
    have hh : S.val ∈ fixedPoints R (Sylow 7 G) := mem_fixedPoints.mpr fun a =>
      congrArg Subtype.val (mem_fixedPoints.mp hS a)
    have hle := R.sylow_mem_fixedPoints_iff.mp hh
    exact hN S.val (hR ▸ card_dvd_of_le hle)
  have hp : IsPGroup 5 R := IsPGroup.of_card (n := 1) (by simpa using hR)
  have hm := hp.card_modEq_card_fixedPoints F
  rw [hnone,Nat.card_coe_set_eq,Set.ncard_empty] at hm
  exact Nat.modEq_zero_iff_dvd.mp hm

theorem gWith_order14700_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 14700 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 14700 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ (by decide : 2 ∣ 14700))
      rw [hG] at h
      omega
    obtain ⟨R,hR,hN⟩ := order14700_five_line hG hns
    obtain ⟨h50,hti⟩ := order14700_seven_lines hG hns
    let N := normalizer (R : Set G)
    let : IsCyclic R := isCyclic_of_prime_card (p := 5) hR
    have ha : Nat.card (MulAut R) = 4 := by rw [IsCyclic.card_mulAut,hR]; decide
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (hN ▸ (by decide : 3 ∣ 150))
    let t : G := x.val
    have ht : orderOf t = 3 := (Subgroup.orderOf_coe x).trans hx
    have hc : t ∈ centralizer (R : Set G) := by
      let f := R.normalizerMonoidHom
      have h3 := orderOf_map_dvd f x
      have h4 := orderOf_dvd_natCard (f x)
      rw [hx] at h3
      rw [ha] at h4
      have hh : orderOf (f x) = 1 := Nat.eq_one_of_dvd_coprimes (by decide : (3 : ℕ).Coprime 4) h3 h4
      have he : x ∈ f.ker := orderOf_eq_one_iff.mp hh
      change x ∈ R.normalizerMonoidHom.ker at he
      rw [normalizerMonoidHom_ker] at he
      exact he
    let F := fixedBy (Sylow 7 G) t
    have hd : 5 ∣ Nat.card F := five_dvd_fixed_seven R hR t hc fun S => by
      have h := (normalizer (S : Set G)).card_mul_index
      rw [← S.card_eq_index_normalizer,h50,hG] at h
      have h294 : Nat.card (normalizer (S : Set G)) = 294 := by omega
      rw [h294]; decide
    have hlt := order1040_simple_fixedBy_sylow_lt (p := 7) (show t ≠ 1 by rintro h; rw [h,orderOf_one] at ht; omega)
      (h50 ▸ (by decide : 1 < 50))
    rw [h50] at hlt
    have hp : IsPGroup 3 (zpowers t) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers,ht,pow_one])
    have hmod := hp.card_modEq_card_fixedPoints (Sylow 7 G)
    rw [fixedPoints_zpowers_eq_fixedBy,h50] at hmod
    change 50 % 3 = Nat.card F % 3 at hmod
    let : Nontrivial F := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u,v,hne⟩ := exists_pair_ne F
    have hne' : u.val ≠ v.val := fun h => hne (Subtype.ext h)
    have h49 := (sylow_card_index_of_card_eq_prime_pow_mul u.val (a := 2) (k := 300) hG (by decide)).1
    obtain ⟨c,hc,hfix⟩ := fixed_sylows_of_regular_complement u.val v.val hne'.symm (hti _ _ hne')
      (by rw [h50,h49]; decide) (mem_fixedBy.mp u.property) (mem_fixedBy.mp v.property)
    rw [h49] at hc
    have htst : ∀ c ∈ (49 : ℕ).divisors, c + 1 < 50 → ¬5 ∣ c + 1 := by decide
    exact htst c (Nat.mem_divisors.mpr ⟨hc,by decide⟩) (hfix ▸ hlt) (hfix ▸ hd)
  simp [gWith,he]

end Erdos1160.SeedFourteen
