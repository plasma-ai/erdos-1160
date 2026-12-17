module

public import Erdos1160.Order1040SimpleSylow

import Erdos1160.EvenInvolutionFixedPoints
import Erdos1160.PrimeCommutingOrbitFixedPoints
import Erdos1160.PrimeInvertingOrbitFixedPoints

/-!
# Fixed points of involutions on the odd Sylow subgroups at order 1040
-/

@[expose] public section

open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1160

/-- Conjugation by an element is inversion on a subgroup. -/
def InvertsSubgroup {G : Type*} [Group G] (t : G) (P : Subgroup G) : Prop :=
  ∀ x ∈ P, t * x * t⁻¹ = x⁻¹

private theorem prime_automorphism_eq_inv_of_square_eq_one {K : Type*} [Group K] [Finite K]
    {p : ℕ} [Fact p.Prime] (hK : Nat.card K = p) (a : MulAut K) (ha : a ^ 2 = 1)
    (hne : a ≠ 1) (x : K) : a x = x⁻¹ := by
  let : Fact (Nat.card K).Prime := ⟨hK.symm ▸ (Fact.out : p.Prime)⟩
  let : IsCyclic K := isCyclic_of_prime_card hK
  let : IsMulCommutative K := (inferInstance : IsCyclic K).isMulCommutative
  let D := a.toMonoidHom.eqLocus (MonoidHom.id K)
  have hD : D = ⊥ := D.eq_bot_or_eq_top_of_prime_card.resolve_right (fun he => by
    apply hne
    apply MulEquiv.ext
    intro y
    have hy : y ∈ D := he.symm ▸ Subgroup.mem_top y
    exact hy)
  have haa : a (a x) = x := by
    have h := DFunLike.congr_fun ha x
    rwa [pow_two, MulAut.mul_apply, MulAut.one_apply] at h
  have hx : x * a x ∈ D := by
    change a (x * a x) = x * a x
    rw [map_mul, haa, mul_comm]
  have hxone : x * a x = 1 := Subgroup.mem_bot.mp (hD ▸ hx)
  exact eq_inv_of_mul_eq_one_right hxone

/-- An involution normalizing a prime-order subgroup either centralizes it or inverts it. -/
theorem involution_centralizes_or_inverts_prime_subgroup {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Subgroup G) (hP : Nat.card P = p)
    {t : G} (ht : t ^ 2 = 1) (htN : t ∈ Subgroup.normalizer (P : Set G)) :
    t ∈ Subgroup.centralizer (P : Set G) ∨ InvertsSubgroup t P := by
  let f := P.normalizerMonoidHom
  let u : Subgroup.normalizer (P : Set G) := ⟨t, htN⟩
  by_cases he : f u = 1
  · left
    have hker : u ∈ P.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr he
    rwa [Subgroup.normalizerMonoidHom_ker] at hker
  · right
    intro x hx
    have hsq : u ^ 2 = 1 := Subtype.ext ht
    have hs : f u ^ 2 = 1 := by rw [← map_pow, hsq, map_one]
    exact congrArg Subtype.val
      (prime_automorphism_eq_inv_of_square_eq_one hP (f u) hs he ⟨x, hx⟩)

private theorem card_fixedPoints_sylow_self {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    Nat.card (fixedPoints (P : Subgroup G) (Sylow p G)) = 1 := by
  have he : fixedPoints (P : Subgroup G) (Sylow p G) = {P} := by
    ext Q
    rw [P.isPGroup'.sylow_mem_fixedPoints_iff, Set.mem_singleton_iff]
    exact ⟨fun h => Sylow.ext (P.is_maximal' Q.isPGroup' h), fun h => h ▸ le_rfl⟩
  simp [he]

private theorem card_fixedBy_sylow_le_of_inverts {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p) (hpodd : Odd p)
    {t : G} (ht : InvertsSubgroup t P) :
    Nat.card (fixedBy (Sylow p G) t) ≤ 1 + (Nat.card (Sylow p G) - 1) / p := by
  let X := Sylow p G
  let Ω := orbitRel.Quotient (P : Subgroup G) X
  let : Nonempty Ω := ⟨Quotient.mk'' P⟩
  have hinv (a : P) (U : X) : t • (a • U) = a⁻¹ • (t • U) := by
    change t • ((a : G) • U) = ((a : G)⁻¹) • (t • U)
    rw [← mul_smul, ← mul_smul, mul_inv_eq_iff_eq_mul.mp (ht a a.property)]
  have hle : Nat.card (fixedBy X t) ≤ Nat.card Ω :=
    card_fixedPoints_le_orbitQuotient_of_inverts (P := (P : Subgroup G))
      (hP.symm ▸ hpodd) (t • ·) hinv
  have hcard : Nat.card X = 1 + p * (Nat.card Ω - 1) :=
    card_eq_one_add_prime_mul_orbitQuotient_sub_one (Fact.out : p.Prime) hP
      (card_fixedPoints_sylow_self P)
  have he : 1 + (Nat.card X - 1) / p = Nat.card Ω := by
    rw [hcard, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
    have hp := Nat.card_pos (α := Ω)
    omega
  exact hle.trans_eq he.symm

private theorem card_fixedBy_sylow_modEq_one_of_centralizes {G : Type*}
    [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p)
    {t : G} (ht : t ∈ Subgroup.centralizer (P : Set G)) :
    Nat.card (fixedBy (Sylow p G) t) ≡ 1 [MOD p] := by
  have hcomm (a : P) (U : Sylow p G) : t • (a • U) = a • (t • U) := by
    change t • ((a : G) • U) = (a : G) • (t • U)
    rw [← mul_smul, ← mul_smul, Subgroup.mem_centralizer_iff.mp ht a a.property]
  exact card_fixedPoints_modEq_one_of_commutes (P := (P : Subgroup G)) hP
    (card_fixedPoints_sylow_self P) (t • ·) hcomm

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

omit [Finite G] in
private theorem order1040_simple_involution_card_fixedBy_modEq_four {X : Type*}
    [Finite X] [MulAction G X] (hG : Nat.card G = 1040) {t : G} (ht : t ^ 2 = 1) :
    Nat.card (fixedBy X t) ≡ Nat.card X [MOD 4] := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  let s := (Perm.sign (α := X)).comp f
  have hs : s.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal s.ker with hbot | htop
    · have hle := Nat.card_le_card_of_injective s ((MonoidHom.ker_eq_bot_iff s).mp hbot)
      rw [hG, Nat.card_eq_fintype_card, Fintype.card_units_int] at hle
      omega
    · exact htop
  have htker : t ∈ s.ker := hs.symm ▸ Subgroup.mem_top t
  have hsign : Perm.sign (f t) = 1 := MonoidHom.mem_ker.mp htker
  have hsq : f t ^ 2 = 1 := by rw [← map_pow, ht, map_one]
  have hm := card_fixedPoints_modEq_four_of_sign_eq_one (f t) hsq hsign
  change Nat.card (Function.fixedPoints (f t)) ≡ Nat.card X [MOD 4]
  simpa only [Nat.card_eq_fintype_card] using hm

private theorem order1040_simple_fixedBy_sylow_lt {p : ℕ} [Fact p.Prime]
    {t : G} (ht : t ≠ 1) (hn : 1 < Nat.card (Sylow p G)) :
    Nat.card (fixedBy (Sylow p G) t) < Nat.card (Sylow p G) := by
  let f := MulAction.toPermHom G (Sylow p G)
  have hker : f.ker = ⊥ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker).resolve_right
    intro he
    have hnfix (U V : Sylow p G) : U = V := by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G U V
      have hgker : g ∈ f.ker := he.symm ▸ Subgroup.mem_top g
      have hfg : f g = 1 := MonoidHom.mem_ker.mp hgker
      exact (congrArg (fun σ : Perm (Sylow p G) => σ U) hfg).symm.trans hg
    exact (not_le_of_gt hn) (Finite.card_le_one_iff_subsingleton.mpr ⟨hnfix⟩)
  have hnfix : ¬ ∀ U : Sylow p G, t • U = U := by
    intro hall
    have he : f t = 1 := Equiv.ext hall
    exact ht (Subgroup.mem_bot.mp (hker ▸ MonoidHom.mem_ker.mpr he))
  have hproper : fixedBy (Sylow p G) t ⊂ Set.univ := by
    apply Set.ssubset_univ_iff.mpr
    intro he
    apply hnfix
    intro U
    exact mem_fixedBy.mp (he.symm ▸ Set.mem_univ U)
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact Set.ncard_lt_ncard hproper

/-- Every involution normalizes a Sylow five subgroup, and it normalizes at most six. -/
theorem order1040_simple_card_fixedBy_sylow_five [Fact (Nat.Prime 5)] (hG : Nat.card G = 1040)
    {t : G} (ht : orderOf t = 2) :
    Nat.card (fixedBy (Sylow 5 G) t) = 2 ∨ Nat.card (fixedBy (Sylow 5 G) t) = 6 := by
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hne : t ≠ 1 := by intro he; simp [he] at ht
  have hn := order1040_simple_card_sylow_five hG
  have hm := order1040_simple_involution_card_fixedBy_modEq_four (X := Sylow 5 G) hG hsq
  rw [hn] at hm
  have hpos : 0 < Nat.card (fixedBy (Sylow 5 G) t) := by
    change Nat.card (fixedBy (Sylow 5 G) t) % 4 = 26 % 4 at hm
    omega
  obtain ⟨P⟩ := (Nat.card_pos_iff.mp hpos).1
  have htN : t ∈ Subgroup.normalizer (P.val : Set G) :=
    Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp P.property)
  have hP := (sylowFive_card_index_of_order1040 hG P.val).1
  rcases involution_centralizes_or_inverts_prime_subgroup (P.val : Subgroup G) hP hsq htN
    with htC | htI
  · have hmod := card_fixedBy_sylow_modEq_one_of_centralizes P.val hP htC
    have hlt := order1040_simple_fixedBy_sylow_lt hne (hn.symm ▸ (by decide : 1 < 26))
    rw [hn] at hlt
    change Nat.card (fixedBy (Sylow 5 G) t) % 5 = 1 % 5 at hmod
    change Nat.card (fixedBy (Sylow 5 G) t) % 4 = 26 % 4 at hm
    omega
  · have hle := card_fixedBy_sylow_le_of_inverts P.val hP (by decide) htI
    rw [hn] at hle
    change Nat.card (fixedBy (Sylow 5 G) t) % 4 = 26 % 4 at hm
    omega

/-- An involution centralizing a Sylow five subgroup normalizes exactly six. -/
theorem order1040_simple_card_fixedBy_sylow_five_of_centralizes [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1040) {t : G} (ht : orderOf t = 2) (P : Sylow 5 G)
    (htP : t ∈ Subgroup.centralizer (P : Set G)) : Nat.card (fixedBy (Sylow 5 G) t) = 6 := by
  have hm := card_fixedBy_sylow_modEq_one_of_centralizes P
    (sylowFive_card_index_of_order1040 hG P).1 htP
  change Nat.card (fixedBy (Sylow 5 G) t) % 5 = 1 % 5 at hm
  rcases order1040_simple_card_fixedBy_sylow_five hG ht with h | h <;> omega

/-- An involution in the normalizer of a Sylow thirteen subgroup normalizes exactly four. -/
theorem order1040_simple_card_fixedBy_sylow_thirteen [Fact (Nat.Prime 13)]
    (hG : Nat.card G = 1040) {t : G} (ht : orderOf t = 2) (P : Sylow 13 G)
    (htP : t ∈ Subgroup.normalizer (P : Set G)) : Nat.card (fixedBy (Sylow 13 G) t) = 4 := by
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hP := (sylowThirteen_card_index_of_order1040 hG P).1
  have hn := order1040_simple_card_sylow_thirteen hG
  have hmod := order1040_simple_involution_card_fixedBy_modEq_four (X := Sylow 13 G) hG hsq
  rw [hn] at hmod
  have hpos : 0 < Nat.card (fixedBy (Sylow 13 G) t) := Nat.card_pos_iff.mpr
    ⟨⟨⟨P, mem_fixedBy.mpr (Sylow.smul_eq_iff_mem_normalizer.mpr htP)⟩⟩, inferInstance⟩
  rcases involution_centralizes_or_inverts_prime_subgroup (P : Subgroup G) hP hsq htP
    with htC | htI
  · change t ∈ Subgroup.centralizer (P : Set G) at htC
    rw [order1040_simple_centralizer_sylow_thirteen hG P] at htC
    have hmem : t ∈ P := htC
    have hd := (P : Subgroup G).orderOf_dvd_natCard hmem
    rw [ht, hP] at hd
    exact ((by decide : ¬ 2 ∣ 13) hd).elim
  · have hle := card_fixedBy_sylow_le_of_inverts P hP (by decide) htI
    rw [hn] at hle
    change Nat.card (fixedBy (Sylow 13 G) t) % 4 = 40 % 4 at hmod
    omega

end Erdos1160

/-- info: 'Erdos1160.order1040_simple_card_fixedBy_sylow_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1040_simple_card_fixedBy_sylow_five

/-- info: 'Erdos1160.order1040_simple_card_fixedBy_sylow_thirteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1040_simple_card_fixedBy_sylow_thirteen
