module

public import Erdos1160.Order15840SylowNormalizers
public import Erdos1160.Order3648Cosets
import all Erdos1160.SylowFourInvolutionFusion
import all Erdos1160.Order1040InvolutionIncidence
import all Erdos1160.Order2464And3432Solvable
import all Erdos1160.SylowSevenEvenAction
import all Erdos1160.Order1040SylowFixedPoints
import Erdos1160.FrattiniOrderTwoCentralizer

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.Order15840

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem fusion_in_twice_odd {H : Type*} [Group H] [Finite H] (hc : Nat.card H = 110)
    {u v : H} (hu : orderOf u = 2) (hv : orderOf v = 2) : IsConj u v := by
  let T : Sylow 2 H := default
  have hT : Nat.card T = 2 := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 55) hc (by decide)).1
  obtain ⟨a,ha⟩ := exists_conj_mem_sylow_two_of_orderOf_eq_two T hu
  obtain ⟨b,hb⟩ := exists_conj_mem_sylow_two_of_orderOf_eq_two T hv
  let x : T := ⟨MulAut.conj a u,ha⟩
  let y : T := ⟨MulAut.conj b v,hb⟩
  obtain ⟨z,_,hz⟩ := (Nat.card_eq_two_iff' (1 : T)).mp hT
  have hx : x ≠ 1 := by
    intro he
    have hh := (MulAut.conj a).orderOf_eq u
    rw [show MulAut.conj a u = 1 from congrArg Subtype.val he,orderOf_one,hu] at hh
    omega
  have hy : y ≠ 1 := by
    intro he
    have hh := (MulAut.conj b).orderOf_eq v
    rw [show MulAut.conj b v = 1 from congrArg Subtype.val he,orderOf_one,hv] at hh
    omega
  have he : (x : H) = (y : H) := congrArg Subtype.val ((hz x hx).trans (hz y hy).symm)
  have hux : IsConj u (x : H) := isConj_iff.mpr ⟨a,rfl⟩
  have hvy : IsConj v (y : H) := isConj_iff.mpr ⟨b,rfl⟩
  exact (he ▸ hux).trans hvy.symm

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem no_central_involution (hG : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 11 G) (t : normalizer (P : Set G)) (ht : orderOf t = 2) (hz : t ∈ center (normalizer (P : Set G))) : False := by
  classical
  let N := normalizer (P : Set G)
  let C := centralizer ({(t : G)} : Set G)
  have hN := (eleven hG hns P).2.2
  have htg : orderOf (t : G) = 2 := (Subgroup.orderOf_coe t).trans ht
  have hle : N ≤ C := fun x hx => mem_centralizer_singleton_iff.mpr (congrArg Subtype.val (mem_center_iff.mp hz ⟨x,hx⟩))
  have hc : C ≠ ⊤ := by
    intro he
    have htZ : (t : G) ∈ center G := mem_center_iff.mpr fun x =>
      mem_centralizer_singleton_iff.mp (show x ∈ C from he ▸ mem_top x)
    let : (zpowers (t : G)).Normal := normal_of_le_center (zpowers_le.mpr htZ)
    have hh := (Nat.card_zpowers (t : G)).trans htg
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (zpowers (t : G)) with h | h
    · rw [h,card_bot] at hh; omega
    · rw [h,card_top,hG] at hh; omega
  have he : N = C := le_antisymm hle (by
    by_contra! h
    exact hc ((maximal_eleven hG hns P).2 C (lt_of_le_not_ge hle h)))
  have hset : {x : G | IsConj (t : G) x ∧ x ∈ N} = {(t : G)} := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨hx,hxN⟩
      let u : N := ⟨x,hxN⟩
      have hu : orderOf u = 2 := (Subgroup.orderOf_coe u).symm.trans ((order1040_conj_orderOf hx).trans htg)
      obtain ⟨g,hg⟩ := isConj_iff.mp (fusion_in_twice_odd hN ht hu)
      have hc' := mem_center_iff.mp hz g
      have hh : (t : N) = u := by simpa only [hc',mul_inv_cancel_right] using hg
      exact (congrArg Subtype.val hh).symm
    · rintro (rfl : x = (t : G))
      exact ⟨IsConj.refl _,t.property⟩
  have hinc := card_sylow_fixedBy_mul_normalizer (t : G) P
  have ha : Nat.card {x : G // IsConj (t : G) x ∧ x ∈ normalizer (P : Set G)} = 1 := by
    change Nat.card {x : G | IsConj (t : G) x ∧ x ∈ N} = 1
    rw [hset]
    simp
  rw [ha,one_mul,show Nat.card C = 110 from he ▸ hN,hN] at hinc
  have hf := simple_involution_card_fixedBy_modEq_four (X := Sylow 11 G) (hG ▸ (by decide)) (htg ▸ pow_orderOf_eq_one (t : G))
  change Nat.card (fixedBy (Sylow 11 G) (t : G)) % 4 = Nat.card (Sylow 11 G) % 4 at hf
  rw [(eleven hG hns P).2.1] at hf
  omega

/-- The involutions fixing at least one Sylow eleven form one conjugacy class. -/
theorem conj_of_fixed_sylow (hG : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 11 G) {t u : G} (ht : orderOf t = 2) (hu : orderOf u = 2)
    (htP : t ∈ normalizer (P : Set G)) (Q : Sylow 11 G) (huQ : u ∈ normalizer (Q : Set G)) : IsConj t u := by
  let N := normalizer (P : Set G)
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G Q P
  have hx := hg ▸ (order1040_normalizer_move g u Q).mp huQ
  let a : N := ⟨t,htP⟩
  let b : N := ⟨MulAut.conj g u,hx⟩
  have h := fusion_in_twice_odd (eleven hG hns P).2.2 ((Subgroup.orderOf_coe a).symm.trans ht)
    ((Subgroup.orderOf_coe b).symm.trans (((MulAut.conj g).orderOf_eq u).trans hu))
  obtain ⟨v,hv⟩ := isConj_iff.mp h
  have h' : IsConj t (MulAut.conj g u) := isConj_iff.mpr ⟨v,congrArg Subtype.val hv⟩
  exact h'.trans (isConj_iff.mpr ⟨g,rfl⟩ : IsConj u (MulAut.conj g u)).symm

theorem exists_free_involution (hG : Nat.card G = 15840) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 11 G) {t : G} (ht : orderOf t = 2) (htP : t ∈ normalizer (P : Set G))
    (hinv : InvertsSubgroup t P.toSubgroup) (Q : Sylow 5 G) (h5 : Nat.card (Sylow 5 G) = 66 ∨ Nat.card (Sylow 5 G) = 396) :
    ∃ u : G, orderOf u = 2 ∧ u ∈ normalizer (Q : Set G) ∧ ∀ R : Sylow 11 G, u • R ≠ R := by
  classical
  let N := normalizer (Q : Set G)
  have hn : Nat.card N = 15840 / Nat.card (Sylow 5 G) := (five hG hns Q).2.2
  have h11 := eleven hG hns P
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  let a := Nat.card (fixedBy (Sylow 11 G) t)
  let b := Nat.card (fixedBy (Sylow 5 G) t)
  let c := Nat.card (centralizer ({t} : Set G))
  let k := Nat.card {x : G // IsConj t x ∧ x ∈ N}
  have ha : 0 < a := Nat.card_pos_iff.mpr ⟨⟨⟨P,mem_fixedBy.mpr (Sylow.smul_eq_iff_mem_normalizer.mpr htP)⟩⟩,inferInstance⟩
  have ha14 := card_fixedBy_sylow_le_of_inverts P h11.1 (by decide) hinv
  rw [h11.2.1] at ha14
  change a ≤ 14 at ha14
  have hinc := card_sylow_fixedBy_mul_normalizer t P
  rw [h11.2.2] at hinc
  have hc : ¬ 32 ∣ c := by
    intro h
    have hd : 32 ∣ a * 110 := hinc ▸ dvd_mul_of_dvd_right h _
    omega
  have hf := simple_involution_card_fixedBy_modEq_four (X := Sylow 5 G) (hG ▸ (by decide)) hsq
  change b % 4 = Nat.card (Sylow 5 G) % 4 at hf
  have hi := card_sylow_fixedBy_mul_normalizer t Q
  change k * c = b * Nat.card N at hi
  have h32 : 2 ^ 5 ∣ k * c := by
    rw [hi,hn]
    rcases h5 with h | h <;> rw [h] at hf ⊢ <;> omega
  have hk : 2 ∣ k := by
    by_contra h
    have hc2 := (Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp (fun he => h (even_iff_two_dvd.mp he)))).pow_left 5
    exact hc (hc2.dvd_of_dvd_mul_left h32)
  by_contra! hh
  have heq : {x : G | IsConj t x ∧ x ∈ N} = {x : G | orderOf x = 2 ∧ x ∈ N} := by
    ext x
    constructor
    · rintro ⟨h,hx⟩
      exact ⟨(order1040_conj_orderOf h).trans ht,hx⟩
    · rintro ⟨h,hx⟩
      obtain ⟨R,hr⟩ := hh x h hx
      exact ⟨conj_of_fixed_sylow hG hns P ht h htP R (Sylow.smul_eq_iff_mem_normalizer.mp hr),hx⟩
  let e : {x : G // orderOf x = 2 ∧ x ∈ N} ≃ {x : N // orderOf x = 2} :=
    { toFun := fun x => ⟨⟨x.val,x.property.2⟩,(Subgroup.orderOf_coe (⟨x.val,x.property.2⟩ : N)).symm.trans x.property.1⟩
      invFun := fun x => ⟨x.val.val,(Subgroup.orderOf_coe x.val).trans x.property,x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : 2 ∣ Nat.card N := by rw [hn]; rcases h5 with h | h <;> rw [h] <;> decide
  have ho := odd_card_involutions_of_even_card (G := N) h2
  have hcard : k = Nat.card {x : N // orderOf x = 2} := (congrArg (fun S : Set G => Nat.card S) heq).trans (Nat.card_congr e)
  rw [← hcard] at ho
  obtain ⟨j,hj⟩ := ho
  omega

end Erdos1160.Order15840
