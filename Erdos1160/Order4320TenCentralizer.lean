module

public import Erdos1160.InvertedFiveClassBound
public import Erdos1160.ThirtySixFiveLargeTwo
import Erdos1160.External.Burnside.ClassSum
import all Erdos1160.Order1040InvolutionIncidence
import all Erdos1160.Order1040InvolutionCentralizers
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1260SimpleDivisors

@[expose] public section

open Subgroup MulAction Equiv
open scoped IsMulCommutative

namespace Erdos1160

private theorem order4320_unique_local_involution {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (P : Sylow 5 G) (hP : Nat.card P = 5)
    (hC : Nat.card (centralizer (P : Set G)) = 10) :
    ∃ t : G, orderOf t = 2 ∧ t ∈ centralizer (P : Set G) ∧
      Nat.card {x : G // IsConj t x ∧ x ∈ centralizer (P : Set G)} = 1 := by
  classical
  let C := centralizer (P : Set G)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 (hC ▸ (by decide : 2 ∣ 10))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 5 (by rw [hP])
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : IsMulCommutative P := (inferInstance : IsCyclic P).isMulCommutative
  have hPC : P.toSubgroup ≤ C := by
    intro a ha
    exact mem_centralizer_iff.mpr (fun b hb => congrArg Subtype.val (mul_comm (⟨b,hb⟩ : P) ⟨a,ha⟩))
  let w : C := ⟨z.val, hPC z.property⟩
  have hw : orderOf w = 5 := (Subgroup.orderOf_coe w).symm.trans ((Subgroup.orderOf_coe z).trans hz)
  have hcomm : Commute w t := Subtype.ext (mem_centralizer_iff.mp t.property z.val z.property)
  have hgen := hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hw,ht]; decide)
  let : IsCyclic C := isCyclic_of_orderOf_eq_card (w * t) (by rw [hgen,hw,ht]; exact hC.symm)
  let : Fintype C := Fintype.ofFinite _
  have htwo : 2 ∣ Fintype.card C := by rw [← Nat.card_eq_fintype_card,hC]; decide
  have hsize := IsCyclic.card_orderOf_eq_totient (α := C) htwo
  have hU : Nat.card {a : C // orderOf a = 2} = 1 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.totient_two] using hsize
  have htg : orderOf t.val = 2 := (Subgroup.orderOf_coe t).trans ht
  refine ⟨t.val, htg, t.property, ?_⟩
  let Y := {x : G // IsConj t.val x ∧ x ∈ centralizer (P : Set G)}
  let f (x : Y) : {a : C // orderOf a = 2} := ⟨⟨x.val,x.property.2⟩,
    (Subgroup.orderOf_coe (⟨x.val,x.property.2⟩ : C)).symm.trans ((order1040_conj_orderOf x.property.1).trans htg)⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun a => a.val.val) h)
  have hle := Nat.card_le_card_of_injective f hi
  have : Nonempty Y := ⟨⟨t.val,IsConj.refl _,t.property⟩⟩
  have hpos := Nat.card_pos (α := Y)
  rw [hU] at hle
  change Nat.card Y = 1
  omega

private theorem card_centralizing_sylows_eq {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 5)]
    (t : G) (P : Sylow 5 G) (ht : t ∈ centralizer (P : Set G)) :
    Nat.card {Q : Sylow 5 G // t ∈ centralizer (Q : Set G)} =
      Nat.card (Sylow 5 (centralizer ({t} : Set G))) := by
  let C := centralizer ({t} : Set G)
  let U := {Q : Sylow 5 G // t ∈ centralizer (Q : Set G)}
  let f (Q : U) : Sylow 5 C := Q.val.subtype ((sylow_le_involution_centralizer_iff Q.val t).mpr Q.property)
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (Sylow.subtype_injective h)
  have hs : Function.Surjective f := by
    intro Q
    let hPC := (sylow_le_involution_centralizer_iff P t).mpr ht
    obtain ⟨c, hc⟩ := exists_smul_eq C (P.subtype hPC) Q
    have hct : MulAut.conj c.val t = t := by
      change c.val * t * c.val⁻¹ = t
      rw [mem_centralizer_singleton_iff.mp c.property, mul_assoc, mul_inv_cancel, mul_one]
    have hQt := (order1040_centralizer_move c.val t P).mp ht
    rw [hct] at hQt
    refine ⟨⟨c.val • P, hQt⟩, ?_⟩
    rw [Sylow.smul_subtype] at hc
    exact hc
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

theorem false_of_simple_order4320_five_centralizer_ten {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 5)] (hG : Nat.card G = 4320) (hn : Nat.card (Sylow 5 G) = 216)
    (P : Sylow 5 G) (hcent : Nat.card (centralizer (P : Set G)) = 10) : False := by
  classical
  have hP (Q : Sylow 5 G) : Nat.card Q = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 864) hG (by decide)).1
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 20 := by
    have h := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer,hn,hG] at h
    change Nat.card (normalizer (P : Set G)) = 20
    omega
  obtain ⟨t,ht,htP,hlocal⟩ := order4320_unique_local_involution P (hP P) hcent
  let C := centralizer ({t} : Set G)
  let X := Sylow 5 G
  let U := {Q : Sylow 5 G // t ∈ centralizer (Q : Set G)}
  let F := fixedBy X t
  let A := {x : G | IsConj t x ∧ x ∈ normalizer (P : Set G)}
  have h := card_conjugate_relation_mul_card_centralizer
    (fun (x : G) (Q : Sylow 5 G) => x ∈ centralizer (Q : Set G)) order1040_centralizer_move t P
  rw [hlocal,one_mul,P.stabilizer_eq_normalizer] at h
  change Nat.card C = Nat.card U * Nat.card N at h
  rw [hN] at h
  have ha1 := card_sylow_modEq_one 5 C
  rw [← card_centralizing_sylows_eq t P htP] at ha1
  change Nat.card U % 5 = 1 % 5 at ha1
  have hsquare : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hmod := card_fixedBy_sylow_modEq_one_of_centralizes P (hP P) htP
  let : Fintype X := Fintype.ofFinite _
  let f := MulAction.toPermHom G X
  have hs := sign_eq_one_of_simple_of_two_lt_card (G := G) (by rw [hG];decide) f t
  have hh := card_fixedPoints_modEq_four_of_sign_eq_one (f t) (by rw [← map_pow,hsquare,map_one]) hs
  have hm : Nat.card F ≡ Nat.card X [MOD 4] := by
    change Nat.card (Function.fixedPoints (f t)) ≡ Nat.card X [MOD 4]
    simpa only [Nat.card_eq_fintype_card] using hh
  change Nat.card F % 5 = 1 % 5 at hmod
  change Nat.card F % 4 = Nat.card (Sylow 5 G) % 4 at hm
  rw [hn] at hm
  have h16 : 16 ≤ Nat.card F := by omega
  have hlt := order1040_simple_fixedBy_sylow_lt (p := 5) (t := t)
    (fun he => by simp [he] at ht) (by rw [hn];decide)
  rw [hn] at hlt
  change Nat.card F < 216 at hlt
  have hUF : Nat.card U ≤ Nat.card F := by
    let g (q : U) : F := ⟨q.val,mem_fixedBy.mpr (Sylow.smul_eq_iff_mem_normalizer.mpr
      (centralizer_le_normalizer _ q.property))⟩
    exact Nat.card_le_card_of_injective g (fun _ _ he => Subtype.ext (congrArg (fun z : F => z.val) he))
  have hCdiv := hG ▸ C.card_subgroup_dvd_card
  have ha : Nat.card U ∣ 216 := by
    change Nat.card C ∣ 4320 at hCdiv
    rw [h, Nat.mul_comm] at hCdiv
    exact (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 20) (show 20 * Nat.card U ∣ 20 * 216 from hCdiv))
  have htable : ∀ a ∈ (216 : ℕ).divisors, a % 5 = 1 → a < 216 → a = 1 ∨ a = 6 ∨ a = 36 := by decide +kernel
  have hh := htable (Nat.card U) (Nat.mem_divisors.mpr ⟨ha,by decide⟩) ha1 (lt_of_le_of_lt hUF hlt)
  rcases hh with he | he | he
  · have hnc := card_conjugate_relation_mul_card_centralizer
      (fun (x : G) (Q : Sylow 5 G) => x ∈ normalizer (Q : Set G)) order1040_normalizer_move t P
    have hfix : {Q : Sylow 5 G | t ∈ normalizer (Q : Set G)} = F :=
      Set.ext fun _ => Sylow.smul_eq_iff_mem_normalizer.symm
    change Nat.card A * Nat.card C = Nat.card ({Q : Sylow 5 G | t ∈ normalizer (Q : Set G)} : Set (Sylow 5 G)) * Nat.card (stabilizer G P) at hnc
    rw [hfix,P.stabilizer_eq_normalizer] at hnc
    change Nat.card A * Nat.card C = Nat.card F * Nat.card N at hnc
    rw [h,he,hN] at hnc
    have hDis : Disjoint A (P : Set G) := Set.disjoint_left.mpr fun x hx hxP => by
      have hd := P.toSubgroup.orderOf_dvd_natCard hxP
      rw [order1040_conj_orderOf hx.1,ht,hP] at hd
      exact (by decide : ¬ 2 ∣ 5) hd
    have hsub : A ∪ (P : Set G) ⊆ (N : Set G) := by
      rintro x (hx | hx)
      · exact hx.2
      · exact le_normalizer hx
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_union_eq hDis, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hle
    change Nat.card A + Nat.card P ≤ Nat.card N at hle
    rw [hP,hN] at hle
    omega
  · have hh := normalized_fives_mul_four_le_centralized_add_class t hsquare hP
    change 4 * Nat.card F ≤ 4 * Nat.card U + Nat.card (ConjClasses.mk t).carrier at hh
    have hc := ConjClasses.nat_card_carrier_mul_card_centralizer t
    change Nat.card (ConjClasses.mk t).carrier * Nat.card C = Nat.card G at hc
    rw [h,he,hG] at hc
    omega
  · rw [he] at h
    have hidx := C.card_mul_index
    rw [h,hG] at hidx
    have hi : C.index = 6 := by omega
    have hneq : C ≠ ⊤ := by intro heq; rw [heq,Subgroup.index_top] at hi; omega
    have hcore : C.normalCore = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal C.normalCore).resolve_right
        (fun h => hneq (top_le_iff.mp (h ▸ C.normalCore_le)))
    let g := MulAction.toPermHom G (G ⧸ C)
    have hginj : Function.Injective g :=
      (MonoidHom.ker_eq_bot_iff g).mp (C.normalCore_eq_ker.symm.trans hcore)
    have hle := Nat.card_le_card_of_injective g hginj
    rw [hG,Nat.card_perm,← C.index_eq_card,hi] at hle
    exact (by decide : ¬ 4320 ≤ Nat.factorial 6) hle

end Erdos1160
