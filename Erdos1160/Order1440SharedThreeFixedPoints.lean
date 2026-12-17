module

public import Erdos1160.Order720SharedThreeNormalizer

import all Erdos1160.Order720SharedThreeFixedPoints
import all Erdos1160.Order1260SimpleDivisors

/-!
# Fixed points of shared order-three subgroups at order 1440
-/

@[expose] public section

open Equiv MulAction
open scoped Pointwise

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 3)]

private theorem order1440_card_sylow_three (hG : Nat.card G = 1440) (P : Sylow 3 G) :
    Nat.card P = 9 :=
  (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 160) hG (by decide)).1

private theorem order1440_sylow_three_le_centralizer (hG : Nat.card G = 1440)
    (D : Subgroup G) (P : Sylow 3 G) (hDP : D ≤ (P : Subgroup G)) :
    (P : Subgroup G) ≤ Subgroup.centralizer (D : Set G) := by
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq
    (p := 3) (order1440_card_sylow_three hG P)
  exact Subgroup.le_centralizer_iff.mp (hDP.trans P.le_centralizer)

/-- The centralizer of an order-three subgroup has index one or two in its normalizer. -/
theorem order1440_centralizer_card_of_shared_three (D : Subgroup G) (hD : Nat.card D = 3) :
    Nat.card (Subgroup.centralizer (D : Set G)) = Nat.card (Subgroup.normalizer (D : Set G)) ∨
      2 * Nat.card (Subgroup.centralizer (D : Set G)) = Nat.card (Subgroup.normalizer (D : Set G)) := by
  let : Finite (MulAut D) := Finite.of_injective
    (fun e : MulAut D => (e : D → D)) DFunLike.coe_injective
  let f := D.normalizerMonoidHom
  have hd := f.range.card_subgroup_dvd_card
  rw [card_mulAut_of_card_three D hD] at hd
  have he := Subgroup.card_ker_mul_card_range f
  rw [show f.ker = _ from Subgroup.normalizerMonoidHom_ker D,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (D : Set G))).toEquiv] at he
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with hr | hr <;> rw [hr] at he <;> omega

/-- The two Sylow three subgroups containing the line remain distinct in its centralizer. -/
theorem order1440_card_sylow_three_of_shared_three_centralizer (hG : Nat.card G = 1440)
    {P R : Sylow 3 G} (hPR : P ≠ R) (D : Subgroup G)
    (hDP : D ≤ (P : Subgroup G)) (hDR : D ≤ (R : Subgroup G))
    (hC : Nat.card (Subgroup.centralizer (D : Set G)) = 36 ∨
      Nat.card (Subgroup.centralizer (D : Set G)) = 72) :
    Nat.card (Sylow 3 (Subgroup.centralizer (D : Set G))) = 4 :=
  card_sylow_three_of_centralizer _ hC (order1440_card_sylow_three hG P) hPR
    (order1440_sylow_three_le_centralizer hG D P hDP)
    (order1440_sylow_three_le_centralizer hG D R hDR)

private theorem order1440_four_dvd_card_sylow_three_of_centralizer (hG : Nat.card G = 1440)
    {P R : Sylow 3 G} (hPR : P ≠ R) (D : Subgroup G)
    (hDP : D ≤ (P : Subgroup G)) (hDR : D ≤ (R : Subgroup G))
    (hC : Nat.card (Subgroup.centralizer (D : Set G)) = 72 ∨
      Nat.card (Subgroup.centralizer (D : Set G)) = 144) :
    4 ∣ Nat.card (Sylow 3 (Subgroup.centralizer (D : Set G))) := by
  let C := Subgroup.centralizer (D : Set G)
  let S := P.subtype (order1440_sylow_three_le_centralizer hG D P hDP)
  let T := R.subtype (order1440_sylow_three_le_centralizer hG D R hDR)
  have hS : Nat.card S = 9 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (order1440_sylow_three_le_centralizer hG D P hDP)).toEquiv).trans
      (order1440_card_sylow_three hG P)
  have hp := S.card_mul_index
  rw [hS] at hp
  have hi : S.index ∣ 16 := by
    rcases hC with h | h
    · rw [h] at hp
      rw [show S.index = 8 by omega]
      decide
    · rw [h] at hp
      rw [show S.index = 16 by omega]
  have hdiv := S.card_dvd_index.trans hi
  have hpos : 1 < Nat.card (Sylow 3 C) := Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨S, T, fun h => hPR (Sylow.subtype_injective h)⟩⟩
  have hmod := card_sylow_modEq_one 3 C
  have ht : ∀ n : Fin 17, n.val ∣ 16 → 1 < n.val → n.val ≡ 1 [MOD 3] →
      4 ∣ n.val := by decide +kernel
  exact ht ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdiv)⟩ hdiv hpos hmod

/-- Each fixed conjugate other than the chosen line determines a Sylow three
subgroup of the centralizer, and the fibers have equal size. -/
theorem order1440_shared_three_fixed_incidence (hG : Nat.card G = 1440) {P : Sylow 3 G}
    (D : Subgroup G) (hD : Nat.card D = 3) (hDP : D ≤ (P : Subgroup G))
    (t : G) (ht : orderOf t = 3) (htD : t ∈ D) :
    letI : MulAction G (Subgroup G) := MulAction.compHom _ MulAut.conj
    let X := orbit G D
    let f := MulAction.toPermHom G X
    let x0 : X := ⟨D, mem_orbit_self D⟩
    let C := Subgroup.centralizer (D : Set G)
    let Y := Function.fixedPoints (f t)
    let Z := {y : Y // y.val ≠ x0}
    (∀ y : Z, y.val.val.val ≤ C) ∧ (∀ S : Sylow 3 C, Nat.card S = 9) ∧
      ∃ q : Z → Sylow 3 C,
        (∀ y S, q y = S ↔ y.val.val.val.subgroupOf C ≤ (S : Subgroup C)) ∧
          (∀ S S', Nat.card {y : Z // q y = S} = Nat.card {y : Z // q y = S'}) := by
  classical
  let : IsCyclic D := isCyclic_of_prime_card hD
  let : IsMulCommutative D := IsCyclic.isMulCommutative
  let C := Subgroup.centralizer (D : Set G)
  have hDC : D ≤ C := D.le_centralizer
  have hPC := order1440_sylow_three_le_centralizer hG D P hDP
  let S0 := P.subtype hPC
  have hCard (S : Sylow 3 C) : Nat.card S = 9 :=
    (Nat.card_congr (S.equiv S0).toEquiv).trans
      ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv).trans
        (order1440_card_sylow_three hG P))
  let : MulAction G (Subgroup G) := MulAction.compHom _ MulAut.conj
  let X := orbit G D
  let f : G →* Perm X := MulAction.toPermHom G X
  let x0 : X := ⟨D, mem_orbit_self D⟩
  have hstab {g : G} {H : Subgroup G} : g • H = H ↔ g ∈ Subgroup.normalizer (H : Set G) :=
    Subgroup.mem_normalizer_iff_map_conj_eq.symm
  have hXcard (x : X) : Nat.card (x.val : Subgroup G) = 3 := by
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp x.property
    change D.map (MulAut.conj g).toMonoidHom = x.val at hg
    rw [← hg, Subgroup.card_map_of_injective (MulAut.conj g).injective]
    exact hD
  have hgen : Subgroup.zpowers t = D := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr htD)
    rw [Nat.card_zpowers, ht, hD]
  let u := f t
  let Y := Function.fixedPoints u
  let y0 : Y := ⟨x0, Subtype.ext (hstab.mpr (D.le_normalizer htD))⟩
  have hYC (y : Y) : (y.val.val : Subgroup G) ≤ C := by
    let H : Subgroup G := y.val.val
    have hH : Nat.card H = 3 := hXcard y.val
    have hN' : t ∈ Subgroup.normalizer (H : Set G) :=
      hstab.mp (congrArg Subtype.val y.property)
    let : Finite (MulAut H) := Finite.of_injective
      (fun e : MulAut H => (e : H → H)) DFunLike.coe_injective
    let a : Subgroup.normalizer (H : Set G) := ⟨t, hN'⟩
    have ha : orderOf a = 3 := (Subgroup.orderOf_coe a).symm.trans ht
    have hd3 : orderOf (H.normalizerMonoidHom a) ∣ 3 :=
      (orderOf_map_dvd H.normalizerMonoidHom a).trans (dvd_of_eq ha)
    have hd2 : orderOf (H.normalizerMonoidHom a) ∣ 2 :=
      (orderOf_dvd_natCard _).trans (dvd_of_eq (card_mulAut_of_card_three H hH))
    have hak : a ∈ H.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr
      (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd hd3 hd2)))
    have haC : t ∈ Subgroup.centralizer (H : Set G) := by
      rwa [Subgroup.normalizerMonoidHom_ker] at hak
    apply Subgroup.le_centralizer_iff.mp
    rw [← hgen]
    exact Subgroup.zpowers_le.mpr haC
  let Z := {y : Y // y.val ≠ x0}
  let D' := D.subgroupOf C
  let : D'.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hDC).mpr
    (Subgroup.centralizer_le_normalizer _)
  have hD' : Nat.card D' = 3 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDC).toEquiv).trans hD
  have hD'p : IsPGroup 3 D' := IsPGroup.of_card (p := 3) (n := 1) hD'
  let B (y : Z) : Subgroup C := (y.val.val.val : Subgroup G).subgroupOf C
  have hB (y : Z) : Nat.card (B y) = 3 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hYC y.val)).toEquiv).trans (hXcard y.val.val)
  have hBne (y : Z) : B y ≠ D' := by
    intro he
    have hm := congrArg (fun H : Subgroup C => H.map C.subtype) he
    change ((y.val.val.val : Subgroup G).subgroupOf C).map C.subtype =
      (D.subgroupOf C).map C.subtype at hm
    rw [Subgroup.map_subgroupOf_eq_of_le (hYC y.val), Subgroup.map_subgroupOf_eq_of_le hDC] at hm
    exact y.property (Subtype.ext hm)
  have hrep (y : Z) : ∃ S : Sylow 3 C, B y ≤ (S : Subgroup C) := by
    obtain ⟨S, h⟩ := (hD'p.to_sup_of_normal_left (IsPGroup.of_card (p := 3) (n := 1) (hB y))).exists_le_sylow
    exact ⟨S, le_sup_right.trans h⟩
  let q (y : Z) : Sylow 3 C := (hrep y).choose
  have hq0 (y : Z) : B y ≤ (q y : Subgroup C) := (hrep y).choose_spec
  have hjoin (y : Z) (S : Sylow 3 C) (h : B y ≤ (S : Subgroup C)) :
      D' ⊔ B y = (S : Subgroup C) := by
    let J := D' ⊔ B y
    have hJS : J ≤ (S : Subgroup C) := sup_le (hD'p.le_sylow_of_normal S) h
    by_contra hne
    have hlt := (Subgroup.card_lt_of_lt (lt_of_le_of_ne hJS hne)).trans_eq (hCard S)
    have hdiv : Nat.card J ∣ 9 := hCard S ▸ Subgroup.card_dvd_of_le hJS
    have hsmall : ∀ i : Fin 9, i.val ∣ 9 → i.val ≤ 3 := by decide +kernel
    have hle := hsmall ⟨Nat.card J, hlt⟩ hdiv
    have hDJ : D' = J := Subgroup.eq_of_le_of_card_ge le_sup_left (by rw [hD']; exact hle)
    have hBD : B y ≤ D' := by rw [hDJ]; exact le_sup_right
    exact hBne y (Subgroup.eq_of_le_of_card_ge hBD (by rw [hB, hD']))
  have hq (y : Z) (S : Sylow 3 C) : q y = S ↔ B y ≤ (S : Subgroup C) := by
    constructor
    · rintro rfl
      exact hq0 y
    · intro h
      exact Sylow.ext ((hjoin y (q y) (hq0 y)).symm.trans (hjoin y S h))
  have hcomm (g : C) : Commute t (g : G) :=
    Subgroup.mem_centralizer_iff.mp g.property t htD
  let actY (g : C) : Perm Y := (f (g : G)).subtypeEquiv (fun x => by
    have hh : u (f (g : G) x) = f (g : G) (u x) :=
      congrArg (fun a : Perm X => a x) ((hcomm g).map f).eq
    change u x = x ↔ u (f (g : G) x) = f (g : G) x
    rw [hh, (f (g : G)).injective.eq_iff])
  have hy0 (g : C) : actY g y0 = y0 := by
    apply Subtype.ext
    apply Subtype.ext
    exact hstab.mpr (Subgroup.centralizer_le_normalizer _ g.property)
  let actZ (g : C) : Perm Z := (actY g).subtypeEquiv (fun y => by
    have he : y.val = x0 ↔ y = y0 :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    have he' : (actY g y).val = x0 ↔ actY g y = y0 :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [ne_eq, ne_eq, he, he']
    conv_rhs => rw [← hy0 g]
    rw [(actY g).injective.eq_iff])
  have hmap (g : C) (y : Z) : B (actZ g y) = MulAut.conj g • B y := by
    exact (Subgroup.conj_smul_subgroupOf (hYC y.val) g).symm
  have hcompat (g : C) (y : Z) (S : Sylow 3 C) :
      q y = S ↔ q (actZ g y) = g • S := by
    rw [hq, hq, hmap, Sylow.coe_subgroup_smul]
    change _ ↔ (B y).map (MulAut.conj g).toMonoidHom ≤
      (S : Subgroup C).map (MulAut.conj g).toMonoidHom
    exact (Subgroup.map_le_map_iff_of_injective (MulAut.conj g).injective).symm
  have hfiber (S : Sylow 3 C) : Nat.card {y : Z // q y = S} = Nat.card {y : Z // q y = S0} := by
    obtain ⟨g, hg⟩ := exists_smul_eq C S0 S
    have he (y : Z) : q y = S0 ↔ q (actZ g y) = S := by
      rw [← hg]
      exact hcompat g y S0
    exact (Nat.card_congr ((actZ g).subtypeEquiv he)).symm
  exact ⟨fun y => hYC y.val, hCard, q, hq, fun S S' => (hfiber S).trans (hfiber S').symm⟩

variable [IsSimpleGroup G]

/-- A shared order-three subgroup cannot have normalizer of order 144 in a
simple group of order 1440. -/
theorem simple_order1440_no_shared_three_normalizer_one_hundred_forty_four
    (hG : Nat.card G = 1440) {P R : Sylow 3 G} (hPR : P ≠ R)
    (D : Subgroup G) (hD : Nat.card D = 3)
    (hDP : D ≤ (P : Subgroup G)) (hDR : D ≤ (R : Subgroup G))
    (hN : Nat.card (Subgroup.normalizer (D : Set G)) = 144) : False := by
  classical
  let N := Subgroup.normalizer (D : Set G)
  let C := Subgroup.centralizer (D : Set G)
  have hC : Nat.card C = 72 ∨ Nat.card C = 144 := by
    rcases order1440_centralizer_card_of_shared_three D hD with h | h
    · exact Or.inr (h.trans hN)
    · change 2 * Nat.card C = Nat.card N at h
      change Nat.card N = 144 at hN
      exact Or.inl (by omega)
  have hSyl := order1440_four_dvd_card_sylow_three_of_centralizer hG hPR D hDP hDR hC
  let : MulAction G (Subgroup G) := MulAction.compHom _ MulAut.conj
  let X := orbit G D
  let : Fintype X := Fintype.ofFinite X
  let f : G →* Perm X := MulAction.toPermHom G X
  let x0 : X := ⟨D, mem_orbit_self D⟩
  have hstab {g : G} {H : Subgroup G} : g • H = H ↔ g ∈ Subgroup.normalizer (H : Set G) :=
    Subgroup.mem_normalizer_iff_map_conj_eq.symm
  have hNstab : stabilizer G D = N := by
    ext g
    exact hstab
  have hX : Fintype.card X = 10 := by
    have hi := N.card_mul_index
    rw [hN, hG] at hi
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← index_stabilizer, hNstab]
    omega
  have hfker : f.ker ≤ N := by
    intro g hg
    apply hstab.mp
    exact congrArg (fun u : Perm X => (u x0).val) (MonoidHom.mem_ker.mp hg)
  have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker).resolve_right (fun h => by
      have htop : N = ⊤ := top_le_iff.mp (h ▸ hfker)
      have hhN : Nat.card N = 144 := hN
      rw [htop, Subgroup.card_top, hG] at hhN
      omega))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := D) 3 (by rw [hD])
  let t : G := z
  have ht : orderOf t = 3 := (Subgroup.orderOf_coe z).trans hz
  have htD : t ∈ D := z.property
  let u := f t
  have hup : u ^ 3 = 1 := by rw [show u = f t from rfl, ← map_pow, ← ht, pow_orderOf_eq_one, map_one]
  let Y := Function.fixedPoints u
  let y0 : Y := ⟨x0, Subtype.ext (hstab.mpr (D.le_normalizer htD))⟩
  let Z := {y : Y // y.val ≠ x0}
  obtain ⟨_, _, q, _, hfiber⟩ := order1440_shared_three_fixed_incidence hG D hD hDP t ht htD
  let S0 : Sylow 3 C := default
  let : Fintype (Sylow 3 C) := Fintype.ofFinite _
  have hZ : Nat.card Z = Nat.card (Sylow 3 C) * Nat.card {y : Z // q y = S0} := calc
    _ = Nat.card (Σ S : Sylow 3 C, {y : Z // q y = S}) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv q)).symm
    _ = ∑ S : Sylow 3 C, Nat.card {y : Z // q y = S} := Nat.card_sigma
    _ = _ := by
      rw [Finset.sum_congr rfl (fun S _ => hfiber S S0), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Fintype.card_eq_nat_card]
      rfl
  have hZdiv : 4 ∣ Nat.card Z := by
    rw [hZ]
    exact dvd_mul_of_dvd_left hSyl _
  have hYZ : Nat.card Y = Nat.card Z + 1 := by
    have e : {y : Y // y ≠ y0} ≃ Z := Equiv.subtypeEquivRight fun y => by
      exact ⟨fun h he => h (Subtype.ext he), fun h he => h (congrArg Subtype.val he)⟩
    exact ((Nat.card_congr (Equiv.optionSubtypeNe y0)).symm.trans Finite.card_option).trans
      (congrArg (fun n : ℕ => n + 1) (Nat.card_congr e))
  have hcount : Nat.card Y = 10 - u.cycleType.card * 3 := by
    have hc := Perm.card_fixedPoints u
    rw [← Nat.card_eq_fintype_card (α := Function.fixedPoints u), hX,
      Perm.cycleType_of_pow_prime_eq_one hup, Multiset.sum_replicate, nsmul_eq_mul] at hc
    exact hc
  have hbound := u.sum_cycleType_le
  rw [hX, Perm.cycleType_of_pow_prime_eq_one hup, Multiset.sum_replicate, nsmul_eq_mul] at hbound
  change u.cycleType.card * 3 ≤ 10 at hbound
  obtain ⟨j, hj⟩ := hZdiv
  have hsupp : u.support.card = 9 := by
    rw [← u.sum_cycleType, Perm.cycleType_of_pow_prime_eq_one hup, Multiset.sum_replicate, nsmul_eq_mul]
    change u.cycleType.card * 3 = 9
    omega
  have hcomm (g : C) : Commute t (g : G) :=
    Subgroup.mem_centralizer_iff.mp g.property t htD
  let W := Subgroup.centralizer ({u} : Set (Perm X))
  let s : W →* ℤˣ := Perm.sign.comp W.subtype
  let v : C →* W := (f.comp C.subtype).codRestrict W (fun g =>
    Subgroup.mem_centralizer_singleton_iff.mpr ((hcomm g).symm.map f))
  have hgt : 2 < Nat.card G := by rw [hG]; decide
  let w : C →* s.ker := v.codRestrict s.ker (fun g => sign_eq_one_of_simple_of_two_lt_card hgt f g)
  have hw : Function.Injective w := fun g h he =>
    Subtype.ext (hf (congrArg (fun z : s.ker => (z.val : Perm X)) he))
  have hd := Subgroup.card_dvd_of_injective w hw
  rw [show Nat.card s.ker = 81 from card_even_centralizer_of_three_support_nine hX hup hsupp] at hd
  rcases hC with h | h
  · exact (by decide : ¬ 72 ∣ 81) (h ▸ hd)
  · exact (by decide : ¬ 144 ∣ 81) (h ▸ hd)

end Erdos1160

/-- info: 'Erdos1160.simple_order1440_no_shared_three_normalizer_one_hundred_forty_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simple_order1440_no_shared_three_normalizer_one_hundred_forty_four
