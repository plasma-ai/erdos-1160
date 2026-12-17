module

public import Erdos1160.Order720SharedThreeNormalizer

import Erdos1160.NineCentralizer
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Equiv.Option

/-!
# Fixed points of the action on conjugate order-three subgroups
-/

@[expose] public section

open Equiv MulAction
open scoped Pointwise

namespace Erdos1160

private theorem card_even_centralizer_of_three_support_nine {X : Type*}
    [Fintype X] [DecidableEq X] (hX : Fintype.card X = 10) {u : Perm X}
    (hu : u ^ 3 = 1) (hsupp : u.support.card = 9) :
    Nat.card (Perm.sign.comp (Subgroup.centralizer ({u} : Set (Perm X))).subtype).ker = 81 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Z := Subgroup.centralizer ({u} : Set (Perm X))
  let s : Z →* ℤˣ := Perm.sign.comp Z.subtype
  change Nat.card s.ker = 81
  have ht := Perm.cycleType_of_pow_prime_eq_one hu
  have hsum := u.sum_cycleType
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul, hsupp] at hsum
  change u.cycleType.card * 3 = 9 at hsum
  have hsize : u.cycleType.card = 3 := by omega
  have htype : u.cycleType = Multiset.replicate 3 3 := by simpa only [hsize] using ht
  have hZ : Nat.card Z = 162 := by
    change Nat.card (Subgroup.centralizer {u}) = 162
    rw [Perm.nat_card_centralizer, hX, htype]
    norm_num [Multiset.replicate_succ, Nat.factorial]
  have hnot : ¬ Z ≤ alternatingGroup X := by
    intro h
    have h3 := (Perm.centralizer_le_alternating_iff.mp h).2.2 3
    rw [htype] at h3
    norm_num at h3
  obtain ⟨x, hx, hsx⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  let y : Z := ⟨x, hx⟩
  have hsy : s y ≠ 1 := fun h => hsx (Perm.mem_alternatingGroup.mpr h)
  have htwo : 2 ≤ Nat.card s.range := Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨⟨s y, ⟨y, rfl⟩⟩, 1, fun h => hsy (congrArg Subtype.val h)⟩⟩
  have hle : Nat.card s.range ≤ 2 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units_int] using s.range.card_le_card_group
  have hrange : Nat.card s.range = 2 := by omega
  have hmul := s.ker.card_mul_index
  rw [Subgroup.index_ker, hrange, hZ] at hmul
  omega

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] [Fact (Nat.Prime 3)]

omit [IsSimpleGroup G] in
private theorem card_mulAut_of_card_three (D : Subgroup G) (hD : Nat.card D = 3) :
    Nat.card (MulAut D) = 2 := by
  let : IsCyclic D := isCyclic_of_prime_card hD
  rw [IsCyclic.card_mulAut, hD]
  decide

omit [IsSimpleGroup G] in
private theorem card_centralizer_three_of_normalizer_seventy_two
    (D : Subgroup G) (hD : Nat.card D = 3)
    (hN : Nat.card (Subgroup.normalizer (D : Set G)) = 72) :
    Nat.card (Subgroup.centralizer (D : Set G)) = 36 ∨
      Nat.card (Subgroup.centralizer (D : Set G)) = 72 := by
  let : Finite (MulAut D) := Finite.of_injective
    (fun e : MulAut D => (e : D → D)) DFunLike.coe_injective
  let f := D.normalizerMonoidHom
  have hd := f.range.card_subgroup_dvd_card
  rw [card_mulAut_of_card_three D hD] at hd
  have he := Subgroup.card_ker_mul_card_range f
  rw [show f.ker = _ from Subgroup.normalizerMonoidHom_ker D,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (D : Set G))).toEquiv,
    hN] at he
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with hr | hr <;> rw [hr] at he <;> omega

omit [IsSimpleGroup G] in
private theorem card_sylow_three_of_centralizer
    (C : Subgroup G) (hC : Nat.card C = 36 ∨ Nat.card C = 72)
    {P R : Sylow 3 G} (hP : Nat.card P = 9) (hPR : P ≠ R)
    (hPC : (P : Subgroup G) ≤ C) (hRC : (R : Subgroup G) ≤ C) :
    Nat.card (Sylow 3 C) = 4 := by
  let S := P.subtype hPC
  let T := R.subtype hRC
  have hS : Nat.card S = 9 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv).trans hP
  have hp := S.card_mul_index
  rw [hS] at hp
  have hi : S.index ∣ 8 := by
    rcases hC with h | h
    · rw [h] at hp
      rw [show S.index = 4 by omega]
      decide
    · rw [h] at hp
      rw [show S.index = 8 by omega]
  have hdiv := S.card_dvd_index.trans hi
  have hpos : 1 < Nat.card (Sylow 3 C) := Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨S, T, fun h => hPR (Sylow.subtype_injective h)⟩⟩
  have hmod := card_sylow_modEq_one 3 C
  have ht : ∀ n : Fin 9, n.val ∣ 8 → 1 < n.val → n.val ≡ 1 [MOD 3] → n.val = 4 := by
    decide +kernel
  exact ht ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdiv)⟩ hdiv hpos hmod

/-- A shared order-three subgroup cannot have normalizer of order 72 in a
simple group of order 720. -/
theorem simple_order720_no_shared_three_normalizer_seventy_two
    (hG : Nat.card G = 720) {P R : Sylow 3 G} (hPR : P ≠ R)
    (D : Subgroup G) (hD : Nat.card D = 3)
    (hDP : D ≤ (P : Subgroup G)) (hDR : D ≤ (R : Subgroup G))
    (hN : Nat.card (Subgroup.normalizer (D : Set G)) = 72) : False := by
  classical
  let N := Subgroup.normalizer (D : Set G)
  let C := Subgroup.centralizer (D : Set G)
  have hC := card_centralizer_three_of_normalizer_seventy_two D hD hN
  have hPsize (Q : Sylow 3 G) : Nat.card Q = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 80) hG (by decide)).1
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (hPsize P)
  let : IsMulCommutative R := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (hPsize R)
  let : IsCyclic D := isCyclic_of_prime_card hD
  let : IsMulCommutative D := IsCyclic.isMulCommutative
  have hDC : D ≤ C := D.le_centralizer
  have hPC : (P : Subgroup G) ≤ C := Subgroup.le_centralizer_iff.mp (hDP.trans P.le_centralizer)
  have hRC : (R : Subgroup G) ≤ C := Subgroup.le_centralizer_iff.mp (hDR.trans R.le_centralizer)
  have hSyl := card_sylow_three_of_centralizer C hC (hPsize P) hPR hPC hRC
  let S0 := P.subtype hPC
  have hCard (S : Sylow 3 C) : Nat.card S = 9 :=
    (Nat.card_congr (S.equiv S0).toEquiv).trans
      ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv).trans (hPsize P))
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
  have hXcard (x : X) : Nat.card (x.val : Subgroup G) = 3 := by
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp x.property
    change D.map (MulAut.conj g).toMonoidHom = x.val at hg
    rw [← hg, Subgroup.card_map_of_injective (MulAut.conj g).injective]
    exact hD
  have hfker : f.ker ≤ N := by
    intro g hg
    apply hstab.mp
    exact congrArg (fun u : Perm X => (u x0).val) (MonoidHom.mem_ker.mp hg)
  have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker).resolve_right (fun h => by
      have htop : N = ⊤ := top_le_iff.mp (h ▸ hfker)
      have hhN : Nat.card N = 72 := hN
      rw [htop, Subgroup.card_top, hG] at hhN
      omega))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := D) 3 (by rw [hD])
  let t : G := z
  have ht : orderOf t = 3 := (Subgroup.orderOf_coe z).trans hz
  have htD : t ∈ D := z.property
  have hgen : Subgroup.zpowers t = D := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr htD)
    rw [Nat.card_zpowers, ht, hD]
  let u := f t
  have hup : u ^ 3 = 1 := by rw [show u = f t from rfl, ← map_pow, ← ht, pow_orderOf_eq_one, map_one]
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
  let Z := {y : Y // y ≠ y0}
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
    exact y.property (Subtype.ext (Subtype.ext hm))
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
    change y ≠ y0 ↔ actY g y ≠ y0
    refine ⟨fun h he => h ((actY g).injective (he.trans (hy0 g).symm)), ?_⟩
    intro h he
    exact h ((congrArg (actY g) he).trans (hy0 g)))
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
  let : Fintype (Sylow 3 C) := Fintype.ofFinite _
  have hZ : Nat.card Z = 4 * Nat.card {y : Z // q y = S0} := calc
    _ = Nat.card (Σ S : Sylow 3 C, {y : Z // q y = S}) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv q)).symm
    _ = ∑ S : Sylow 3 C, Nat.card {y : Z // q y = S} := Nat.card_sigma
    _ = _ := by
      simp only [hfiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card, hSyl]
      rfl
  have hYZ : Nat.card Y = Nat.card Z + 1 :=
    (Nat.card_congr (Equiv.optionSubtypeNe y0)).symm.trans Finite.card_option
  have hcount : Nat.card Y = 10 - u.cycleType.card * 3 := by
    have hc := Perm.card_fixedPoints u
    rw [← Nat.card_eq_fintype_card (α := Function.fixedPoints u), hX,
      Perm.cycleType_of_pow_prime_eq_one hup, Multiset.sum_replicate, nsmul_eq_mul] at hc
    exact hc
  have hbound := u.sum_cycleType_le
  rw [hX, Perm.cycleType_of_pow_prime_eq_one hup, Multiset.sum_replicate, nsmul_eq_mul] at hbound
  change u.cycleType.card * 3 ≤ 10 at hbound
  have hy1 : Nat.card Y = 1 := by omega
  have hsupp : u.support.card = 9 := by
    rw [← u.sum_cycleType, Perm.cycleType_of_pow_prime_eq_one hup, Multiset.sum_replicate, nsmul_eq_mul]
    change u.cycleType.card * 3 = 9
    omega
  let W := Subgroup.centralizer ({u} : Set (Perm X))
  let s : W →* ℤˣ := Perm.sign.comp W.subtype
  let v : C →* W := (f.comp C.subtype).codRestrict W (fun g =>
    Subgroup.mem_centralizer_singleton_iff.mpr ((hcomm g).symm.map f))
  let w : C →* s.ker := v.codRestrict s.ker (fun g => simple_order720_sign_eq_one hG f g)
  have hw : Function.Injective w := fun g h he =>
    Subtype.ext (hf (congrArg (fun z : s.ker => (z.val : Perm X)) he))
  have hd := Subgroup.card_dvd_of_injective w hw
  rw [show Nat.card s.ker = 81 from card_even_centralizer_of_three_support_nine hX hup hsupp] at hd
  rcases hC with h | h
  · exact (by decide : ¬ 36 ∣ 81) (h ▸ hd)
  · exact (by decide : ¬ 72 ∣ 81) (h ▸ hd)

end Erdos1160

/-- info: 'Erdos1160.simple_order720_no_shared_three_normalizer_seventy_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simple_order720_no_shared_three_normalizer_seventy_two
