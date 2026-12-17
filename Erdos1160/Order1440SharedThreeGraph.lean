module

public import Erdos1160.Order1440GraphCounting
import Erdos1160.Order1440GraphConnected
import Erdos1160.Order1440SharedThreeFixedPoints
public import Erdos1160.Order1440SharedThreeFiber
public import Mathlib.GroupTheory.Sylow

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Equiv.Option

/-!
# The commuting graph of the conjugates of a shared order-three subgroup
-/

@[expose] public section

open Equiv MulAction
open scoped Pointwise

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 3)]

omit [Fact (Nat.Prime 3)] in
/-- A Sylow three subgroup acts transitively on the other three Sylow three
subgroups when the four Sylow subgroups share a normal order-three subgroup. -/
private theorem sylow_three_moves_other_of_four (A : Subgroup G) [A.Normal]
    (hA : Nat.card A = 3) (hS : ∀ S : Sylow 3 G, Nat.card S = 9)
    (hfour : Nat.card (Sylow 3 G) = 4) (S T U : Sylow 3 G)
    (hT : T ≠ S) (hU : U ≠ S) : ∃ s : S, s • T = U := by
  classical
  let hAp : IsPGroup 3 A := IsPGroup.of_card (n := 1) hA
  let I := (S : Subgroup G) ⊓ (T : Subgroup G)
  have hIlt : I < (S : Subgroup G) := lt_of_le_of_ne inf_le_left fun he => by
    have hh : (S : Subgroup G) ≤ (T : Subgroup G) := by
      rw [← he]
      exact inf_le_right
    exact hT (Sylow.ext (Subgroup.eq_of_le_of_card_ge hh ((hS T).trans (hS S).symm).le).symm)
  have hIle : Nat.card I ≤ 3 := by
    have hlt := (Subgroup.card_lt_of_lt hIlt).trans_eq (hS S)
    have hd : Nat.card I ∣ 9 := hS S ▸ Subgroup.card_dvd_of_le
      (show I ≤ (S : Subgroup G) from inf_le_left)
    exact (show ∀ i : Fin 9, i.val ∣ 9 → i.val ≤ 3 by decide +kernel) ⟨_, hlt⟩ hd
  have hAI : A ≤ I := le_inf (hAp.le_sylow_of_normal S) (hAp.le_sylow_of_normal T)
  have hI : I = A := (Subgroup.eq_of_le_of_card_ge hAI (hA.symm ▸ hIle)).symm
  let K := stabilizer (S : Subgroup G) T
  have hK : K = A.subgroupOf (S : Subgroup G) := by
    ext s
    change (s : G) • T = T ↔ (s : G) ∈ A
    rw [Sylow.smul_eq_iff_mem_normalizer]
    have he : (S : Subgroup G) ⊓ Subgroup.normalizer (T : Set G) = A :=
      (S.isPGroup'.inf_normalizer_sylow T).trans hI
    rw [← he]
    exact ⟨fun h => ⟨s.property, h⟩, fun h => h.2⟩
  have hKcard : Nat.card K = 3 := by
    rw [hK, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hAp.le_sylow_of_normal S)).toEquiv, hA]
  have hindex : K.index = 3 := by
    have hp := K.card_mul_index
    rw [hKcard, hS S] at hp
    omega
  have horbit : Nat.card (orbit (S : Subgroup G) T) = 3 := by
    rw [Nat.card_congr (orbitEquivQuotientStabilizer (S : Subgroup G) T), ← K.index_eq_card, hindex]
  let e : orbit (S : Subgroup G) T → {R : Sylow 3 G // R ≠ S} := fun R => ⟨R.val, by
    obtain ⟨s, hs⟩ := mem_orbit_iff.mp R.property
    have hfix : (s : G) • S = S :=
      Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer s.property)
    intro he
    exact hT ((MulAction.toPerm (s : G)).injective ((hs.trans he).trans hfix.symm))⟩
  have he : Function.Injective e := fun x y he =>
    Subtype.ext (congrArg (fun R : {R : Sylow 3 G // R ≠ S} => R.val) he)
  have hcard : Nat.card {R : Sylow 3 G // R ≠ S} = 3 := by
    have hh := Nat.card_congr (Equiv.optionSubtypeNe S)
    rw [Finite.card_option, hfour] at hh
    omega
  have hs := ((Nat.bijective_iff_injective_and_card e).mpr ⟨he, horbit.trans hcard.symm⟩).2
  obtain ⟨R, hR⟩ := hs ⟨U, hU⟩
  obtain ⟨s, hs⟩ := mem_orbit_iff.mp R.property
  exact ⟨s, hs.trans (congrArg Subtype.val hR)⟩

variable (G) in
local instance subgroupConjugationAction : MulAction G (Subgroup G) :=
  MulAction.compHom _ MulAut.conj

private def order1440ConjugateGraph (D : Subgroup G) : SimpleGraph (orbit G D) where
  Adj x y := x ≠ y ∧ (y.val : Subgroup G) ≤ Subgroup.centralizer (x.val : Set G)
  symm := ⟨fun _ _ h => ⟨h.1.symm, Subgroup.le_centralizer_iff.mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Finite G] [Fact (Nat.Prime 3)] in
private theorem order1440ConjugateGraph_smul (D : Subgroup G) (g : G) (x y : orbit G D) :
    (order1440ConjugateGraph D).Adj (g • x) (g • y) ↔ (order1440ConjugateGraph D).Adj x y := by
  change (g • x ≠ g • y ∧ y.val.map (MulAut.conj g).toMonoidHom ≤
      Subgroup.centralizer (x.val.map (MulAut.conj g).toMonoidHom : Set G)) ↔ _
  refine and_congr ((MulAction.toPerm g).injective.ne_iff) ?_
  constructor
  · intro h a ha b hb
    let f := MulAut.conj g
    have hh := Subgroup.mem_centralizer_iff.mp (h ⟨a, ha, rfl⟩) (f b) ⟨b, hb, rfl⟩
    change f b * f a = f a * f b at hh
    exact f.injective ((map_mul f b a).trans (hh.trans (map_mul f a b).symm))
  · intro h
    rintro _ ⟨a, ha, rfl⟩ b ⟨c, hc, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg ((MulAut.conj g).toMonoidHom) (h ha c hc)

omit [Finite G] [Fact (Nat.Prime 3)] in
private theorem card_conjugate_order_three {D : Subgroup G} (hD : Nat.card D = 3)
    (x : orbit G D) : Nat.card (x.val : Subgroup G) = 3 := by
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp x.property
  change D.map (MulAut.conj g).toMonoidHom = x.val at hg
  rw [← hg, Subgroup.card_map_of_injective (MulAut.conj g).injective, hD]

private theorem order_three_smul_eq_iff_centralizes {D : Subgroup G} (hD : Nat.card D = 3)
    {t : G} (ht : orderOf t = 3) (hgen : Subgroup.zpowers t = D)
    (x : orbit G D) : t • x = x ↔ (x.val : Subgroup G) ≤ Subgroup.centralizer (D : Set G) := by
  let E := x.val
  let Z := Subgroup.centralizer (E : Set G)
  have hE : Nat.card E = 3 := card_conjugate_order_three hD x
  let : IsCyclic E := isCyclic_of_prime_card hE
  let : Finite (MulAut E) := Finite.of_injective (fun e : MulAut E => (e : E → E))
    DFunLike.coe_injective
  have hA : Nat.card (MulAut E) = 2 := by rw [IsCyclic.card_mulAut, hE]; decide
  have hequiv : t • x = x ↔ t ∈ Subgroup.normalizer (E : Set G) := by
    constructor
    · intro h
      exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr (congrArg Subtype.val h)
    · intro h
      exact Subtype.ext (Subgroup.mem_normalizer_iff_map_conj_eq.mp h)
  rw [hequiv, Subgroup.le_centralizer_iff]
  change t ∈ Subgroup.normalizer (E : Set G) ↔ D ≤ Z
  rw [← hgen, Subgroup.zpowers_le]
  refine ⟨fun h => ?_, fun h => Subgroup.centralizer_le_normalizer _ h⟩
  let a : Subgroup.normalizer (E : Set G) := ⟨t, h⟩
  have ha : orderOf a = 3 := (Subgroup.orderOf_coe a).symm.trans ht
  have hd₃ := (orderOf_map_dvd E.normalizerMonoidHom a).trans (dvd_of_eq ha)
  have hd₂ := (orderOf_dvd_natCard (E.normalizerMonoidHom a)).trans (dvd_of_eq hA)
  have hk : a ∈ E.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr
    (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd hd₃ hd₂)))
  rwa [Subgroup.normalizerMonoidHom_ker] at hk

omit [Finite G] [Fact (Nat.Prime 3)] in
private theorem order1440_conjugateGraph_local_of_base (D : Subgroup G)
    (x0 : orbit G D)
    (htrans : ∀ x y : orbit G D, ∃ g : G, g • x = y)
    (hlocal : ∀ a b c d : (order1440ConjugateGraph D).neighborSet x0, a ≠ b → c ≠ d →
      ∃ g : G, g • x0 = x0 ∧ g • a.val = c.val ∧ g • b.val = d.val) :
    GraphLocalTwoTransitive (H := G) (order1440ConjugateGraph D) := by
  intro x a b c d hab hcd
  let Γ := order1440ConjugateGraph D
  obtain ⟨g, hg⟩ := htrans x0 x
  let e : Γ.neighborSet x0 ≃ Γ.neighborSet x := (MulAction.toPerm g).subtypeEquiv (by
    intro y
    change Γ.Adj x0 y ↔ Γ.Adj x (g • y)
    rw [← hg]
    exact (order1440ConjugateGraph_smul D g x0 y).symm)
  obtain ⟨k, hk₀, hk₁, hk₂⟩ := hlocal (e.symm a) (e.symm b) (e.symm c) (e.symm d)
    (e.symm.injective.ne hab) (e.symm.injective.ne hcd)
  have he (p : Γ.neighborSet x) : g • (e.symm p).val = p.val :=
    congrArg Subtype.val (e.apply_symm_apply p)
  refine ⟨g * k * g⁻¹, ?_, ?_, ?_⟩
  · rw [← hg, mul_smul, inv_smul_smul, mul_smul, hk₀]
  · rw [← he a, mul_smul, inv_smul_smul, mul_smul, hk₁, he]
  · rw [← he b, mul_smul, inv_smul_smul, mul_smul, hk₂, he]

/-- The action on conjugates of a shared line excludes normalizer order 72
in a simple group of order 1440. -/
theorem simple_order1440_no_shared_three_normalizer_seventy_two [IsSimpleGroup G]
    (hG : Nat.card G = 1440) {P R : Sylow 3 G} (hPR : P ≠ R)
    (D : Subgroup G) (hD : Nat.card D = 3)
    (hDP : D ≤ (P : Subgroup G)) (hDR : D ≤ (R : Subgroup G))
    (hN : Nat.card (Subgroup.normalizer (D : Set G)) = 72) : False := by
  classical
  let X := orbit G D
  let : Fintype X := Fintype.ofFinite _
  let x0 : X := ⟨D, mem_orbit_self D⟩
  let Γ := order1440ConjugateGraph D
  let C := Subgroup.centralizer (D : Set G)
  let A := D.subgroupOf C
  let N := Subgroup.normalizer (D : Set G)
  let : IsCyclic D := isCyclic_of_prime_card hD
  let : IsMulCommutative D := IsCyclic.isMulCommutative
  have hDC : D ≤ C := D.le_centralizer
  let : A.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hDC).mpr
    (Subgroup.centralizer_le_normalizer _)
  have hA : Nat.card A = 3 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDC).toEquiv).trans hD
  have hAp : IsPGroup 3 A := IsPGroup.of_card (n := 1) hA
  have hC : Nat.card C = 36 ∨ Nat.card C = 72 := by
    have hc := order1440_centralizer_card_of_shared_three D hD
    rw [hN] at hc
    change Nat.card C = 72 ∨ 2 * Nat.card C = 72 at hc
    omega
  have hSyl := order1440_card_sylow_three_of_shared_three_centralizer hG hPR D hDP hDR hC
  have hNstab : stabilizer G D = N := by
    ext g
    exact Subgroup.mem_normalizer_iff_map_conj_eq.symm
  have hX : Nat.card X = 20 := by
    have hi := N.card_mul_index
    rw [hN, hG] at hi
    rw [Nat.card_coe_set_eq, ← index_stabilizer, hNstab]
    omega
  have htrans (x y : X) : ∃ g : G, g • x = y := by
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp x.property
    obtain ⟨k, hk⟩ := mem_orbit_iff.mp y.property
    refine ⟨k * g⁻¹, Subtype.ext ?_⟩
    change (k * g⁻¹) • x.val = y.val
    rw [← hg, mul_smul, inv_smul_smul, hk]
  have hact (g : G) (x y : X) := order1440ConjugateGraph_smul D g x y
  have hCfix (g : C) : (g : G) • x0 = x0 := Subtype.ext
    (Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.centralizer_le_normalizer _ g.property))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := D) 3 (by rw [hD])
  let t : G := z
  have ht : orderOf t = 3 := (Subgroup.orderOf_coe z).trans hz
  have htD : t ∈ D := z.property
  have htPow : t ^ 3 = 1 := ht ▸ pow_orderOf_eq_one t
  have hgen : Subgroup.zpowers t = D := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr htD)
    rw [Nat.card_zpowers, ht, hD]
  let f := MulAction.toPermHom G X
  let u := f t
  have huPow : u ^ 3 = 1 := by rw [show u = f t from rfl, ← map_pow, htPow, map_one]
  let Y := Function.fixedPoints u
  let Z := {y : Y // y.val ≠ x0}
  have hfix₀ (y : X) : t • y = y ↔ y = x0 ∨ Γ.Adj x0 y := by
    rw [order_three_smul_eq_iff_centralizes hD ht hgen]
    change (y.val : Subgroup G) ≤ C ↔ y = x0 ∨ (x0 ≠ y ∧ (y.val : Subgroup G) ≤ C)
    by_cases he : y = x0
    · subst y
      exact ⟨fun _ => Or.inl rfl, fun _ => hDC⟩
    · exact ⟨fun h => Or.inr ⟨Ne.symm he, h⟩, fun h => (h.resolve_left he).2⟩
  let y0 : Y := ⟨x0, (hfix₀ x0).mpr (Or.inl rfl)⟩
  obtain ⟨hZC, hS, q, hq, hfiber⟩ := order1440_shared_three_fixed_incidence hG D hD hDP t ht htD
  let B (y : Z) : Subgroup C := y.val.val.val.subgroupOf C
  have hB (y : Z) : Nat.card (B y) = 3 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hZC y)).toEquiv).trans
      (card_conjugate_order_three hD y.val.val)
  have hBi : Function.Injective B := by
    intro y y' h
    have he := Subgroup.subgroupOf_inj.mp h
    rw [inf_eq_left.mpr (hZC y), inf_eq_left.mpr (hZC y')] at he
    exact Subtype.ext (Subtype.ext (Subtype.ext he))
  have hBne (y : Z) : B y ≠ A := by
    intro h
    have he := Subgroup.subgroupOf_inj.mp h
    rw [inf_eq_left.mpr (hZC y), inf_eq_left.mpr hDC] at he
    exact y.property (Subtype.ext he)
  let S0 : Sylow 3 C := default
  let F := {y : Z // q y = S0}
  have hF : Nat.card F ≤ 3 := by
    let Sn := (S0 : Subgroup C)
    have hAS : A ≤ Sn := hAp.le_sylow_of_normal S0
    have hBS (y : F) : B y.val ≤ Sn := (hq y.val S0).mp y.property
    let b : Option F → Subgroup Sn := fun i => i.elim (A.subgroupOf Sn) (fun y => (B y.val).subgroupOf Sn)
    have hb (i : Option F) : Nat.card (b i) = 3 := by
      cases i with
      | none => exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAS).toEquiv).trans hA
      | some y => exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hBS y)).toEquiv).trans (hB y.val)
    have hbi : Function.Injective b := by
      rintro (_ | y) (_ | y') h
      · rfl
      · have he := Subgroup.subgroupOf_inj.mp h
        rw [inf_eq_left.mpr hAS, inf_eq_left.mpr (hBS y')] at he
        exact (hBne y'.val he.symm).elim
      · have he := Subgroup.subgroupOf_inj.mp h
        rw [inf_eq_left.mpr (hBS y), inf_eq_left.mpr hAS] at he
        exact (hBne y.val he).elim
      · have he := Subgroup.subgroupOf_inj.mp h
        rw [inf_eq_left.mpr (hBS y), inf_eq_left.mpr (hBS y')] at he
        exact congrArg some (Subtype.ext (hBi he))
    have h := card_order_three_family_le_four (hS S0) b hb hbi
    rw [Finite.card_option] at h
    omega
  let : Fintype (Sylow 3 C) := Fintype.ofFinite _
  have hZ : Nat.card Z = 4 * Nat.card F := calc
    _ = Nat.card (Σ S : Sylow 3 C, {y : Z // q y = S}) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv q)).symm
    _ = ∑ S : Sylow 3 C, Nat.card {y : Z // q y = S} := Nat.card_sigma
    _ = _ := by
      rw [Finset.sum_congr rfl (fun S _ => hfiber S S0), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Fintype.card_eq_nat_card, hSyl]
      rfl
  have hYZ : Nat.card Y = Nat.card Z + 1 := by
    have e : {y : Y // y ≠ y0} ≃ Z := Equiv.subtypeEquivRight fun y =>
      Subtype.val_injective.ne_iff.symm
    exact ((Nat.card_congr (Equiv.optionSubtypeNe y0)).symm.trans Finite.card_option).trans
      (congrArg (fun n : ℕ => n + 1) (Nat.card_congr e))
  have hXft : Fintype.card X = 20 := by rw [Fintype.card_eq_nat_card, hX]
  have hcount : Nat.card Y = 20 - u.cycleType.card * 3 := by
    have hc := Perm.card_fixedPoints u
    rw [← Nat.card_eq_fintype_card (α := Function.fixedPoints u), hXft,
      Perm.cycleType_of_pow_prime_eq_one huPow, Multiset.sum_replicate, nsmul_eq_mul] at hc
    exact hc
  have hbound := u.sum_cycleType_le
  rw [hXft, Perm.cycleType_of_pow_prime_eq_one huPow, Multiset.sum_replicate, nsmul_eq_mul] at hbound
  change u.cycleType.card * 3 ≤ 20 at hbound
  have hF1 : Nat.card F = 1 := by omega
  have hqbij : Function.Bijective q := by
    have h1 (S : Sylow 3 C) : Nat.card {y : Z // q y = S} = 1 := (hfiber S S0).trans hF1
    have hu (S : Sylow 3 C) := Nat.card_eq_one_iff_unique.mp (h1 S)
    constructor
    · intro y z h
      exact congrArg Subtype.val ((hu (q z)).1.elim ⟨y, h⟩ ⟨z, rfl⟩)
    · intro S
      obtain ⟨y⟩ := (hu S).2
      exact ⟨y.val, y.property⟩
  let e : Γ.neighborSet x0 ≃ Z := {
    toFun := fun a => ⟨⟨a.val, (hfix₀ a.val).mpr (Or.inr a.property)⟩,
      fun h => a.property.1 h.symm⟩
    invFun := fun y => ⟨y.val.val, ((hfix₀ y.val.val).mp y.val.property).resolve_left y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let q' := e.trans (Equiv.ofBijective q hqbij)
  have hdegree₀ : Nat.card (Γ.neighborSet x0) = 4 := (Nat.card_congr q').trans hSyl
  have hdeg (x : X) : Nat.card (Γ.neighborSet x) = 4 := by
    obtain ⟨g, hg⟩ := htrans x x0
    exact (Nat.card_congr ((MulAction.toPerm g).subtypeEquiv (fun y => by
      change Γ.Adj x y ↔ Γ.Adj x0 (g • y)
      rw [← hg]
      exact (hact g x y).symm))).trans hdegree₀
  have hneighbor (g : C) (a : Γ.neighborSet x0) : Γ.Adj x0 ((g : G) • a.val) := by
    have ha : Γ.Adj x0 a.val := a.property
    simpa only [hCfix g] using (hact (g : G) x0 a.val).mpr ha
  have hequiv (g : C) (a : Γ.neighborSet x0) :
      q' ⟨(g : G) • a.val, hneighbor g a⟩ = g • q' a := by
    change q (e ⟨(g : G) • a.val, hneighbor g a⟩) = g • q (e a)
    apply (hq _ _).mpr
    have haC : a.val.val ≤ C := a.property.2
    change (MulAut.conj (g : G) • a.val.val).subgroupOf C ≤ (g • q (e a) : Sylow 3 C).toSubgroup
    rw [← Subgroup.conj_smul_subgroupOf haC g, Sylow.coe_subgroup_smul]
    exact Subgroup.map_mono ((hq (e a) _).mp rfl)
  have hlocal₀ (a b c d : Γ.neighborSet x0) (hab : a ≠ b) (hcd : c ≠ d) :
      ∃ g : G, g • x0 = x0 ∧ g • a.val = c.val ∧ g • b.val = d.val := by
    obtain ⟨k, hk⟩ := exists_smul_eq C (q' a) (q' c)
    have hb : k • q' b ≠ q' c := by
      rw [← hk]
      exact (MulAction.toPerm k).injective.ne (q'.injective.ne hab.symm)
    obtain ⟨s, hs⟩ := sylow_three_moves_other_of_four A hA hS hSyl (q' c) (k • q' b) (q' d)
      hb (q'.injective.ne hcd.symm)
    let g : C := (s : C) * k
    have hsc : (s : C) • q' c = q' c :=
      Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer s.property)
    have ha' : q' ⟨(g : G) • a.val, hneighbor g a⟩ = q' c := by
      rw [hequiv, show g • q' a = _ from mul_smul (s : C) k (q' a), hk, hsc]
    have hb' : q' ⟨(g : G) • b.val, hneighbor g b⟩ = q' d := by
      rw [hequiv, show g • q' b = _ from mul_smul (s : C) k (q' b)]
      exact hs
    exact ⟨g, hCfix g, congrArg Subtype.val (q'.injective ha'),
      congrArg Subtype.val (q'.injective hb')⟩
  have htri₀ (a b : Γ.neighborSet x0) : ¬ Γ.Adj a.val b.val := by
    intro hab
    have hBa := IsPGroup.of_card (p := 3) (n := 1) (hB (e a))
    have hBb := IsPGroup.of_card (p := 3) (n := 1) (hB (e b))
    have hc : B (e b) ≤ Subgroup.centralizer (B (e a) : Set C) := by
      intro z hz w hw
      apply Subtype.ext
      exact Subgroup.mem_centralizer_iff.mp (hab.2 hz) w.val hw
    obtain ⟨S, hS⟩ := (hBa.to_sup_of_normal_right' hBb
      ((Subgroup.le_centralizer_iff.mp hc).trans (Subgroup.centralizer_le_normalizer _))).exists_le_sylow
    have ha := (hq (e a) S).mpr (le_sup_left.trans hS)
    have hb := (hq (e b) S).mpr (le_sup_right.trans hS)
    exact hab.1 (congrArg Subtype.val (q'.injective (ha.trans hb.symm)))
  have htri (x y z : X) (hxy : Γ.Adj x y) (hxz : Γ.Adj x z) : ¬ Γ.Adj y z := by
    obtain ⟨g, hg⟩ := htrans x x0
    have hy : Γ.Adj x0 (g • y) := hg ▸ (hact g x y).mpr hxy
    have hz' : Γ.Adj x0 (g • z) := hg ▸ (hact g x z).mpr hxz
    exact fun h => htri₀ ⟨g • y, hy⟩ ⟨g • z, hz'⟩ ((hact g y z).mpr h)
  have hfix (x : X) : ∃ s : G, s ^ 3 = 1 ∧
      ∀ y : X, s • y = y ↔ y = x ∨ Γ.Adj x y := by
    obtain ⟨g, hg⟩ := htrans x0 x
    refine ⟨MulAut.conj g t, by rw [← map_pow, htPow, map_one], fun y => ?_⟩
    change (g * t * g⁻¹) • y = y ↔ _
    rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul g, hfix₀, inv_smul_eq_iff, hg]
    have ha := hact g x0 (g⁻¹ • y)
    rw [smul_inv_smul, hg] at ha
    rw [← ha]
  exact no_simple_order1440_of_local_graph Γ hG hX
    (connected_of_order1440_transitive_four_regular_graph Γ hG hX hact htrans hdeg)
    hact htrans hdeg htri (order1440_conjugateGraph_local_of_base D x0 htrans hlocal₀) hfix

end Erdos1160

/-- info: 'Erdos1160.simple_order1440_no_shared_three_normalizer_seventy_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simple_order1440_no_shared_three_normalizer_seventy_two
