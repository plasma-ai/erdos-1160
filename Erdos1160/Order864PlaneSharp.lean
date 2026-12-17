module

public import Erdos1160.NormalPrime
public import Erdos1160.Order864PlaneCount

import all Erdos1160.AbelianExtensionSylowCount
import Erdos1160.InvertingKernelSplit
import all Erdos1160.Order864PlaneCount
import Erdos1160.Order864PlaneActionRank
import Erdos1160.Order864PlaneActiveImage
import Erdos1160.Order864PlaneTrivialOdd
import all Erdos1160.OrderFourHundredThirtyTwoNineActions

/-!
# Extensions by the ternary plane with no invariant line
-/

@[expose] public section

open CategoryTheory
open scoped Pointwise

namespace Erdos1160

open PrimePresentation

set_option maxHeartbeats 1500000 in
/-- When the quotient has normal Sylow three, only extensions that split on
the Sylow three subgroup occur. The other quotients allow one relator digit. -/
theorem gWith_order864_plane_irreducible_fixed_quotient_le
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 96) (C : ℕ)
    (hC : ¬ HasNormalThree Q → 294912 ≤ C) :
    gWith (fun E => ¬ HasNormalThree E ∧ Nonempty (GroupExtension
      (FiniteGrp.of (Multiplicative (ZMod 3 × ZMod 3))) E Q)) 864 ≤ 4096 + C := by
  classical
  let : CommGroup Plane := inferInstanceAs (CommGroup (Multiplicative (ZMod 3 × ZMod 3)))
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨S, _, _⟩ := exists_plane_sylow_two
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  have hP : Nat.card P = 32 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 5) (k := 3) hQ (by decide)).1
  have hRpair := sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 32)
    (by simpa using hQ) (by decide)
  have hR : Nat.card R = 3 := hRpair.1
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := R) 3 (by rw [hR])
  have horder : orderOf (z : Q) = 3 := (Subgroup.orderOf_coe z).trans hz
  have hzp : Subgroup.zpowers (z : Q) = (R : Subgroup Q) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, horder, hR]
  have hgen : Subgroup.closure ((P : Set Q) ∪ {(z : Q)}) = ⊤ := by
    rw [Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, hzp]
    change Subgroup.closure ((P : Subgroup Q) : Set Q) ⊔ (R : Subgroup Q) = ⊤
    rw [Subgroup.closure_eq]
    apply Subgroup.eq_top_of_card_eq
    apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _)
    rw [hQ]
    exact Nat.lcm_dvd (hP ▸ Subgroup.card_dvd_of_le le_sup_left)
      (hR ▸ Subgroup.card_dvd_of_le le_sup_right)
  let : Finite (MulAut Plane) :=
    Finite.of_injective (fun f : MulAut Plane => (f : Plane → Plane)) DFunLike.coe_injective
  let : Finite (Q →* MulAut Plane) :=
    Finite.of_injective (fun f : Q →* MulAut Plane => (f : Q → MulAut Plane)) DFunLike.coe_injective
  let : Finite (P →* S) := Finite.of_injective (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  let A : Set (Q →* MulAut Plane) :=
    {φ | (∀ x : P, φ x ∈ (S : Subgroup (MulAut Plane))) ∧
      ∀ L : Subgroup Plane, Nat.card L = 3 → ¬ ∀ (q : Q) (x : Plane), x ∈ L → φ q x ∈ L}
  have hzpow : (z : Q) ^ 3 = 1 :=
    (congrArg (fun n : ℕ => (z : Q) ^ n) horder.symm).trans (pow_orderOf_eq_one _)
  let encode (φ : A) : (P →* S) × {a : MulAut Plane // a ^ 3 = 1} :=
    (((φ.val.comp (P : Subgroup Q).subtype).codRestrict _ φ.property.1),
      ⟨φ.val z, by rw [← map_pow, hzpow, map_one]⟩)
  have hi : Function.Injective encode := by
    intro φ ψ h
    apply Subtype.ext
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro x hx
    rcases hx with hx | hx
    · exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.fst h) (⟨x, hx⟩ : P))
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact congrArg (fun c => (c.2 : MulAut Plane)) h
  let A₀ := {φ : A // (R : Subgroup Q) ≤ φ.val.ker}
  let A₁ := {φ : A // ¬ (R : Subgroup Q) ≤ φ.val.ker}
  have hA₀ : Nat.card A₀ ≤ 4096 := by
    let f (a : A₀) := (encode a.val).1
    have hf : Function.Injective f := by
      intro a b e
      apply Subtype.ext
      apply hi
      refine Prod.ext e (Subtype.ext ?_)
      exact (MonoidHom.mem_ker.mp (a.property z.property)).trans
        (MonoidHom.mem_ker.mp (b.property z.property)).symm
    exact (Nat.card_le_card_of_injective f hf).trans
      (card_order_thirty_two_ternary_plane_actions_le hP S)
  let Cube := {a : MulAut Plane | a ^ 3 = 1}
  let ActiveCube := {a : MulAut Plane | a ^ 3 = 1 ∧ a ≠ 1}
  have hCube : Nat.card ActiveCube ≤ 8 := by
    have hproper : ActiveCube ⊂ Cube := by
      apply Set.ssubset_iff_subset_ne.mpr
      refine ⟨fun _ ha => ha.1, ?_⟩
      intro he
      have h : (1 : MulAut Plane) ∈ Cube := by simp [Cube]
      have ha : (1 : MulAut Plane) ∈ ActiveCube := he.symm ▸ h
      exact ha.2 rfl
    have hlt : Nat.card ActiveCube < Nat.card Cube := Set.ncard_lt_ncard hproper
    have h9 : Nat.card Cube ≤ 9 := card_cube_one_plane_le
    omega
  have hactive (a : A₁) : a.val.val z ≠ 1 := by
    intro hz
    apply a.property
    have hle : Subgroup.zpowers (z : Q) ≤ a.val.val.ker :=
      Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr hz)
    exact hzp.ge.trans hle
  let encodeActive (a : A₁) : (P →* S) × ActiveCube :=
    ((encode a.val).1, ⟨a.val.val z, (encode a.val).2.property, hactive a⟩)
  have hiActive : Function.Injective encodeActive := by
    intro a b he
    apply Subtype.ext
    apply hi
    have hp := congrArg (fun x : (P →* S) × ActiveCube => x.1) he
    exact Prod.ext hp (Subtype.ext (congrArg (fun x => x.2.val) he))
  have hA₁ : Nat.card A₁ * 9 ≤ C := by
    by_cases hthree : HasNormalThree Q
    · obtain ⟨N, hn, hN⟩ := hthree
      let : N.Normal := hn
      have hNR : N = (R : Subgroup Q) :=
        Subgroup.eq_of_le_of_card_ge ((IsPGroup.of_card (p := 3) (n := 1)
          (by simpa using hN)).le_sylow_of_normal R) (hR.trans hN.symm).le
      let : (R : Subgroup Q).Normal := hNR ▸ hn
      let : IsEmpty A₁ := ⟨fun a =>
        ((order864_plane_active_image planeAutEquivGL card_plane a.val.val hQ R
          a.property a.val.property.2).1 inferInstance).elim⟩
      simp
    · have hcard : Nat.card A₁ ≤ 4096 * 8 := calc
        _ ≤ Nat.card ((P →* S) × ActiveCube) :=
          Nat.card_le_card_of_injective encodeActive hiActive
        _ = _ := Nat.card_prod _ _
        _ ≤ _ := Nat.mul_le_mul (card_order_thirty_two_ternary_plane_actions_le hP S) hCube
      exact (Nat.mul_le_mul_right 9 hcard).trans (hC hthree)
  have hcover (E : FiniteGrp.{0}) (e : GroupExtension Plane E Q) (hE : ¬ HasNormalThree E) :
      ∃ e' : GroupExtension Plane E Q, e'.quotientAction ∈ A := by
    let θ := e.quotientAction.comp (P : Subgroup Q).subtype
    have hθ : IsPGroup 2 θ.range := P.isPGroup'.of_surjective θ.rangeRestrict θ.rangeRestrict_surjective
    obtain ⟨T, hT⟩ := hθ.exists_le_sylow
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (MulAut Plane) T S
    have hmap := congrArg (fun U : Sylow 2 (MulAut Plane) => (U : Subgroup (MulAut Plane))) ha
    rw [Sylow.coe_subgroup_smul] at hmap
    let e' := changeKernel a.symm e
    have he := quotientAction_changeKernel a e
    refine ⟨e', ⟨fun x => ?_, fun L hL hstab => hE ?_⟩⟩
    · rw [he, ← hmap]
      exact Subgroup.mem_map.mpr ⟨θ x, hT ⟨x, rfl⟩, rfl⟩
    · have hnormal : (L.map e'.inl).Normal := ⟨by
        rintro _ ⟨y, hy, rfl⟩ w
        exact ⟨e'.quotientAction (e'.rightHom w) y, hstab _ _ hy, by
          rw [GroupExtension.quotientAction_apply, e'.inl_conjAct_comm]⟩⟩
      exact ⟨L.map e'.inl, hnormal, (Subgroup.card_map_of_injective e'.inl_injective).trans hL⟩
  have hcop : (Nat.card Plane).Coprime (R : Subgroup Q).index := by
    rw [card_plane, hRpair.2]
    decide
  let X := classesWith (fun E => ¬ HasNormalThree E ∧ Nonempty (GroupExtension Plane E Q)) 864
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, ∃ S' : GroupExtension Plane E Q,
      S'.quotientAction ∈ A ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hE, ⟨U⟩⟩, hcls⟩ := x.property
    obtain ⟨U', hU'⟩ := hcover E U hE
    exact ⟨E, U', hU', hcls⟩
  choose E U hU hcls using hrep
  let T (x : X) := (U x).restrict (R : Subgroup Q)
  have hexp (n : Plane) : n ^ 3 = 1 := by
    let v : Multiplicative (ZMod 3 × ZMod 3) := n
    change v ^ 3 = 1
    apply Multiplicative.toAdd.injective
    change 3 • v.toAdd = (0 : ZMod 3 × ZMod 3)
    apply Prod.ext
    · change 3 • v.toAdd.1 = 0
      rw [nsmul_eq_mul, show (↑(3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]
    · change 3 • v.toAdd.2 = 0
      rw [nsmul_eq_mul, show (↑(3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]
  have hsplit (x : X) (hx : (R : Subgroup Q) ≤ (U x).quotientAction.ker) :
      Nonempty (T x).Splitting :=
    nonempty_splitting_restrict_of_trivial_sylow_three_action (U x) R hR hexp
      (fun _ hm => MonoidHom.mem_ker.mp (hx hm))
      (fun L hstab hl => (hU x).2 L hl hstab)
  obtain ⟨t⟩ := exists_triangularTuple (p := 3) (n := 1) hR
  obtain ⟨c⟩ := exists_primeRelatorWords (by decide : 0 < 3) t
  let l (x : X) (j : Fin 1) := ((T x).rightHom_surjective (t.generator j)).choose
  have hl (x : X) (j : Fin 1) : (T x).rightHom (l x j) = t.generator j :=
    ((T x).rightHom_surjective (t.generator j)).choose_spec
  have hacts (x : X) (j : Fin 1) :
      (T x).conjAct (l x j) = (U x).quotientAction (t.generator j : Q) := by
    rw [← hl, GroupExtension.restrict_rightHom_coe, GroupExtension.quotientAction_apply]
    exact restrict_conjAct (U x) (R : Subgroup Q) (l x j)
  let Chart := A₀ ⊕ (A₁ × ExtensionRelatorCode Plane 1)
  let code (x : X) : Chart :=
    if hx : (R : Subgroup Q) ≤ (U x).quotientAction.ker then
      Sum.inl ⟨⟨(U x).quotientAction, hU x⟩, hx⟩
    else Sum.inr (⟨⟨(U x).quotientAction, hU x⟩, hx⟩, extensionRelatorCode c (T x) (l x))
  have heq (x y : X) (ha : (U x).quotientAction = (U y).quotientAction)
      (e : (T x).Equiv (T y)) : x = y := by
    obtain ⟨e'⟩ := GroupExtension.equiv_of_equiv_restrict ha (R : Subgroup Q) hcop e
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).mpr ⟨e'.toMulEquiv⟩).trans (hcls y)))
  have hinj : Function.Injective code := by
    intro x y h
    by_cases hx : (R : Subgroup Q) ≤ (U x).quotientAction.ker <;>
      by_cases hy : (R : Subgroup Q) ≤ (U y).quotientAction.ker
    · simp only [code, dite_eq_left hx, dite_eq_left hy] at h
      have ha : (U x).quotientAction = (U y).quotientAction :=
        congrArg (fun a : A₀ => a.val.val) (Sum.inl.inj h)
      let sx := (hsplit x hx).some
      let sy := (hsplit y hy).some
      have hconj : sx.conjAct = sy.conjAct := by
        ext q n
        change (T x).conjAct (sx q) n = (T y).conjAct (sy q) n
        rw [restrict_conjAct (U x), restrict_conjAct (U y)]
        rw [← (U x).quotientAction_apply, ← (U y).quotientAction_apply]
        have hsx := congrArg Subtype.val (sx.rightHom_splitting q)
        have hsy := congrArg Subtype.val (sy.rightHom_splitting q)
        rw [GroupExtension.restrict_rightHom_coe] at hsx hsy
        rw [hsx, hsy, ha]
      exact heq x y ha (GroupExtension.nonempty_equiv_of_splittings_of_conjAct_eq sx sy hconj).some
    · simp only [code, dite_eq_left hx, dite_eq_right hy, reduceCtorEq] at h
    · simp only [code, dite_eq_right hx, dite_eq_left hy, reduceCtorEq] at h
    · simp only [code, dite_eq_right hx, dite_eq_right hy] at h
      have hc := Sum.inr.inj h
      have ha : (U x).quotientAction = (U y).quotientAction :=
        congrArg (fun a : A₁ × ExtensionRelatorCode Plane 1 => a.1.val.val) hc
      obtain ⟨e⟩ := extension_equiv_of_eq_relatorCode (by decide) hR c (T x) (T y)
        (l x) (l y) (hl x) (hl y) (fun j => by rw [hacts, hacts, ha]) (congrArg Prod.snd hc)
      exact heq x y ha e
  change Nat.card X ≤ _
  calc
    _ ≤ Nat.card Chart := Nat.card_le_card_of_injective code hinj
    _ = Nat.card A₀ + Nat.card A₁ * 9 := by
      rw [Nat.card_sum, Nat.card_prod, card_extensionRelatorCode, card_plane]
      rfl
    _ ≤ _ := Nat.add_le_add hA₀ hA₁

end Erdos1160

/--
info: 'Erdos1160.gWith_order864_plane_irreducible_fixed_quotient_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order864_plane_irreducible_fixed_quotient_le
