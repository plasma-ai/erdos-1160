module

public import Erdos1160.Classes
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FinCases

/-!
# Groups of order eight

The abelian groups are cyclic, a product of cyclic groups of orders four and
two, or elementary abelian. In a nonabelian group, an element outside a cyclic
subgroup of order four acts by inversion. Its square distinguishes the two
nonabelian models.
-/

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

private theorem order_eight_elementary_model {G : Type} [CommGroup G] [Finite G]
    (hG : Nat.card G = 8) (hsq : ∀ g : G, g ^ 2 = 1) :
    Nonempty (G ≃* Multiplicative (Fin 3 → ZMod 2)) := by
  let : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule fun x => by
    apply Additive.toMul.injective
    exact hsq x.toMul
  let : Module.Finite (ZMod 2) (Additive G) := Module.Finite.of_finite
  let e := AddEquiv.toMultiplicativeRight (Module.finBasis (ZMod 2) (Additive G)).equivFun.toAddEquiv
  have hc := Nat.card_congr e.toEquiv
  rw [hG, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod] at hc
  have hd := (Nat.pow_right_inj (by decide : 1 < 2)).mp (show 2 ^ 3 = _ from hc)
  exact ⟨hd ▸ e⟩

private theorem order_eight_cyclic_complement_model {G : Type} [CommGroup G] [Finite G]
    (hG : Nat.card G = 8) (hpow : ∀ g : G, g ^ 4 = 1)
    {a : G} (ha : orderOf a = 4) : Nonempty (G ≃* Multiplicative (ZMod 4 × ZMod 2)) := by
  classical
  let H := Subgroup.zpowers a
  have hH : Nat.card H = 4 := (Nat.card_zpowers a).trans ha
  have hi : H.index = 2 := by
    have h := H.card_mul_index
    rw [hG, hH] at h
    omega
  let : H.Normal := Subgroup.normal_of_index_eq_two hi
  obtain ⟨b, hb⟩ : ∃ b : G, b ∉ H := by
    by_contra! hall
    have ht : H = ⊤ := eq_top_iff.mpr fun g _ => hall g
    rw [ht, Subgroup.card_top, hG] at hH
    contradiction
  have hb2 : b ^ 2 ∈ H := by
    apply (QuotientGroup.eq_one_iff (N := H) _).1
    change QuotientGroup.mk' H (b ^ 2) = 1
    rw [map_pow]
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact (H.index_eq_card.symm.trans hi) ▸ orderOf_dvd_natCard (QuotientGroup.mk' H b)
  have hcases : b ^ 2 = 1 ∨ b ^ 2 = a ^ 2 := by
    obtain ⟨k, hk, hkb⟩ := Finset.mem_image.mp
      ((isOfFinOrder_of_finite a).mem_zpowers_iff_mem_range_orderOf.mp hb2)
    have hkle : k < 4 := ha ▸ Finset.mem_range.mp hk
    have hdouble : 4 ∣ k * 2 := by
      rw [← ha, orderOf_dvd_iff_pow_eq_one, pow_mul, hkb, ← pow_mul]
      exact hpow b
    have hke : k = 0 ∨ k = 2 := by omega
    rcases hke with rfl | rfl
    · exact Or.inl (by simpa only [pow_zero] using hkb.symm)
    · exact Or.inr hkb.symm
  obtain ⟨c, hc, hc2⟩ : ∃ c : G, c ∉ H ∧ c ^ 2 = 1 := by
    rcases hcases with hb1 | hba
    · exact ⟨b, hb, hb1⟩
    · refine ⟨b * a⁻¹, ?_, ?_⟩
      · intro h
        apply hb
        simpa using H.mul_mem h (Subgroup.mem_zpowers a)
      · rw [mul_pow, hba, inv_pow, mul_inv_cancel]
  let K := Subgroup.zpowers c
  have hK : Nat.card K = 2 := (Nat.card_zpowers c).trans
    (orderOf_eq_prime hc2 (fun he => hc (he ▸ H.one_mem)))
  have hd : Disjoint H K := by
    rw [disjoint_iff]
    have hdiv : Nat.card (H ⊓ K : Subgroup G) ∣ 2 :=
      hK ▸ Subgroup.card_dvd_of_le inf_le_right
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
    · exact (H ⊓ K).eq_bot_of_card_eq h
    · have hh : H ⊓ K = K := Subgroup.eq_of_le_of_card_ge inf_le_right (hK.trans h.symm).le
      have hle : K ≤ H := hh ▸ inf_le_left
      exact (hc (hle (Subgroup.mem_zpowers c))).elim
  have hcomp := Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [hH, hK, hG]) hd
  let f := H.subtype.noncommCoprod K.subtype fun x y => mul_comm (x : G) (y : G)
  let e := MulEquiv.ofBijective f ((Subgroup.isComplement_iff_bijective H K).mp hcomp)
  have hC4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hC2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨e.symm.trans ((mulEquivOfCyclicCardEq (hH.trans hC4.symm)).prodCongr
    (mulEquivOfCyclicCardEq (hK.trans hC2.symm)))⟩

/-- Every abelian group of order eight is cyclic, a product of cyclic groups
of orders four and two, or elementary abelian. -/
private theorem order_eight_abelian_models (G : Type) [Group G] [Finite G] [IsMulCommutative G]
    (hG : Nat.card G = 8) :
    Nonempty (G ≃* Multiplicative (ZMod 8)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 4 × ZMod 2)) ∨
      Nonempty (G ≃* Multiplicative (Fin 3 → ZMod 2)) := by
  let : CommGroup G := { ‹Group G› with mul_comm := IsMulCommutative.is_comm.comm }
  by_cases hcyc : IsCyclic G
  · have hC : Nat.card (Multiplicative (ZMod 8)) = 8 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact Or.inl ⟨mulEquivOfCyclicCardEq (hG.trans hC.symm)⟩
  · have horders (g : G) : orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 4 := by
      have hd : orderOf g ∣ 8 := hG ▸ orderOf_dvd_natCard g
      have hle := Nat.le_of_dvd (by decide : 0 < 8) hd
      interval_cases h : orderOf g <;> norm_num at *
      exact (hcyc (isCyclic_of_orderOf_eq_card g (h.trans hG.symm))).elim
    have hpow (g : G) : g ^ 4 = 1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      rcases horders g with h | h | h <;> rw [h] <;> decide
    by_cases h4 : ∃ a : G, orderOf a = 4
    · obtain ⟨a, ha⟩ := h4
      exact Or.inr (Or.inl (order_eight_cyclic_complement_model hG hpow ha))
    · refine Or.inr (Or.inr (order_eight_elementary_model hG fun g => ?_))
      apply orderOf_dvd_iff_pow_eq_one.mp
      rcases horders g with h | h | h
      · rw [h]
        decide
      · rw [h]
      · exact (h4 ⟨g, h⟩).elim

private abbrev Four := Multiplicative (ZMod 4)

local instance : DecidableEq (Multiplicative (ZMod 4)) := inferInstanceAs (DecidableEq (ZMod 4))

private theorem exists_order_four {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 8) (hn : ¬ IsMulCommutative G) : ∃ a : G, orderOf a = 4 := by
  by_contra h
  push Not at h
  have hs (a : G) : a ^ 2 = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    have hd : orderOf a ∣ 8 := hG ▸ orderOf_dvd_natCard a
    have hle : orderOf a ≤ 8 := Nat.le_of_dvd (by decide) hd
    interval_cases he : orderOf a <;> norm_num at *
    · exact (h a he).elim
    · let : IsCyclic G := isCyclic_of_orderOf_eq_card a (he.trans hG.symm)
      exact (hn inferInstance).elim
  have hinv (a : G) : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa only [sq] using hs a)
  apply hn
  exact IsMulCommutative.of_comm fun a b => by
    rw [← hinv (a * b), mul_inv_rev, hinv a, hinv b]

private theorem four_generator (x : Four) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 4)) := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
  refine ⟨k, Multiplicative.toAdd.injective ?_⟩
  simpa using hk

private theorem four_automorphism (c : MulAut Four) :
    c.toMonoidHom = MonoidHom.id Four ∨ c.toMonoidHom = invMonoidHom := by
  let t : Four := Multiplicative.ofAdd (1 : ZMod 4)
  have ht : t * t ≠ 1 := by decide +kernel
  have hct : c t * c t ≠ 1 := fun h => ht (c.injective (by rw [map_mul, h, map_one]))
  have hcases : ∀ x : ZMod 4, x + x ≠ 0 → x = 1 ∨ x = -1 := by decide +kernel
  have hc := hcases (c t).toAdd (fun h => hct (Multiplicative.toAdd.injective h))
  rcases hc with h | h
  · exact Or.inl ((MonoidHom.eq_iff_eq_on_generator four_generator _ _).2
      (Multiplicative.toAdd.injective h))
  · exact Or.inr ((MonoidHom.eq_iff_eq_on_generator four_generator _ _).2
      (Multiplicative.toAdd.injective h))

/-- A nonabelian group of order eight is dihedral or quaternion. -/
private theorem order_eight_nonabelian_models (G : Type) [Group G] [Finite G]
    (hG : Nat.card G = 8) (hn : ¬ IsMulCommutative G) :
    Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) := by
  classical
  obtain ⟨a, ha⟩ := exists_order_four hG hn
  let H := Subgroup.zpowers a
  have hH : Nat.card H = 4 := (Nat.card_zpowers a).trans ha
  have hidx : H.index = 2 := by
    have h := H.card_mul_index
    rw [hH, hG] at h
    omega
  let : H.Normal := Subgroup.normal_of_index_eq_two hidx
  obtain ⟨b, hb, hcover⟩ := H.index_eq_two_iff_exists_notMem_and'.mp hidx
  have hb2 : b * b ∈ H := (hcover b).resolve_right hb
  have hFour : Nat.card Four = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let e : Four ≃* H := mulEquivOfCyclicCardEq (hFour.trans hH.symm)
  let u (i : ZMod 4) : G := e (Multiplicative.ofAdd i)
  have hu (i : ZMod 4) : u i ∈ H := (e (Multiplicative.ofAdd i)).property
  have hui : Function.Injective u := Subtype.coe_injective.comp (e.injective.comp Multiplicative.ofAdd.injective)
  have hu0 : u 0 = 1 := congrArg Subtype.val e.map_one
  have huMul (i j : ZMod 4) : u (i + j) = u i * u j :=
    congrArg Subtype.val (e.map_mul (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))
  have huSub (i j : ZMod 4) : u (j - i) = u (-i) * u j := by
    rw [sub_eq_neg_add, huMul]
  let c : MulAut Four := (MulAut.congr e.symm) (MulAut.conjNormal b⁻¹)
  have hc (i : ZMod 4) : (↑(e (c (Multiplicative.ofAdd i))) : G) = b⁻¹ * u i * b := by
    simp [c, MulAut.congr_apply, u]
  have hswap (i : ZMod 4) : u i * b = b * u (-i) := by
    rcases four_automorphism c with h | h
    · exfalso
      have hc' (i : ZMod 4) : u i * b = b * u i := by
        have hci := DFunLike.congr_fun h (Multiplicative.ofAdd i)
        change c (Multiplicative.ofAdd i) = Multiplicative.ofAdd i at hci
        exact eq_mul_of_inv_mul_eq (by simpa only [hci, ← mul_assoc] using (hc i).symm)
      have hbH (x : H) : Commute b (x : G) := by
        obtain ⟨i, rfl⟩ := e.surjective x
        exact (hc' i.toAdd).symm
      have hcenter : H ≤ Subgroup.center G := by
        intro x hx
        rw [Subgroup.mem_center_iff]
        intro y
        rcases hcover y with hy | hy
        · have hcomm : Commute (b * y) x := by
            exact show (b * y) * x = x * (b * y) from
              congrArg Subtype.val (mul_comm' (⟨b * y, hy⟩ : H) (⟨x, hx⟩ : H))
          have h' := (hbH ⟨x, hx⟩).inv_left.mul_left hcomm
          simpa only [← mul_assoc, inv_mul_cancel, one_mul] using h'.eq
        · exact congrArg Subtype.val (mul_comm' (⟨y, hy⟩ : H) (⟨x, hx⟩ : H))
      let : IsCyclic (G ⧸ H) := by
        let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact isCyclic_of_prime_card (H.index_eq_card.symm.trans hidx)
      exact hn ((QuotientGroup.mk' H).isMulCommutative_of_isCyclic_of_ker_le_center
        (by rw [QuotientGroup.ker_mk']; exact hcenter))
    · have hci := DFunLike.congr_fun h (Multiplicative.ofAdd i)
      change c (Multiplicative.ofAdd i) = Multiplicative.ofAdd (-i) at hci
      have hi := hc i
      rw [hci] at hi
      exact eq_mul_of_inv_mul_eq (by simpa only [← mul_assoc] using hi.symm)
  obtain ⟨d, hd⟩ := e.surjective (⟨b * b, hb2⟩ : H)
  have hd' : u d.toAdd = b * b := congrArg Subtype.val hd
  have hfix : -d.toAdd = d.toAdd := by
    apply hui
    exact mul_left_cancel (by rw [← hswap, hd', mul_assoc])
  have hfixCases : ∀ x : ZMod 4, -x = x → x = 0 ∨ x = 2 := by decide +kernel
  have hnot (i : ZMod 4) : b * u i ∉ H := fun hi =>
    hb ((H.mul_mem_cancel_right (hu i)).mp hi)
  have hprod (i j : ZMod 4) : (b * u i) * (b * u j) = (b * b) * (u (-i) * u j) := by
    rw [← mul_assoc (b * u i) b, mul_assoc b (u i) b, hswap, ← mul_assoc b b, mul_assoc]
  rcases hfixCases d.toAdd hfix with h0 | h2
  · have hsq : b * b = 1 := by rw [← hd', h0, hu0]
    let f : DihedralGroup 4 →* G :=
      { toFun := fun x => match x with
          | .r i => u i
          | .sr i => b * u i
        map_one' := hu0
        map_mul' := by
          rintro (i | i) (j | j)
          · exact huMul i j
          · change b * u (j - i) = u i * (b * u j)
            rw [← mul_assoc, hswap, mul_assoc, huSub]
          · change b * u (i + j) = b * u i * u j
            rw [huMul, mul_assoc]
          · change u (j - i) = b * u i * (b * u j)
            rw [hprod, huSub, hsq, one_mul] }
    have hf : Function.Injective f := by
      rintro (i | i) (j | j) h
      · exact congrArg DihedralGroup.r (hui h)
      · change u i = b * u j at h
        exact (hnot j (h ▸ hu i)).elim
      · change b * u i = u j at h
        exact (hnot i (h.symm ▸ hu j)).elim
      · exact congrArg DihedralGroup.sr (hui (mul_left_cancel h))
    have hcard : Nat.card (DihedralGroup 4) = Nat.card G := by rw [DihedralGroup.nat_card, hG]
    exact Or.inl ⟨(MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩)).symm⟩
  · have hsq : b * b = u 2 := by rw [← hd', h2]
    let f : QuaternionGroup 2 →* G :=
      { toFun := fun x => match x with
          | .a i => u i
          | .xa i => b * u i
        map_one' := hu0
        map_mul' := by
          rintro (i | i) (j | j)
          · exact huMul i j
          · change b * u (j - i) = u i * (b * u j)
            rw [← mul_assoc, hswap, mul_assoc, huSub]
          · change b * u (i + j) = b * u i * u j
            rw [huMul, mul_assoc]
          · change u (2 + j - i) = b * u i * (b * u j)
            rw [hprod, add_sub_assoc, huMul, huSub, hsq] }
    have hf : Function.Injective f := by
      rintro (i | i) (j | j) h
      · exact congrArg QuaternionGroup.a (hui h)
      · change u i = b * u j at h
        exact (hnot j (h ▸ hu i)).elim
      · change b * u i = u j at h
        exact (hnot i (h.symm ▸ hu j)).elim
      · exact congrArg QuaternionGroup.xa (hui (mul_left_cancel h))
    have hcard : Nat.card (QuaternionGroup 2) = Nat.card G := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card, hG]
    exact Or.inr ⟨(MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩)).symm⟩


/-- Every group of order eight is isomorphic to one of the five standard models. -/
theorem order_eight_models (G : Type) [Group G] [Finite G] (hG : Nat.card G = 8) :
    Nonempty (G ≃* Multiplicative (ZMod 8)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 4 × ZMod 2)) ∨
      Nonempty (G ≃* Multiplicative (Fin 3 → ZMod 2)) ∨
      Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) := by
  classical
  by_cases h : IsMulCommutative G
  · rcases order_eight_abelian_models G hG with he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inr (Or.inr (order_eight_nonabelian_models G hG h)))

private def orderEightGroups : Fin 5 → FiniteGrp.{0} :=
  ![FiniteGrp.of (Multiplicative (ZMod 8)), FiniteGrp.of (Multiplicative (ZMod 4 × ZMod 2)),
    FiniteGrp.of (Multiplicative (Fin 3 → ZMod 2)), FiniteGrp.of (DihedralGroup 4),
    FiniteGrp.of (QuaternionGroup 2)]

/-- At most five isomorphism classes of groups have order eight. -/
theorem g_eight_le_five : g 8 ≤ 5 := by
  let f (i : Fin 5) := cls (orderEightGroups i)
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 8} ⊆ Set.range f := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_eight_models G hG with h | h | h | h | h
    · exact ⟨0, ((cls_eq_iff G (orderEightGroups 0)).2 h).symm⟩
    · exact ⟨1, ((cls_eq_iff G (orderEightGroups 1)).2 h).symm⟩
    · exact ⟨2, ((cls_eq_iff G (orderEightGroups 2)).2 h).symm⟩
    · exact ⟨3, ((cls_eq_iff G (orderEightGroups 3)).2 h).symm⟩
    · exact ⟨4, ((cls_eq_iff G (orderEightGroups 4)).2 h).symm⟩
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = 8}).ncard ≤ 5
  calc
    _ ≤ (Set.range f).ncard := Set.ncard_le_ncard hcover (Set.finite_range f)
    _ ≤ Nat.card (Fin 5) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 5 := Nat.card_fin 5

/-- info: 'Erdos1160.order_eight_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_eight_models

/-- info: 'Erdos1160.g_eight_le_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_eight_le_five

end Erdos1160
