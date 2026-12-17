module

public import Erdos1160.CharacteristicIndexFourSylowThree
public import Erdos1160.SelfCentralizingOddHall

import all Erdos1160.CharacteristicIndexFourSylowThree

/-!
# Sylow three subgroups and the Frattini centralizer

When the Frattini subgroup has an automorphism group of two-power order,
every Sylow three automorphism fixes it pointwise. The induced action on
the quotient by its centralizer is then trivial.
-/

@[expose] public section

namespace Erdos1160

/-- In rank six, the Frattini centralizer of index four bounds Sylow three
subgroups by nine when the Frattini subgroup is abelian and its automorphism
order is a power of two. -/
theorem card_sylow_three_mulAut_rank_six_le_nine_of_frattini_aut_two_power_index_four
    {P : Type*} [Group P] [Finite P] (hP : IsPGroup 2 P) (hrank : Group.rank P = 6)
    (hΦ : frattini P ≤ Subgroup.centralizer (frattini P : Set P))
    (hAut : ∃ t : ℕ, Nat.card (MulAut (frattini P)) = 2 ^ t)
    (hC : (Subgroup.centralizer (frattini P : Set P)).index = 4)
    (S : Sylow 3 (MulAut P)) : Nat.card S ≤ 9 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let C := Subgroup.centralizer (frattini P : Set P)
  let Q := P ⧸ frattini P
  let π := QuotientGroup.mk' (frattini P)
  let V := C.map π
  let f := frattiniQuotientMulAut P
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  let : IsMulCommutative Q := ⟨⟨fun x y => e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  let : Finite V := inferInstanceAs (Finite (C.map (QuotientGroup.mk' (frattini P))))
  let : Finite (MulAut V) :=
    Finite.of_injective (fun a : MulAut V => (a : V → V)) DFunLike.coe_injective
  have hV : V.index = 4 := by
    refine (C.index_map_eq (QuotientGroup.mk'_surjective _) ?_).trans hC
    simpa [π] using hΦ
  have hcardV : Nat.card V = 2 ^ 4 := by
    have h := V.card_mul_index
    change Nat.card V * V.index = Nat.card (P ⧸ frattini P) at h
    rw [hV, card_frattini_quotient_two_pow_rank hP, hrank, show 2 ^ 6 = 2 ^ 4 * 4 by decide] at h
    exact Nat.eq_of_mul_eq_mul_right (by decide) h
  have hsq (x : Q) : x ^ 2 = 1 := by
    apply e.injective
    rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective
    funext i
    change ((2 : ℕ) • Multiplicative.toAdd (e x)) i = 0
    rw [two_nsmul]
    exact CharTwo.add_self_eq_zero _
  have hΦmap (a : MulAut P) : (frattini P).map a.toMonoidHom = frattini P :=
    Subgroup.characteristic_iff_map_eq.mp inferInstance a
  let r : MulAut P →* MulAut (frattini P) :=
    { toFun := fun a => (a.subgroupMap (frattini P)).trans (MulEquiv.subgroupCongr (hΦmap a))
      map_one' := by
        apply MulEquiv.ext
        intro x
        exact Subtype.ext rfl
      map_mul' := fun a b => by
        apply MulEquiv.ext
        intro x
        exact Subtype.ext rfl }
  obtain ⟨s, hs⟩ := S.isPGroup'.exists_card_eq
  obtain ⟨t, ht⟩ := hAut
  have hr (a : S) : r a = 1 := by
    have hthree : orderOf (r a) ∣ 3 ^ s := by
      rw [← hs]
      exact (orderOf_map_dvd (r.domRestrict S.toSubgroup) a).trans (orderOf_dvd_natCard a)
    have htwo : orderOf (r a) ∣ 2 ^ t := ht ▸ orderOf_dvd_natCard (r a)
    apply orderOf_eq_one_iff.mp
    exact Nat.eq_one_of_dvd_coprimes
      (((by decide : Nat.Coprime 3 2).pow_left s).pow_right t) hthree htwo
  have hfixΦ (a : S) (y : P) (hy : y ∈ frattini P) : (a : MulAut P) y = y := by
    have hyfix := DFunLike.congr_fun (hr a) (⟨y, hy⟩ : frattini P)
    exact congrArg Subtype.val hyfix
  let χ : P →* MulAut (frattini P) := MulAut.conjNormal
  have hker : χ.ker = C := conjNormal_ker_eq_centralizer (frattini P)
  have hconj (a : S) (p : P) : χ ((a : MulAut P) p) = χ p := by
    apply MulEquiv.ext
    intro y
    apply Subtype.ext
    change (a : MulAut P) p * (y : P) * ((a : MulAut P) p)⁻¹ = p * (y : P) * p⁻¹
    have hy : p * (y : P) * p⁻¹ ∈ frattini P := (χ p y).property
    have hyfix := hfixΦ a _ hy
    rw [map_mul, map_mul, map_inv, hfixΦ a (y : P) y.property] at hyfix
    exact hyfix
  have hdiff (a : S) (p : P) : (a : MulAut P) p / p ∈ C := by
    rw [← hker, MonoidHom.mem_ker, map_div, hconj, div_self']
  have hVmap (a : MulAut P) : V.map (f a).toMonoidHom = V := by
    have hcomp : (f a).toMonoidHom.comp π = π.comp a.toMonoidHom := by
      ext x
      rfl
    change (C.map π).map (f a).toMonoidHom = C.map π
    rw [Subgroup.map_map, hcomp, ← Subgroup.map_map]
    congr 1
    exact Subgroup.characteristic_iff_map_eq.mp inferInstance a
  have heQuot (a : S) : QuotientGroup.congr V V (f a) (hVmap a) = 1 := by
    apply MulEquiv.ext
    intro u
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective V u
    obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) v
    change (QuotientGroup.mk (π ((a : MulAut P) p)) : Q ⧸ V) = QuotientGroup.mk (π p)
    apply QuotientGroup.eq_iff_div_mem.mpr
    rw [← map_div]
    exact Subgroup.mem_map_of_mem π (hdiff a p)
  let ρ : MulAut P →* MulAut V :=
    { toFun := fun a => ((f a).subgroupMap V).trans (MulEquiv.subgroupCongr (hVmap a))
      map_one' := by
        apply MulEquiv.ext
        intro x
        apply Subtype.ext
        change f 1 (x : Q) = x
        rw [map_one, MulAut.one_apply]
      map_mul' := fun a b => by
        apply MulEquiv.ext
        intro x
        apply Subtype.ext
        change f (a * b) (x : Q) = f a (f b (x : Q))
        rw [map_mul, MulAut.mul_apply] }
  have hinj : Function.Injective (ρ.domRestrict S.toSubgroup) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro a ha
    have heV : ρ a = 1 := MonoidHom.mem_ker.mp ha
    have hfix (x : V) : f a (x : Q) = x :=
      congrArg Subtype.val (DFunLike.congr_fun heV x)
    have heSq := sq_eq_one_of_fixes_subgroup_and_quotient hsq V (f a) (hVmap a) hfix (heQuot a)
    have hf := frattiniQuotientMulAut_injective_on_sylow_three hP S
    have haSq : a ^ 2 = 1 := by
      apply hf
      rw [map_pow, map_one]
      exact heSq
    apply (S.isPGroup'.powEquiv (by decide : Nat.Coprime 3 2)).injective
    simpa only [IsPGroup.powEquiv_apply, one_pow] using haSq
  have hVsq (x : V) : x ^ 2 = 1 := Subtype.ext (hsq (x : Q))
  have hcardAut := card_mulAut_eq_glCard_of_binary hcardV hVsq
  have hdvd := Subgroup.card_dvd_of_injective _ hinj
  rw [hcardAut, hs] at hdvd
  have hpos : Higman.glCard 4 ≠ 0 := hcardAut ▸ Nat.card_pos.ne'
  have hpart : (3 : ℕ) ^ (Higman.glCard 4).factorization 3 = 9 := by
    rw [Higman.factorization_glCard_three]
    decide +kernel
  rw [hs, ← hpart]
  exact Nat.pow_le_pow_right (by decide) ((Nat.prime_three.pow_dvd_iff_le_factorization hpos).mp hdvd)

end Erdos1160

/-- info: 'Erdos1160.card_sylow_three_mulAut_rank_six_le_nine_of_frattini_aut_two_power_index_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_three_mulAut_rank_six_le_nine_of_frattini_aut_two_power_index_four
