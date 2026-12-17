module

public import Erdos1160.FrattiniSylowThree

import Mathlib.GroupTheory.IndexNormal

/-!
# Sylow three subgroups with a characteristic subgroup of index two

The characteristic subgroup gives a hyperplane in the binary Frattini quotient.
An automorphism in the kernel of restriction to this hyperplane has square one
in the quotient, so the restriction is still faithful on a Sylow three subgroup.
-/

@[expose] public section

namespace Erdos1160

private theorem mulAut_eq_one_of_card_two {Q : Type*} [Group Q]
    (hq : Nat.card Q = 2) (e : MulAut Q) : e = 1 := by
  obtain ⟨y, _, hy⟩ := (Nat.card_eq_two_iff' (1 : Q)).mp hq
  apply MulEquiv.ext
  intro x
  by_cases hx : x = 1
  · simp [hx]
  · have he : e x ≠ 1 := by
      intro h
      exact hx (e.injective (h.trans (map_one e).symm))
    exact (hy _ he).trans (hy _ hx).symm

private theorem sq_eq_one_of_fixes_index_two {Q : Type*} [Group Q]
    (hsq : ∀ x : Q, x ^ 2 = 1) (V : Subgroup Q) (hV : V.index = 2)
    (e : MulAut Q) (he : V.map e.toMonoidHom = V) (hfix : ∀ x : V, e (x : Q) = x) :
    e ^ 2 = 1 := by
  let : V.Normal := V.normal_of_index_eq_two hV
  have hquot : QuotientGroup.congr V V e he = (1 : MulAut (Q ⧸ V)) :=
    mulAut_eq_one_of_card_two hV _
  apply MulEquiv.ext
  intro x
  have hqx : (QuotientGroup.mk (e x) : Q ⧸ V) = QuotientGroup.mk x :=
    DFunLike.congr_fun hquot (QuotientGroup.mk x)
  let a : V := ⟨e x / x, QuotientGroup.eq_iff_div_mem.mp hqx⟩
  have ha : (a : Q) * x = e x := div_mul_cancel _ _
  change e (e x) = x
  calc
    e (e x) = e ((a : Q) * x) := congrArg e ha.symm
    _ = (a : Q) * ((a : Q) * x) := by rw [map_mul, hfix a, ha]
    _ = x := by rw [← mul_assoc, ← pow_two, hsq, one_mul]

/-- The characteristic subgroup of index two cuts the three-part bound down to the
binary general linear group in one fewer dimension. -/
theorem card_sylow_three_mulAut_dvd_gl_of_characteristic_index_two {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup 2 P) {d : ℕ} (hrank : Group.rank P = d + 1)
    (H : Subgroup P) [H.Characteristic] (hH : H.index = 2) (hΦ : frattini P ≤ H)
    (S : Sylow 3 (MulAut P)) : Nat.card S ∣ 3 ^ (Higman.glCard d).factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Q := P ⧸ frattini P
  let π := QuotientGroup.mk' (frattini P)
  let V := H.map π
  let f := frattiniQuotientMulAut P
  let : Finite V := inferInstanceAs (Finite (H.map (QuotientGroup.mk' (frattini P))))
  let : Finite (MulAut V) :=
    Finite.of_injective (fun e : MulAut V => (e : V → V)) DFunLike.coe_injective
  have hV : V.index = 2 := by
    refine (H.index_map_eq (QuotientGroup.mk'_surjective _) ?_).trans hH
    simpa [π] using hΦ
  have hcardV : Nat.card V = 2 ^ d := by
    have h := V.card_mul_index
    change Nat.card V * V.index = Nat.card Q at h
    change Nat.card V * V.index = Nat.card (P ⧸ frattini P) at h
    rw [hV, card_frattini_quotient_two_pow_rank hP, hrank, pow_succ] at h
    omega
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  have hsq (x : Q) : x ^ 2 = 1 := by
    apply e.injective
    rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective
    funext i
    change ((2 : ℕ) • Multiplicative.toAdd (e x)) i = 0
    rw [two_nsmul]
    exact CharTwo.add_self_eq_zero _
  have hVmap (a : MulAut P) : V.map (f a).toMonoidHom = V := by
    have hcomp : (f a).toMonoidHom.comp π = π.comp a.toMonoidHom := by
      ext x
      rfl
    change (H.map π).map (f a).toMonoidHom = H.map π
    rw [Subgroup.map_map, hcomp, ← Subgroup.map_map]
    congr 1
    exact Subgroup.characteristic_iff_map_eq.mp inferInstance a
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
    have he := (MonoidHom.mem_ker.mp ha : ρ a = 1)
    have hfix (x : V) : f a (x : Q) = x := by
      have hx := DFunLike.congr_fun he x
      exact congrArg Subtype.val hx
    have heSq := sq_eq_one_of_fixes_index_two hsq V hV (f a) (hVmap a) hfix
    have hf := frattiniQuotientMulAut_injective_on_sylow_three hP S
    have haSq : a ^ 2 = 1 := by
      apply hf
      rw [map_pow, map_one]
      exact heSq
    apply (S.isPGroup'.powEquiv (by decide : Nat.Coprime 3 2)).injective
    simpa only [IsPGroup.powEquiv_apply, one_pow] using haSq
  have hVsq (x : V) : x ^ 2 = 1 := Subtype.ext (hsq (x : Q))
  obtain ⟨j, ⟨b⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hVsq
  have hj : j = d := by
    have h := Nat.card_congr b.toEquiv
    rw [hcardV] at h
    change 2 ^ d = Nat.card (Multiplicative (Fin j → ZMod 2)) at h
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod] at h
    exact Nat.pow_right_injective Nat.prime_two.one_lt h.symm
  subst j
  have hcardAut : Nat.card (MulAut V) = Higman.glCard d :=
    (Nat.card_congr (MulAut.congr b).toEquiv).trans
      ((Nat.card_congr AddEquiv.toMultiplicative.symm).trans (Higman.card_addAut_eq_glCard d))
  have hdvd := Subgroup.card_dvd_of_injective _ hinj
  rw [hcardAut] at hdvd
  have hpos : Higman.glCard d ≠ 0 := hcardAut ▸ Nat.card_pos.ne'
  obtain ⟨k, hk⟩ := S.isPGroup'.exists_card_eq
  rw [hk] at hdvd ⊢
  exact pow_dvd_pow 3 ((Nat.prime_three.pow_dvd_iff_le_factorization hpos).mp hdvd)

/-- A rank-six finite two-group with a characteristic subgroup of index two has
at most nine elements in each Sylow three subgroup of its automorphism group. -/
theorem card_sylow_three_mulAut_rank_six_le_nine_of_characteristic_index_two {P : Type*}
    [Group P] [Finite P] (hP : IsPGroup 2 P) (hrank : Group.rank P = 6)
    (H : Subgroup P) [H.Characteristic] (hH : H.index = 2) (hΦ : frattini P ≤ H)
    (S : Sylow 3 (MulAut P)) : Nat.card S ≤ 9 := by
  have hd := card_sylow_three_mulAut_dvd_gl_of_characteristic_index_two hP
    (d := 5) hrank H hH hΦ S
  have hpart : (3 : ℕ) ^ (Higman.glCard 5).factorization 3 = 9 := by
    rw [Higman.factorization_glCard_three]
    decide +kernel
  rw [hpart] at hd
  exact Nat.le_of_dvd (by decide) hd

end Erdos1160

/-- info: 'Erdos1160.card_sylow_three_mulAut_rank_six_le_nine_of_characteristic_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_three_mulAut_rank_six_le_nine_of_characteristic_index_two
