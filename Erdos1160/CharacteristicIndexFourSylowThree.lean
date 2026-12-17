module

public import Erdos1160.FrattiniSylowThree

/-!
# Sylow three subgroups preserving a binary Frattini subspace

The two induced actions on the subspace and its quotient have a kernel of
exponent two, so together they are faithful on each Sylow three subgroup.
-/

@[expose] public section

namespace Erdos1160

private theorem card_mulAut_eq_glCard_of_binary {G : Type*} [Group G] [Finite G]
    {n : ℕ} (hcard : Nat.card G = 2 ^ n) (hsq : ∀ x : G, x ^ 2 = 1) :
    Nat.card (MulAut G) = Higman.glCard n := by
  obtain ⟨j, ⟨e⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hsq
  have hj : n = j := by
    have h := Nat.card_congr e.toEquiv
    rw [hcard] at h
    change 2 ^ n = Nat.card (Multiplicative (Fin j → ZMod 2)) at h
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod] at h
    exact Nat.pow_right_injective Nat.prime_two.one_lt h
  subst j
  exact (Nat.card_congr (MulAut.congr e).toEquiv).trans
    ((Nat.card_congr AddEquiv.toMultiplicative.symm).trans (Higman.card_addAut_eq_glCard n))

private theorem sq_eq_one_of_fixes_subgroup_and_quotient {Q : Type*} [Group Q]
    (hsq : ∀ x : Q, x ^ 2 = 1) (V : Subgroup Q) [V.Normal] (e : MulAut Q)
    (he : V.map e.toMonoidHom = V) (hfix : ∀ x : V, e (x : Q) = x)
    (hquot : QuotientGroup.congr V V e he = (1 : MulAut (Q ⧸ V))) : e ^ 2 = 1 := by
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

/-- A characteristic subgroup of index `2^r` in a rank-`(d+r)` two-group
gives a three-part bound from binary dimensions `d` and `r`. -/
theorem card_sylow_three_mulAut_dvd_gl_product_of_characteristic_index {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup 2 P) {d r : ℕ} (hrank : Group.rank P = d + r)
    (H : Subgroup P) [H.Characteristic] (hH : H.index = 2 ^ r) (hΦ : frattini P ≤ H)
    (S : Sylow 3 (MulAut P)) : Nat.card S ∣ 3 ^ (Higman.glCard d * Higman.glCard r).factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Q := P ⧸ frattini P
  let π := QuotientGroup.mk' (frattini P)
  let V := H.map π
  let f := frattiniQuotientMulAut P
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  let : IsMulCommutative Q := ⟨⟨fun x y => e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  let : Finite V := inferInstanceAs (Finite (H.map (QuotientGroup.mk' (frattini P))))
  let : Finite (Q ⧸ V) := inferInstance
  let : Finite (MulAut V) :=
    Finite.of_injective (fun a : MulAut V => (a : V → V)) DFunLike.coe_injective
  let : Finite (MulAut (Q ⧸ V)) :=
    Finite.of_injective (fun a : MulAut (Q ⧸ V) => (a : (Q ⧸ V) → (Q ⧸ V))) DFunLike.coe_injective
  have hV : V.index = 2 ^ r := by
    refine (H.index_map_eq (QuotientGroup.mk'_surjective _) ?_).trans hH
    simpa [π] using hΦ
  have hcardV : Nat.card V = 2 ^ d := by
    have h := V.card_mul_index
    change Nat.card V * V.index = Nat.card (P ⧸ frattini P) at h
    rw [hV, card_frattini_quotient_two_pow_rank hP, hrank, pow_add] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos r) h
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
  let σ : MulAut P →* MulAut (Q ⧸ V) :=
    { toFun := fun a => QuotientGroup.congr V V (f a) (hVmap a)
      map_one' := by
        apply MulEquiv.ext
        intro x
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective V x
        change (QuotientGroup.mk (f 1 y) : Q ⧸ V) = QuotientGroup.mk y
        rw [map_one, MulAut.one_apply]
      map_mul' := fun a b => by
        apply MulEquiv.ext
        intro x
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective V x
        change (QuotientGroup.mk (f (a * b) y) : Q ⧸ V) = QuotientGroup.mk (f a (f b y))
        rw [map_mul, MulAut.mul_apply] }
  have hinj : Function.Injective ((ρ.prod σ).domRestrict S.toSubgroup) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro a ha
    have he := MonoidHom.mem_ker.mp ha
    have heV : ρ a = 1 := congrArg Prod.fst he
    have heQ : σ a = 1 := congrArg Prod.snd he
    have hfix (x : V) : f a (x : Q) = x := by
      have hx := DFunLike.congr_fun heV x
      exact congrArg Subtype.val hx
    have heSq := sq_eq_one_of_fixes_subgroup_and_quotient hsq V (f a) (hVmap a) hfix heQ
    have hf := frattiniQuotientMulAut_injective_on_sylow_three hP S
    have haSq : a ^ 2 = 1 := by
      apply hf
      rw [map_pow, map_one]
      exact heSq
    apply (S.isPGroup'.powEquiv (by decide : Nat.Coprime 3 2)).injective
    simpa only [IsPGroup.powEquiv_apply, one_pow] using haSq
  have hVsq (x : V) : x ^ 2 = 1 := Subtype.ext (hsq (x : Q))
  have hWsq (x : Q ⧸ V) : x ^ 2 = 1 := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective V x
    rw [← map_pow, hsq, map_one]
  have hcardAut : Nat.card (MulAut V × MulAut (Q ⧸ V)) =
      Higman.glCard d * Higman.glCard r := by
    rw [Nat.card_prod, card_mulAut_eq_glCard_of_binary hcardV hVsq,
      card_mulAut_eq_glCard_of_binary hV hWsq]
  have hdvd := Subgroup.card_dvd_of_injective _ hinj
  rw [hcardAut] at hdvd
  have hpos : Higman.glCard d * Higman.glCard r ≠ 0 := hcardAut ▸ Nat.card_pos.ne'
  obtain ⟨k, hk⟩ := S.isPGroup'.exists_card_eq
  rw [hk] at hdvd ⊢
  exact pow_dvd_pow 3 ((Nat.prime_three.pow_dvd_iff_le_factorization hpos).mp hdvd)

/-- At rank six, a characteristic subgroup of index four bounds the Sylow
three subgroups of the automorphism group by twenty-seven. -/
theorem card_sylow_three_mulAut_rank_six_le_twenty_seven_of_characteristic_index_four
    {P : Type*} [Group P] [Finite P] (hP : IsPGroup 2 P) (hrank : Group.rank P = 6)
    (H : Subgroup P) [H.Characteristic] (hH : H.index = 4) (hΦ : frattini P ≤ H)
    (S : Sylow 3 (MulAut P)) : Nat.card S ≤ 27 := by
  have hd := card_sylow_three_mulAut_dvd_gl_product_of_characteristic_index hP
    (d := 4) (r := 2) hrank H hH hΦ S
  have hpart : (3 : ℕ) ^ (Higman.glCard 4 * Higman.glCard 2).factorization 3 = 27 := by
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Higman.factorization_glCard_three, Higman.factorization_glCard_three]
    decide +kernel
  rw [hpart] at hd
  exact Nat.le_of_dvd (by decide) hd

end Erdos1160

/-- info: 'Erdos1160.card_sylow_three_mulAut_rank_six_le_twenty_seven_of_characteristic_index_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_three_mulAut_rank_six_le_twenty_seven_of_characteristic_index_four
