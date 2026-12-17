module

public import Erdos1160.FrattiniCoordinates
public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.OrderFourAutomorphismInvolutions
public import Erdos1160.OrderThreeExtensionCount

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

/-- The dimension-seven binary quotient in the rank-seven extension count. -/
abbrev RankSevenBinaryQuotient := Multiplicative (Fin 7 → ZMod 2)

/-- The binary coordinate vectors in the rank-seven quotient. -/
def rankSevenVector (i : Fin 7) : RankSevenBinaryQuotient :=
  Multiplicative.ofAdd (Pi.single i 1)

theorem rankSevenBinaryQuotient_square (q : RankSevenBinaryQuotient) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

/-- A rank-seven group of order 512 has Frattini subgroup of order four. -/
theorem order512_rank_seven_frattini_card (P : FiniteGrp.{0})
    (hP : Nat.card P = 512) (hr : Group.rank P = 7) : Nat.card (frattini P) = 4 := by
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
  have h := (frattini P).card_mul_index
  rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at h
  omega

/-- The fixed kernel identification and the binary Frattini quotient give an extension. -/
theorem order512_rank_seven_frattini_extension {N : Type} [Group N] (P : FiniteGrp.{0})
    (hP : Nat.card P = 512) (hr : Group.rank P = 7) (u : N ≃* frattini P) :
    ∃ S : GroupExtension N P RankSevenBinaryQuotient, S.rightHom.ker = frattini P := by
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let e' : (P ⧸ frattini P) ≃* RankSevenBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 7 → ZMod 2)
    rw [← hr]
    exact e
  let S := changeKernel u (extensionOfQuotient (frattini P) e')
  refine ⟨S, ?_⟩
  change (e'.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = frattini P
  rw [MonoidHom.ker_comp_of_injective _ _ e'.injective, QuotientGroup.ker_mk']

/-- Centrality of the kernel is exactly the obstruction to obtaining a nontrivial action. -/
theorem frattini_extension_action_ne_one {N : Type*} [CommGroup N] {P : FiniteGrp.{0}}
    (S : GroupExtension N P RankSevenBinaryQuotient) (hS : S.rightHom.ker = frattini P)
    (hn : ¬ frattini P ≤ center P) : S.quotientActionOfCommKernel ≠ 1 := by
  intro ht
  have htrivial : S.conjAct = 1 := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, ht]
    rfl
  apply hn
  intro x hx
  have hx' : x ∈ S.inl.range := S.range_inl_eq_ker_rightHom.symm ▸ (hS.symm ▸ hx)
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hx'
  apply mem_center_iff.mpr
  intro y
  have h := S.inl_conjAct_comm (e := y) (n := a)
  have hy : S.conjAct y = 1 := congrArg (fun f : P →* MulAut N => f y) htrivial
  rw [hy, MulAut.one_apply] at h
  exact (eq_mul_inv_iff_mul_eq.mp h).symm

/-- A nontrivial binary action on a group of order four has image of order two. -/
theorem rank_seven_binary_action_range_card {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 4) (φ : RankSevenBinaryQuotient →* MulAut N) (hf : φ ≠ 1) :
    Nat.card φ.range = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hQcard : Nat.card RankSevenBinaryQuotient = 2 ^ 7 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hp : IsPGroup 2 RankSevenBinaryQuotient := IsPGroup.of_card hQcard
  obtain ⟨a, ha⟩ := (hp.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective).exists_card_eq
  have hd : Nat.card φ.range ∣ 6 :=
    φ.range.card_subgroup_dvd_card.trans (card_mulAut_order_four_dvd_six hN)
  have hlt : a < 3 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hle := Nat.le_of_dvd (by decide : 0 < 6) hd
    rw [ha] at hle
    omega
  interval_cases a
  · exfalso
    apply hf
    have heq := φ.range.eq_bot_of_card_eq (show Nat.card φ.range = 1 from ha)
    apply MonoidHom.ext
    intro x
    change φ x = 1
    have hx : φ x ∈ φ.range := ⟨x, rfl⟩
    rw [heq] at hx
    exact Subgroup.mem_bot.mp hx
  · exact ha
  · rw [ha] at hd
    norm_num at hd

/-- Re-mark an extension by changing its right-hand group coordinates. -/
def remarkExtensionQuotient {N E Q Q' : Type*} [Group N] [Group E] [Group Q] [Group Q']
    (S : GroupExtension N E Q) (e : Q ≃* Q') : GroupExtension N E Q' where
  inl := S.inl
  rightHom := e.toMonoidHom.comp S.rightHom
  inl_injective := S.inl_injective
  range_inl_eq_ker_rightHom := by
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, S.range_inl_eq_ker_rightHom]
  rightHom_surjective := e.surjective.comp S.rightHom_surjective

/-- Changing the quotient coordinates leaves the kernel conjugation unchanged. -/
theorem remarkExtensionQuotient_conjAct {N E Q Q' : Type*} [Group N] [Group E] [Group Q] [Group Q']
    (S : GroupExtension N E Q) (e : Q ≃* Q') :
    (remarkExtensionQuotient S e).conjAct = S.conjAct := by
  ext x a
  apply S.inl_injective
  change (remarkExtensionQuotient S e).inl ((remarkExtensionQuotient S e).conjAct x a) =
    S.inl (S.conjAct x a)
  rw [inl_conjAct_comm, inl_conjAct_comm]
  rfl

end Erdos1160

/-- info: 'Erdos1160.rank_seven_binary_action_range_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_seven_binary_action_range_card
