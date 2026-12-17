module

public import Erdos1160.FourTimesFourFrattiniAction
import all Erdos1160.FourTimesFourFrattiniAction
import Erdos1160.SingleActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import Mathlib.Tactic.Ring

/-!
# A cyclic action on a C4 × C4 Frattini kernel at rank five

The square norm relation leaves the six rank-one binary projections and
the identity deviation as possible marks for a cyclic nontrivial action.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

local instance fourTimesFourCyclicFintype : Fintype FourTimesFourKernel :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 4))
local instance fourTimesFourCyclicDecidableEq : DecidableEq FourTimesFourKernel :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4))

private abbrev FourFourRankFiveQuotient := Multiplicative (Fin 5 → ZMod 2)

private def fourFourCyclicIndex (i : Fin 16) : Prop :=
  i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 12

private instance (i : Fin 16) : Decidable (fourFourCyclicIndex i) := by
  unfold fourFourCyclicIndex
  infer_instance

private def fourFourParityChar (j : Fin 4) : FourTimesFourKernel →* Multiplicative (ZMod 2) :=
  (show (ZMod 4 × ZMod 4) →+ ZMod 2 from
    { toFun := fun a =>
        (if j.val.testBit 0 then 1 else 0) * ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a.1 +
        (if j.val.testBit 1 then 1 else 0) * ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a.2
      map_zero' := by simp
      map_add' := by intro a b; simp only [Prod.fst_add, Prod.snd_add, map_add]; ring }).toMultiplicative

private theorem fourFourParityChar_invariant :
    ∀ (j : Fin 4) (i : Fin 16) (a : FourTimesFourKernel),
      fourFourParityChar j (fourTimesFourAut i a) = fourFourParityChar j a := by
  decide +kernel

private theorem fourFourParityChar_nontrivial :
    ∀ j : Fin 4, j ≠ 0 → ∃ a : FourTimesFourKernel, fourFourParityChar j a ≠ 1 := by
  decide +kernel

private theorem fourFourCyclic_obstruction_table :
    ∀ i : Fin 16, i ≠ 0 → fourFourCyclicIndex i ∨
      ∃ j : Fin 4, j ≠ 0 ∧ ∀ a : FourTimesFourKernel,
        (fourTimesFourAut i a = a ∨ ∃ b : FourTimesFourKernel,
          b * fourTimesFourAut i b = 1 ∧ fourTimesFourAut i a = b ^ 2 * a) →
        fourFourParityChar j a = 1 := by
  decide +kernel

private theorem fourFour_lift_square {P Q : Type*} [Group P] [Group Q]
    (S : GroupExtension FourTimesFourKernel P Q) (hQ : ∀ q : Q, q ^ 2 = 1) (x : P) :
    ∃ a : FourTimesFourKernel, x ^ 2 = S.inl a := by
  have hx : x ^ 2 ∈ S.rightHom.ker :=
    MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (hQ (S.rightHom x)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hx)
  exact ⟨a, ha.symm⟩

private theorem fourFour_lift_swap {P Q : Type*} [Group P] [CommGroup Q]
    (S : GroupExtension FourTimesFourKernel P Q) (x y : P) :
    ∃ b : FourTimesFourKernel, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem fourFour_passive_square_norm {P Q : Type*} [Group P] [CommGroup Q]
    (S : GroupExtension FourTimesFourKernel P Q) (hQ : ∀ q : Q, q ^ 2 = 1)
    (x y : P) (hy : S.conjAct y = 1) (a : FourTimesFourKernel) (ha : y ^ 2 = S.inl a) :
    ∃ b : FourTimesFourKernel, b * S.conjAct x b = 1 ∧ S.conjAct x a = b ^ 2 * a := by
  obtain ⟨c, hc⟩ := fourFour_lift_square S hQ x
  obtain ⟨b, hb⟩ := fourFour_lift_swap S y x
  have hback : y * x = S.inl b⁻¹ * (x * y) := by
    rw [hb, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hnorm := activeSwap_mem_norm_ker S x y _ rfl hy c b⁻¹ hc hback
  have hs := frattini_extension_swap_norm S y x a b ha hb
  rw [hy, MulAut.one_apply, ← pow_two] at hs
  have hn := (activeNorm (S.conjAct x)).ker.inv_mem hnorm
  rw [inv_inv] at hn
  exact ⟨b, hn, hs⟩

private theorem fourFour_cyclic_action_index {P Q : Type*}
    [Group P] [Finite P] [CommGroup Q] (hP : IsPGroup 2 P)
    (S : GroupExtension FourTimesFourKernel P Q) (hΦ : S.inl.range = frattini P)
    (hQ : ∀ q : Q, q ^ 2 = 1) (x : P) (i : Fin 16) (hi : i ≠ 0)
    (hx : S.conjAct x = fourTimesFourAut i)
    (hact : ∀ y : P, S.conjAct y = 1 ∨ S.conjAct y = fourTimesFourAut i) :
    fourFourCyclicIndex i := by
  rcases fourFourCyclic_obstruction_table i hi with h | ⟨j, hj, hchar⟩
  · exact h
  · exfalso
    let K := (fourFourParityChar j).ker.map S.inl
    let : K.Normal := ⟨fun _ hz y => by
      obtain ⟨a, ha, rfl⟩ := hz
      rw [← S.inl_conjAct_comm]
      apply mem_map_of_mem
      change fourFourParityChar j a = 1 at ha
      change fourFourParityChar j (S.conjAct y a) = 1
      rcases hact y with hy | hy
      · rwa [hy, MulAut.one_apply]
      · rw [hy, fourFourParityChar_invariant, ha]⟩
    have hsquare (y : P) : y ^ 2 ∈ K := by
      obtain ⟨a, ha⟩ := fourFour_lift_square S hQ y
      rw [ha]
      apply mem_map_of_mem
      change fourFourParityChar j a = 1
      apply hchar a
      rcases hact y with hy | hy
      · right
        have h := fourFour_passive_square_norm S hQ x y hy a ha
        rwa [hx] at h
      · left
        have hf := fixed_square_of_active_lift S y a ha
        rwa [hy] at hf
    have hK := frattini_le_normal_of_squares_mem hP K hsquare
    rw [← hΦ] at hK
    obtain ⟨a, ha⟩ := fourFourParityChar_nontrivial j hj
    obtain ⟨b, hb, hba⟩ := hK (show S.inl a ∈ S.inl.range from ⟨a, rfl⟩)
    exact ha ((S.inl_injective hba) ▸ MonoidHom.mem_ker.mp hb)

/-- Rank-five groups with a C4 × C4 Frattini subgroup of centralizer index two. -/
def RankFiveFourFourFrattiniIndexTwo (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* FourTimesFourKernel) ∧
    (centralizer (frattini P : Set P)).index = 2

private theorem fourFourRankFiveQuotient_square (q : FourFourRankFiveQuotient) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private theorem rank_five_four_four_cyclic_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 512) (hr : RankFiveFourFourFrattiniIndexTwo P) :
    ∃ (i : Fin 16) (S : GroupExtension FourTimesFourKernel P FourFourRankFiveQuotient) (x : Fin 5 → P),
      fourFourCyclicIndex i ∧ Function.Bijective (elementaryExtensionWord S x) ∧
      S.conjAct (x 0) = fourTimesFourAut i ∧ ∀ j ≠ 0, S.conjAct (x j) = 1 := by
  obtain ⟨d, ⟨u⟩, hi⟩ := hr
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* FourFourRankFiveQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← d]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  have hΦ := S.range_inl_eq_ker_rightHom.trans hker
  let φ := S.quotientActionOfCommKernel
  have hφ : Nat.card φ.range = 2 := by
    change Nat.card S.quotientActionOfCommKernel.range = _
    rw [card_extension_commKernel_action_range, hΦ]
    exact hi
  obtain ⟨w, α, hα, _, hfirst, hrest⟩ := exists_single_active_binary_action 4 φ hφ
  choose x hx using fun j : Fin 5 => S.rightHom_surjective (w (Multiplicative.ofAdd (Pi.single j 1)))
  let T := remarkExtensionQuotient S w.symm
  have hT (j : Fin 5) : T.rightHom (x j) = Multiplicative.ofAdd (Pi.single j 1) := by
    change w.symm (S.rightHom (x j)) = _
    rw [hx j, w.symm_apply_apply]
  have hact (j : Fin 5) :
      S.conjAct (x j) = φ (w (Multiplicative.ofAdd (Pi.single j 1))) := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx j]
  obtain ⟨i, hii⟩ := fourTimesFour_frattini_actions hP S hΦ fourFourRankFiveQuotient_square (x 0)
  have hei : fourTimesFourAut i = α := hii.trans ((hact 0).trans hfirst)
  have hi₀ : i ≠ 0 := by
    intro h
    subst i
    exact hα (hei.symm.trans fourTimesFourAut_zero)
  obtain ⟨β, hβne, hβunique⟩ := (Nat.card_eq_two_iff' (1 : φ.range)).mp hφ
  have hβ : β.val = fourTimesFourAut i := by
    let a := φ.rangeRestrict (S.rightHom (x 0))
    have heq : a.val = fourTimesFourAut i := by
      change φ (S.rightHom (x 0)) = _
      rw [hx 0, hfirst, hei]
    have hne : a ≠ 1 := by
      intro h
      apply hα
      exact hei.symm.trans (heq.symm.trans (congrArg Subtype.val h))
    exact (congrArg Subtype.val (hβunique a hne)).symm.trans heq
  have hposs (y : P) : S.conjAct y = 1 ∨ S.conjAct y = fourTimesFourAut i := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
    let a := φ.rangeRestrict (S.rightHom y)
    by_cases ha : a = 1
    · exact Or.inl (congrArg Subtype.val ha)
    · exact Or.inr ((congrArg Subtype.val (hβunique a ha)).trans hβ)
  have hgood := fourFour_cyclic_action_index hp S hΦ fourFourRankFiveQuotient_square (x 0)
    i hi₀ hii.symm hposs
  exact ⟨i, T, x, hgood, elementaryExtensionWord_bijective_of_binary_lifts T x hT,
    by rw [remarkExtensionQuotient_conjAct]; exact hii.symm,
    fun j hj => by rw [remarkExtensionQuotient_conjAct, hact j, hrest j hj]⟩

end Erdos1160
