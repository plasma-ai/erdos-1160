module

public import Erdos1160.OrderOneHundredEightNonnormalCount
import all Erdos1160.OrderOneHundredEightNonnormalCount
import all Erdos1160.KleinOddActions
import all Erdos1160.KleinOddActionBound
import Erdos1160.OrderOneHundredEightNormalCount
import Erdos1160.TernaryFrattiniRank
import Mathlib.Data.Fintype.Perm

/-!
# Counting the nonnormal Sylow three family at order 108

Odd-order actions on the Klein four group take values in the alternating
group on the three nonidentity elements. Swapping two coordinates in the
kernel inverts those values. The order-27 complement has at most two
generators unless it is elementary abelian.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory
open scoped BigOperators

namespace Erdos1160

private abbrev KleinKernel := Multiplicative (ZMod 2 × ZMod 2)
private abbrev Three := Multiplicative (ZMod 3)

private def kleinReflection : MulAut KleinKernel :=
  (AddEquiv.prodComm : ZMod 2 × ZMod 2 ≃+ ZMod 2 × ZMod 2).toMultiplicative

section

local instance orderOneHundredEightNonnormalSharpDecidableEq : DecidableEq (Multiplicative (ZMod 2 × ZMod 2)) :=
  inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2))

private theorem kleinReflection_inverts_perm : ∀ σ : Equiv.Perm Nonidentity, σ ^ 3 = 1 →
    kleinPerm kleinReflection * σ * (kleinPerm kleinReflection)⁻¹ = σ⁻¹ := by
  decide +kernel

end

private theorem kleinReflection_inverts (σ : alternatingGroup Nonidentity) :
    kleinPerm kleinReflection * (σ : Equiv.Perm Nonidentity) * (kleinPerm kleinReflection)⁻¹ =
      (σ : Equiv.Perm Nonidentity)⁻¹ := by
  apply kleinReflection_inverts_perm
  have h := pow_card_eq_one' (x := σ)
  rw [card_alternating_nonidentity] at h
  exact congrArg Subtype.val h

private def ternaryTupleNumber {d : ℕ} (a : Fin d → ZMod 3) : ℕ :=
  ∑ i, 3 ^ i.val * (a i).val

private def ternaryTupleRepresentatives (d : ℕ) : Set (Fin d → ZMod 3) :=
  {a | ternaryTupleNumber a ≤ ternaryTupleNumber (-a)}

private theorem card_ternaryTupleRepresentatives_le (d : ℕ) (hd : d ≤ 3) :
    Nat.card (ternaryTupleRepresentatives d) ≤ 5 + if d = 3 then 9 else 0 := by
  let : DecidablePred (· ∈ ternaryTupleRepresentatives d) := fun a =>
    inferInstanceAs (Decidable (ternaryTupleNumber a ≤ ternaryTupleNumber (-a)))
  rw [Nat.card_eq_fintype_card]
  interval_cases d <;> decide +kernel

private theorem exists_klein_action_representatives_le_rank_three (P : Type) [Group P] [Finite P]
    (hOdd : Odd (Nat.card P)) (hd : Group.rank P ≤ 3) :
    ∃ A : Set (P →* MulAut KleinKernel),
      Nat.card A ≤ 5 + (if Group.rank P = 3 then 9 else 0) ∧
      ∀ φ : P →* MulAut KleinKernel, ∃ ψ : A,
        Nonempty (KleinKernel ⋊[φ] P ≃* KleinKernel ⋊[ψ.val] P) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hC : Nat.card Three = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec P
  let e : Fin (Group.rank P) ≃ ↥s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hs])
  let u := mulEquivOfPrimeCardEq card_alternating_nonidentity hC
  let encode (φ : P →* MulAut KleinKernel) (i : Fin (Group.rank P)) :=
    (u (toEvenPermutations hOdd φ (e i))).toAdd
  have henc : Function.Injective encode := by
    intro φ ψ he
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro x hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    have h := congrFun he i
    change (u (toEvenPermutations hOdd φ (e i))).toAdd =
      (u (toEvenPermutations hOdd ψ (e i))).toAdd at h
    rw [hi] at h
    exact kleinPerm_injective (congrArg Subtype.val (u.injective (Multiplicative.toAdd.injective h)))
  let flip (φ : P →* MulAut KleinKernel) := (MulAut.congr kleinReflection).toMonoidHom.comp φ
  have hflip (φ : P →* MulAut KleinKernel) : encode (flip φ) = -encode φ := by
    have hpoint (x : P) : toEvenPermutations hOdd (flip φ) x =
        (toEvenPermutations hOdd φ x)⁻¹ := by
      apply Subtype.ext
      change kleinPerm (kleinReflection * φ x * kleinReflection⁻¹) = (kleinPerm (φ x))⁻¹
      rw [map_mul, map_mul, map_inv]
      exact kleinReflection_inverts (toEvenPermutations hOdd φ x)
    funext i
    change (u (toEvenPermutations hOdd (flip φ) (e i))).toAdd =
      -(u (toEvenPermutations hOdd φ (e i))).toAdd
    rw [hpoint, map_inv]
    rfl
  let A : Set (P →* MulAut KleinKernel) :=
    {φ | encode φ ∈ ternaryTupleRepresentatives (Group.rank P)}
  refine ⟨A, ?_, ?_⟩
  · let f (φ : A) : ternaryTupleRepresentatives (Group.rank P) := ⟨encode φ.val, φ.property⟩
    exact (Nat.card_le_card_of_injective f
      (fun φ ψ h => Subtype.ext (henc (congrArg Subtype.val h)))).trans
      (card_ternaryTupleRepresentatives_le _ hd)
  · intro φ
    by_cases hmem : φ ∈ A
    · exact ⟨⟨φ, hmem⟩, ⟨MulEquiv.refl _⟩⟩
    · have hnot : ¬ ternaryTupleNumber (encode φ) ≤ ternaryTupleNumber (-encode φ) := hmem
      have hnew : flip φ ∈ A := by
        change ternaryTupleNumber (encode (flip φ)) ≤ ternaryTupleNumber (-encode (flip φ))
        rw [hflip, neg_neg]
        exact (lt_of_not_ge hnot).le
      exact ⟨⟨flip φ, hnew⟩, ⟨SemidirectProduct.congr' kleinReflection (MulEquiv.refl P)⟩⟩

/-- At most thirty-four groups of order 108 have a nonnormal Sylow three subgroup. -/
theorem gWith_order_one_hundred_eight_nonnormal_three_le_thirty_four :
    gWith (fun G : FiniteGrp.{0} => ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 27) 108 ≤ 34 := by
  classical
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 27}
  let : Fintype X := (classes_finite 27).fintype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hp (x : X) : Nat.card (P x) = 27 := x.property.choose_spec.1
  have hcls (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  let y : X := ⟨cls elementaryTernaryTwentySeven, elementaryTernaryTwentySeven,
    elementaryTernaryTwentySeven_card, rfl⟩
  have hy (x : X) : Nonempty (P x ≃* elementaryTernaryTwentySeven) ↔ x = y := by
    rw [← cls_eq_iff, hcls x]
    change x.val = y.val ↔ x = y
    exact Subtype.ext_iff.symm
  have hOdd (x : X) : Odd (Nat.card (P x)) := hp x ▸ (by decide : Odd 27)
  have hrank (x : X) : Group.rank (P x) ≤ 3 := by
    obtain ⟨e⟩ := frattini_ternary_coordinates_rank (IsPGroup.of_card (n := 3) (hp x))
    exact (order_twenty_seven_frattini_dimension (hp x) e).1
  choose A hA hcover using fun x : X => exists_klein_action_representatives_le_rank_three (P x) (hOdd x) (hrank x)
  let : Finite (MulAut KleinKernel) := Finite.of_injective
    (fun e : MulAut KleinKernel => (e : KleinKernel → KleinKernel)) DFunLike.coe_injective
  let (x : X) : Finite (P x →* MulAut KleinKernel) := Finite.of_injective
    (fun φ : P x →* MulAut KleinKernel => (φ : P x → MulAut KleinKernel)) DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] (φ : D →* MulAut KleinKernel) : Finite (KleinKernel ⋊[φ] D) :=
    Finite.of_equiv (KleinKernel × D) SemidirectProduct.equivProd.symm
  let F (s : Σ x : X, A x) := cls (FiniteGrp.of (KleinKernel ⋊[s.2.val] P s.1))
  have hsub : classesWith (fun G : FiniteGrp.{0} => ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 27) 108 ⊆
      Set.range F := by
    rintro _ ⟨G, ⟨hG, hN⟩, rfl⟩
    obtain ⟨P', hP', φ, ⟨e⟩⟩ := nonnormal_three_models_108 G hG hN
    let x : X := ⟨cls P', P', hP', rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff P' (P x)).mp (hcls x).symm
    let ψ := (MulAut.congr (MulEquiv.refl KleinKernel)).toMonoidHom.comp (φ.comp u.symm.toMonoidHom)
    let v := SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl KleinKernel) u
    obtain ⟨θ, ⟨w⟩⟩ := hcover x ψ
    exact ⟨⟨x, θ⟩, (cls_eq_iff _ _).2 ⟨(e.trans (v.trans w)).symm⟩⟩
  have hsize (x : X) : Nat.card (A x) ≤ 5 + if x = y then 9 else 0 := by
    by_cases hx : x = y
    · rw [ite_eq_left hx]
      exact (hA x).trans (by split <;> decide)
    · have hr := rank_order_twenty_seven_le_two (hp x) (fun he => hx ((hy x).mp he))
      have hn : Group.rank (P x) ≠ 3 := by omega
      simpa only [ite_eq_right hx, ite_eq_right hn] using hA x
  have hcard : Fintype.card X = 5 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact g_twenty_seven
  calc
    _ ≤ (Set.range F).ncard := Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card (Σ x : X, A x) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ x : X, Nat.card (A x) := Nat.card_sigma
    _ ≤ ∑ x : X, (5 + if x = y then 9 else 0) := Finset.sum_le_sum fun x _ => hsize x
    _ = 34 := by simp [Finset.sum_add_distrib, hcard]

/--
info: 'Erdos1160.gWith_order_one_hundred_eight_nonnormal_three_le_thirty_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_order_one_hundred_eight_nonnormal_three_le_thirty_four

end Erdos1160
