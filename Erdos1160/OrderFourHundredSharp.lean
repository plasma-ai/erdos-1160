module

public import Erdos1160.Classes

import all Erdos1160.FrattiniCoordinates
import all Erdos1160.OrderFortyEightNormalTwo
import all Erdos1160.OrderFourHundred
import all Erdos1160.OrderTwicePrimeSquare
import Erdos1160.PrimeSquareAutRankReduction
import Erdos1160.QuinaryMonomialSylow

/-!
# A sharper group count at order 400

For the quinary plane kernel, action images lie in the monomial Sylow
two-subgroup. An order-sixteen complement of rank three has a Frattini
subgroup of order two, which restricts the three generator squares.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private abbrev Cyclic25Kernel := FiniteGrp.of (Multiplicative (ZMod 25))
private abbrev Plane25Kernel := FiniteGrp.of (Multiplicative QuinaryPlane)

private def order400SquareChoices (c : QuinaryMonomial) : List QuinaryMonomial :=
  (List.finRange 32 : List QuinaryMonomial).filter fun x => decide (x ^ 2 = 1 ∨ x ^ 2 = c ^ 2)

private theorem card_order400_square_choices_le (c : QuinaryMonomial) :
    Nat.card {x : QuinaryMonomial // x ^ 2 = 1 ∨ x ^ 2 = c ^ 2} ≤
      (order400SquareChoices c).length := by
  let S := (order400SquareChoices c).toFinset
  let f (a : {x : QuinaryMonomial // x ^ 2 = 1 ∨ x ^ 2 = c ^ 2}) : S :=
    ⟨a.val, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_finRange a.val, decide_eq_true a.property⟩)⟩
  calc
    _ ≤ Nat.card S := Nat.card_le_card_of_injective f fun _ _ h =>
      Subtype.ext (congrArg (fun u : S => u.val) h)
    _ = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ _ := List.toFinset_card_le _

set_option maxRecDepth 4096 in
private theorem order400_square_choices_length_le :
    ∀ c : Fin 32, (order400SquareChoices c).length ≤ 16 := by
  decide +kernel

private theorem order400_square_one_choices_length_le : (order400SquareChoices 1).length ≤ 8 := by
  decide +kernel

private theorem card_order400_actions_of_square_one_on_generators
    {Q : Type*} [Group Q] [Finite Q] (s : Finset Q) (hs : Subgroup.closure (s : Set Q) = ⊤)
    (hsq : ∀ x ∈ s, x ^ 2 = 1) :
    Nat.card (Q →* QuinaryMonomial) ≤ 8 ^ s.card := by
  classical
  let A := {x : QuinaryMonomial // x ^ 2 = 1 ∨ x ^ 2 = (1 : QuinaryMonomial) ^ 2}
  let code (f : Q →* QuinaryMonomial) (x : s) : A :=
    ⟨f x, Or.inl (by rw [← map_pow, hsq x x.property, map_one])⟩
  have hinj : Function.Injective code := by
    intro f g h
    exact MonoidHom.eq_of_eqOn_dense hs fun x hx =>
      congrArg Subtype.val (congrFun h ⟨x, hx⟩)
  calc
    _ ≤ Nat.card (s → A) := Nat.card_le_card_of_injective code hinj
    _ = Nat.card A ^ s.card := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe]
    _ ≤ _ := Nat.pow_le_pow_left
      ((card_order400_square_choices_le 1).trans order400_square_one_choices_length_le) _

private theorem card_order400_actions_rank_three_le
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 16) (hrank : Group.rank Q = 3) :
    Nat.card (Q →* QuinaryMonomial) ≤ 8192 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 Q := IsPGroup.of_card (n := 4) hQ
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec Q
  rw [hrank] at hs
  by_cases hall : ∀ x ∈ s, x ^ 2 = 1
  · exact (card_order400_actions_of_square_one_on_generators s hgen hall).trans
      (by rw [hs]; decide)
  push Not at hall
  obtain ⟨x, hx, hxsq⟩ := hall
  let i₀ : s := ⟨x, hx⟩
  let R := {i : s // i ≠ i₀}
  have hR : Nat.card R = 2 := by
    have hcard : Nat.card (Option R) = 3 :=
      (Nat.card_congr (Equiv.optionSubtypeNe i₀)).trans (by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs])
    rw [Finite.card_option] at hcard
    omega
  have hfr := (frattini Q).card_mul_index
  rw [(frattini Q).index_eq_card, card_frattini_quotient_two_pow_rank hp, hrank, hQ] at hfr
  have hfrcard : Nat.card (frattini Q) = 2 := by omega
  let z : frattini Q := ⟨x ^ 2, sq_mem_frattini_of_isPGroup_two hp x⟩
  have hz : z ≠ 1 := fun h => hxsq (congrArg Subtype.val h)
  obtain ⟨t, _, ht⟩ := (Nat.card_eq_two_iff' (1 : frattini Q)).mp hfrcard
  have hsq (y : Q) : y ^ 2 = 1 ∨ y ^ 2 = x ^ 2 := by
    let w : frattini Q := ⟨y ^ 2, sq_mem_frattini_of_isPGroup_two hp y⟩
    by_cases hw : w = 1
    · exact Or.inl (congrArg Subtype.val hw)
    · exact Or.inr (congrArg Subtype.val ((ht w hw).trans (ht z hz).symm))
  let A (c : QuinaryMonomial) := {y : QuinaryMonomial // y ^ 2 = 1 ∨ y ^ 2 = c ^ 2}
  let code (f : Q →* QuinaryMonomial) : Σ c : QuinaryMonomial, R → A c :=
    ⟨f x, fun i => ⟨f i.val, by
      rcases hsq (i.val : Q) with h | h
      · exact Or.inl (by rw [← map_pow, h, map_one])
      · exact Or.inr (by rw [← map_pow, ← map_pow, h])⟩⟩
  have hinj : Function.Injective code := by
    intro f g h
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro y hy
    by_cases hiy : (⟨y, hy⟩ : s) = i₀
    · have he : y = x := congrArg Subtype.val hiy
      simpa only [he] using congrArg Sigma.fst h
    · let i : R := ⟨⟨y, hy⟩, hiy⟩
      exact congrArg (fun p : Σ c : QuinaryMonomial, R → A c => (p.2 i).val) h
  have hlim (c : QuinaryMonomial) : Nat.card (R → A c) ≤ 16 ^ 2 := by
    rw [Nat.card_fun, hR]
    exact Nat.pow_le_pow_left
      ((card_order400_square_choices_le c).trans (order400_square_choices_length_le c)) _
  calc
    _ ≤ Nat.card (Σ c : QuinaryMonomial, R → A c) :=
      Nat.card_le_card_of_injective code hinj
    _ = ∑ c : QuinaryMonomial, Nat.card (R → A c) := Nat.card_sigma
    _ ≤ ∑ _ : QuinaryMonomial, 16 ^ 2 := sum_le_sum fun c _ => hlim c
    _ = 8192 := by
      rw [sum_const, nsmul_eq_mul, card_univ,
        show Fintype.card QuinaryMonomial = 32 from Fintype.card_fin 32]
      decide

private theorem card_order400_actions_rank_le_three
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 16) (hrank : Group.rank Q ≤ 3) :
    Nat.card (Q →* QuinaryMonomial) ≤ 8192 := by
  by_cases h3 : Group.rank Q = 3
  · exact card_order400_actions_rank_three_le Q hQ h3
  have h2 : Group.rank Q ≤ 2 := by omega
  calc
    _ ≤ Nat.card QuinaryMonomial ^ Group.rank Q := card_monoidHom_le_card_pow_rank
    _ = 32 ^ Group.rank Q := by rw [show Nat.card QuinaryMonomial = 32 from Nat.card_fin 32]
    _ ≤ 32 ^ 2 := Nat.pow_le_pow_right (by decide) h2
    _ ≤ 8192 := by decide

private theorem plane25_order400_split_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 16) (B : ℕ)
    (hB : Nat.card (Q →* QuinaryMonomial) ≤ B) :
    gWith (HasSplitPresentation Plane25Kernel Q) 400 ≤ B := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, ⟨e⟩⟩ := exists_sylow_two_equiv_quinaryMonomial
  let rep (φ : Q →* QuinaryMonomial) : Q →* MulAut Plane25Kernel :=
    S.toSubgroup.subtype.comp (e.symm.toMonoidHom.comp φ)
  let : Finite (Q →* QuinaryMonomial) := Finite.of_injective
    (fun f : Q →* QuinaryMonomial => (f : Q → QuinaryMonomial)) DFunLike.coe_injective
  apply gWith_split_le_of_representatives Plane25Kernel Q 400 B
  refine ⟨Q →* QuinaryMonomial, inferInstance, rep, hB, ?_⟩
  intro φ
  obtain ⟨ψ, hψ⟩ := exists_sylow_action_representatives (IsPGroup.of_card (n := 4) hQ) S φ
  refine ⟨e.toMonoidHom.comp ψ, ?_⟩
  have he : rep (e.toMonoidHom.comp ψ) = S.toSubgroup.subtype.comp ψ := by
    apply MonoidHom.ext
    intro x
    change S.toSubgroup.subtype (e.symm (e (ψ x))) = S.toSubgroup.subtype (ψ x)
    rw [e.symm_apply_apply]
  rw [he]
  exact hψ

private theorem order400_split_by_complement_le (N : FiniteGrp.{0}) (B : ℕ)
    (R : FiniteGrp.{0} → Prop)
    (htransport : ∀ Q Q' : FiniteGrp.{0}, (Q' ≃* Q) → R Q → R Q')
    (hB : ∀ Q : FiniteGrp.{0}, Nat.card Q = 16 → R Q → gWith (HasSplitPresentation N Q) 400 ≤ B) :
    gWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = 16 ∧ R Q ∧ HasSplitPresentation N Q E) 400 ≤
      14 * B := by
  refine (gWith_by_kernel_le (fun Q E => R Q ∧ HasSplitPresentation N Q E) 16 400 B ?_ ?_).trans
    (Nat.mul_le_mul_right B g_sixteen_le_fourteen)
  · rintro Q Q' E e ⟨hR, φ, ⟨u⟩⟩
    exact ⟨htransport Q Q' e hR, _, ⟨u.trans (SemidirectProduct.congr' (MulEquiv.refl N) e.symm)⟩⟩
  · intro Q hQ
    by_cases hR : R Q
    · simpa only [hR, true_and] using hB Q hQ hR
    · simp [gWith, hR]

/-- The normal Sylow families give at most 124160 classes at order 400. -/
theorem g_four_hundred_le_124160 : g 400 ≤ 124160 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E4 := FiniteGrp.of (Multiplicative (Fin 4 → ZMod 2))
  let A := classesWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = 16 ∧
    Group.rank Q ≤ 3 ∧ HasSplitPresentation Plane25Kernel Q E) 400
  let B := classesWith (HasSplitPresentation Plane25Kernel E4) 400
  let C := classesWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = 16 ∧
    True ∧ HasSplitPresentation Cyclic25Kernel Q E) 400
  let D := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 16 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 25 ∧ True ∧ HasSplitPresentation N Q E) 400
  have hE4card : Nat.card E4 = 16 := by
    change Nat.card (Fin 4 → ZMod 2) = 16
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    rfl
  have hcount (d : ℕ) (hd : d ∣ 16) (he : d ≡ 1 [MOD 5]) : d = 1 ∨ d = 16 := by
    have hd16 := Nat.le_of_dvd (by decide : 0 < 16) hd
    have h : ∀ x : Fin 17, (x : ℕ) ∣ 16 → (x : ℕ) ≡ 1 [MOD 5] → (x : ℕ) = 1 ∨ (x : ℕ) = 16 := by
      decide +kernel
    exact h ⟨d, by omega⟩ hd he
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 400} ⊆ ((A ∪ B) ∪ C) ∪ D := by
    rintro _ ⟨G, hG, rfl⟩
    rcases split_prime_sq_mul_of_sylow_count_eq_one_or_index (p := 5) (m := 16)
      (by decide) hcount G hG with ⟨N, Q, hN, hQ, ⟨φ, ⟨u⟩⟩⟩ | ⟨N, Q, hN, hQ, hs⟩
    · rcases order_prime_square_models Nat.prime_five N hN with hc | he
      · obtain ⟨e⟩ := hc
        let eN : N ≃* Cyclic25Kernel := e
        let w := SemidirectProduct.congr' (φ₁ := φ) eN (MulEquiv.refl Q)
        exact Or.inl (Or.inr ⟨G, ⟨hG, Q, hQ, trivial, _, ⟨u.trans w⟩⟩, rfl⟩)
      · obtain ⟨e⟩ := he
        let eN : N ≃* Plane25Kernel := e
        by_cases hQl : Group.rank Q ≤ 3
        · let w := SemidirectProduct.congr' (φ₁ := φ) eN (MulEquiv.refl Q)
          exact Or.inl (Or.inl (Or.inl ⟨G, ⟨hG, Q, hQ, hQl, _, ⟨u.trans w⟩⟩, rfl⟩))
        · have hQle := rank_le_of_card_two_pow Q (a := 4) hQ
          obtain ⟨f⟩ := (cls_eq_iff _ E4).mp
            (cls_eq_binaryFour_of_rank (IsPGroup.of_card (n := 4) hQ) hQ (by omega))
          let w := SemidirectProduct.congr' (φ₁ := φ) eN f
          exact Or.inl (Or.inl (Or.inr ⟨G, ⟨hG, _, ⟨u.trans w⟩⟩, rfl⟩))
    · exact Or.inr ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hs⟩, rfl⟩
  have hA : A.ncard ≤ 14 * 8192 :=
    order400_split_by_complement_le Plane25Kernel 8192 (fun Q => Group.rank Q ≤ 3)
      (fun _ _ e hr => (Group.rank_congr e).trans_le hr)
      (fun Q hQ hr => plane25_order400_split_le Q hQ 8192 (card_order400_actions_rank_le_three Q hQ hr))
  have hB : B.ncard ≤ 4096 := by
    have hsq (x : E4) : x ^ 2 = 1 := by
      rw [pow_two]
      apply Multiplicative.toAdd.injective
      funext i
      change x.toAdd i + x.toAdd i = 0
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide +kernel, zero_mul]
    obtain ⟨s, hs, hgen⟩ := Group.rank_spec E4
    have hsize := hs.trans_le (rank_le_of_card_two_pow E4 (a := 4) hE4card)
    exact plane25_order400_split_le E4 hE4card 4096
      ((card_order400_actions_of_square_one_on_generators s hgen (fun x _ => hsq x)).trans
        (Nat.pow_le_pow_right (by decide) hsize))
  have hC : C.ncard ≤ 14 * 256 := by
    apply order400_split_by_complement_le Cyclic25Kernel 256 (fun _ => True) (by intros; trivial)
    intro Q hQ _
    let S : Sylow 2 (MulAut Cyclic25Kernel) := default
    let : IsCyclic Cyclic25Kernel := inferInstanceAs (IsCyclic (Multiplicative (ZMod 25)))
    have hK : Nat.card Cyclic25Kernel = 5 ^ 2 := by
      change Nat.card (Multiplicative (ZMod 25)) = 5 ^ 2
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      rfl
    have hS : Nat.card S ≤ 4 :=
      Nat.le_of_dvd (by decide) (card_sylow_two_mulAut_cyclic_prime_square_dvd (by decide) hK S)
    exact gWith_split_le_of_sylow_aut Cyclic25Kernel Q 400 4 4 (IsPGroup.of_card (n := 4) hQ)
      (rank_le_of_card_two_pow Q (a := 4) hQ) S hS (by decide)
  have hD : D.ncard ≤ 14 * (2 * 8 ^ 2) := by
    have h := gWith_split_le_of_kernel_and_complement_bounds 16 25 400 (8 ^ 2)
      (fun _ => True) (fun _ _ _ _ => trivial)
      (fun N Q hN hQ _ => order_four_hundred_five_actions_le N Q hN hQ)
    exact h.trans (Nat.mul_le_mul g_sixteen_le_fourteen (Nat.mul_le_mul_right _ (g_prime_sq Nat.prime_five).le))
  have hFinAB : (A ∪ B).Finite := (classesWith_finite _ _).union (classesWith_finite _ _)
  have hFin : (((A ∪ B) ∪ C) ∪ D).Finite :=
    (hFinAB.union (classesWith_finite _ _)).union (classesWith_finite _ _)
  calc
    g 400 ≤ (((A ∪ B) ∪ C) ∪ D).ncard := Set.ncard_le_ncard hcover hFin
    _ ≤ ((A.ncard + B.ncard) + C.ncard) + D.ncard := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add_right (Set.ncard_union_le _ _) _)) _)
    _ ≤ 124160 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hB) hC) hD

end Erdos1160

/-- info: 'Erdos1160.g_four_hundred_le_124160' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_four_hundred_le_124160
