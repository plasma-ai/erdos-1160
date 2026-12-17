module

public import Erdos1160.OddTwentyOneCayleyCoreBound
public import Erdos1160.OrderThreeHundredThirtySix
import Erdos1160.External.Burnside.Burnside
import Erdos1160.OrderOneHundredSixtyEightGeneration
import all Erdos1160.OrderThreeHundredThirtySix
import all Erdos1160.OddTwentyOnePrimitiveCore
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Marked generators for nonsolvable quotients of odd part twenty-one -/

@[expose] public section

namespace Erdos1160

local instance order5376CoreQuotientsPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Both relevant core quotients have eight Sylow sevens. -/
def OddTwentyOneNonsolvableCoreModel (Q : FiniteGrp.{0}) : Prop :=
  ¬ Group.IsSolvable Q ∧ Nat.card (Sylow 7 Q) = 8 ∧
    ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥

theorem gWith_order336_oddTwentyOneNonsolvableCoreModel_le :
    gWith OddTwentyOneNonsolvableCoreModel 336 ≤ 120 := by
  apply (Higman.gWith_le_of_order_cover (Q := HasOrder336FaithfulModel) _).trans
    gWith_order336_faithful_model_le
  rintro G hG ⟨hns, _, hcore⟩
  have hdeny (K : Subgroup G) [K.Normal] (hk : Nat.card K = 3 ∨ Nat.card K = 6 ∨ Nat.card K = 7) :
      False := by
    have hprod := K.card_mul_index
    rw [K.index_eq_card, hG] at hprod
    have hsolK : Group.IsSolvable K := by
      apply solvable_of_dvd_binary_mul_twenty_one_of_forbidden_prime (u := 4)
      · rw [show (2 : ℕ) ^ 4 * 21 = 336 by decide, ← hG]; exact K.card_subgroup_dvd_card
      · rcases hk with hk | hk | hk <;> rw [hk] <;> decide
    have hsolQ : Group.IsSolvable (G ⧸ K) := by
      apply solvable_of_dvd_binary_mul_twenty_one_of_forbidden_prime (u := 4)
      · rw [show (2 : ℕ) ^ 4 * 21 = 336 by decide, ← hG]; exact K.card_quotient_dvd_card
      · rcases hk with hk | hk | hk <;> rw [hk] at hprod <;> omega
    exact hns (Group.isSolvable_of_subgroup_quotient K)
  have hn : ¬ HasNormalPrime 7 G := fun ⟨K, hK, hk⟩ => by
    let : K.Normal := hK
    exact hdeny K (Or.inr (Or.inr hk))
  rcases order336_of_nonnormal_seven_with_marked_mover hG hn with h | ⟨f, hk | hk | hk⟩
  · exact h
  · have h := hcore f.ker inferInstance (IsPGroup.of_card (n := 1) hk)
    rw [h, Subgroup.card_bot] at hk
    contradiction
  · exact (hdeny f.ker (Or.inl hk)).elim
  · exact (hdeny f.ker (Or.inr (Or.inl hk))).elim

private theorem exists_outside_subgroup {Q : Type} [Group Q] (H : Subgroup Q) (hne : H ≠ ⊤) :
    ∃ t : Q, t ∉ H := not_forall.mp fun hall => hne ((Subgroup.eq_top_iff' H).2 hall)

private theorem exists_marking_168 {Q : Type} [Group Q] [Finite Q] (hQ : Nat.card Q = 168)
    (h8 : Nat.card (Sylow 7 Q) = 8) :
    ∃ (H : Subgroup Q) (t : Q), Nat.card H = 21 ∧ H ⊔ Subgroup.closure {t} = ⊤ := by
  let P : Sylow 7 Q := Classical.choice inferInstance
  let H := Subgroup.normalizer (P : Set Q)
  have hi : H.index = 8 := P.card_eq_index_normalizer.symm.trans h8
  have hH : Nat.card H = 21 := by
    have h := H.card_mul_index
    rw [hi, hQ] at h
    omega
  obtain ⟨t, ht⟩ := exists_outside_subgroup H (by
    intro hh; rw [hh, Subgroup.index_top] at hi; contradiction)
  refine ⟨H, t, hH, ?_⟩
  have hgen := closure_union_normalizer_sylow_seven_eq_top hQ P h8 t ht
  simpa only [H, Subgroup.closure_union, Subgroup.closure_eq] using hgen

theorem exists_one_marked_generator_of_order168 {Q : Type} [Group Q] [Finite Q]
    (hQ : Nat.card Q = 168) (h8 : Nat.card (Sylow 7 Q) = 8) :
    ∃ (H : Subgroup Q) (x : Fin 1 → Q), Nat.card H = 21 ∧ H ⊔ Subgroup.closure (Set.range x) = ⊤ := by
  obtain ⟨H, t, hH, hgen⟩ := exists_marking_168 hQ h8
  exact ⟨H, fun _ => t, hH, by simpa using hgen⟩

open Subgroup

private theorem exists_moving_conjugate {G : Type} [Group G] {J K : Subgroup G}
    (hK : K ≠ ⊤) (hJ : ¬ J.Normal) :
    ∃ x : G, x ∉ K ∧ ∃ y ∈ J, x * y * x⁻¹ ∉ J := by
  by_contra! h
  obtain ⟨t, ht⟩ : ∃ t : G, t ∉ K :=
    not_forall.mp fun hall => hK ((Subgroup.eq_top_iff' K).2 hall)
  apply hJ
  constructor
  intro y hy x
  by_cases hx : x ∈ K
  · have hxt : x * t⁻¹ ∉ K := fun hm =>
      ht (K.inv_mem_iff.mp ((K.mul_mem_cancel_left hx).mp hm))
    simpa [mul_assoc] using h _ hxt _ (h t ht y hy)
  exact h x hx y hy

/-- In the subgroup of index two, the normalizer of a Sylow seven is maximal.
An element outside the subgroup that moves the normalizer completes the generators. -/
theorem exists_one_marked_generator_of_order336 {Q : FiniteGrp.{0}}
    (hQ : Nat.card Q = 336) (h : OddTwentyOneNonsolvableCoreModel Q) :
    ∃ (H : Subgroup Q) (x : Fin 1 → Q), Nat.card H = 21 ∧
      H ⊔ Subgroup.closure (Set.range x) = ⊤ := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  obtain ⟨K, hn, hidx, hK, h8K, _, _, _⟩ :=
    exists_sign_kernel_order_one_hundred_sixty_eight_of_card_three_hundred_thirty_six
      hQ h.2.1 h.1 h.2.2
  let : K.Normal := hn
  let P : Sylow 7 K := default
  let H := normalizer (P : Set K)
  have hH : Nat.card H = 21 := by
    have hi : H.index = 8 := P.card_eq_index_normalizer.symm.trans h8K
    have he := H.card_mul_index
    rw [hi, hK] at he
    omega
  let J := H.map K.subtype
  have hJ : Nat.card J = 21 := (H.card_map_of_injective K.subtype_injective).trans hH
  have hnot : ¬ J.Normal := by
    intro hj
    let : J.Normal := hj
    let : Group.IsSolvable J := burnside_solvable (p := 3) (q := 7) (a := 1) (b := 1) hJ
    have hc : Nat.card (Q ⧸ J) = 2 ^ 4 := by
      have he := J.card_mul_index
      rw [J.index_eq_card, hJ, hQ] at he
      omega
    let : Group.IsNilpotent (Q ⧸ J) := (IsPGroup.of_card hc).isNilpotent
    exact h.1 (Group.isSolvable_of_subgroup_quotient J)
  obtain ⟨x, hx, y, hy, hm⟩ := exists_moving_conjugate (K := K) (by
    intro he; rw [he, index_top] at hidx; contradiction) hnot
  let L := J ⊔ Subgroup.closure ({x} : Set Q)
  have hxL : x ∈ L := (show Subgroup.closure ({x} : Set Q) ≤ L from le_sup_right)
    (subset_closure (by simp))
  let z : K := ⟨x * y * x⁻¹, hn.conj_mem y (map_subtype_le H hy) x⟩
  have hz : z ∉ H := fun hz => hm ⟨z, hz, rfl⟩
  have hKL : K ≤ L := by
    have he := congrArg (Subgroup.map K.subtype)
      (closure_union_normalizer_sylow_seven_eq_top hK P h8K z hz)
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.map_sup,
      MonoidHom.map_closure, Subgroup.map_top, Subgroup.range_subtype] at he
    rw [← he]
    apply sup_le le_sup_left
    rw [Set.image_singleton]
    exact (Subgroup.closure_le L).mpr (Set.singleton_subset_iff.mpr
      (L.mul_mem (L.mul_mem hxL ((show J ≤ L from le_sup_left) hy))
        (L.inv_mem hxL)))
  refine ⟨J, fun _ => x, hJ, ?_⟩
  have hlt : K < L := lt_of_le_of_ne hKL (fun he => hx (he.symm ▸ hxL))
  have he : L = ⊤ := by
    apply Subgroup.eq_top_of_le_card
    have hd := Subgroup.card_dvd_of_le hKL
    have hh := Subgroup.card_lt_of_lt hlt
    rw [hK] at hd hh
    rw [hQ]
    omega
  simpa [L] using he

theorem exists_two_marked_generators_of_order336 {Q : FiniteGrp.{0}}
    (hQ : Nat.card Q = 336) (h : OddTwentyOneNonsolvableCoreModel Q) :
    ∃ (H : Subgroup Q) (x : Fin 2 → Q), Nat.card H = 21 ∧ H ⊔ Subgroup.closure (Set.range x) = ⊤ := by
  obtain ⟨H, x, hH, hgen⟩ := exists_one_marked_generator_of_order336 hQ h
  refine ⟨H, fun _ => x 0, hH, ?_⟩
  apply top_unique
  rw [← hgen]
  exact sup_le_sup_left (Subgroup.closure_mono (by
    rintro _ ⟨i, rfl⟩
    exact ⟨0, by rw [Subsingleton.elim i 0]⟩)) _

end Erdos1160

/-- info: 'Erdos1160.exists_one_marked_generator_of_order336' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_one_marked_generator_of_order336
