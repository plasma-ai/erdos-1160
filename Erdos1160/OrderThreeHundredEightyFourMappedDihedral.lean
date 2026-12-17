module

public import Erdos1160.OrderThreeHundredEightyFourRepresentativeBound
import all Erdos1160.OrderThreeHundredEightyFourRepresentativeBound
import all Erdos1160.OrderThreeHundredEightyFourMapped
import all Erdos1160.OrderThreeHundredEightyFourDihedral
import all Erdos1160.OrderThreeHundredEightyFourBudget
import Erdos1160.OrderOneHundredTwentyEightQuotients
import Erdos1160.OrderSixtyFourRootIsomCoverage

/-!
# Order-384 dihedral counts over the checked order-64 representatives
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private theorem order_sixty_four_rank_le_mapped_root_count {d n : ℕ} (hd : d ≤ 4)
    (rep : Fin n → Order128RootChart) (maps : Array (Fin 1060 × Fin n × ℕ)) (inverse : Array ℕ)
    (hsource : Order128MappedRootSourceCover d maps)
    (hmap : Order128RootMapsChecked rep maps inverse) :
    orderSixtyFourRankCount d ≤ n := by
  classical
  let cocycle (j : Fin n) := order64DecodedCocycle (rep j).parentIndex (rep j).parentRoot
  let model (j : Fin n) := if hj : IsCentralTwoCocycle (cocycle j)
    then cls (centralTwoModel (cocycle j) hj) else cls (FiniteGrp.of (Multiplicative (ZMod 2)))
  have hcover : classesWith (fun G : FiniteGrp.{0} => Group.rank G = d) 64 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hr⟩, rfl⟩
    obtain ⟨i, k, hi, hk, hf, ⟨e⟩⟩ := order_sixty_four_nonsplit_root_model hG (hr.trans_le hd)
    obtain ⟨r, hparent, hroot⟩ := hsource i k (hi.trans hr) hk
    subst i
    subst k
    let row := maps[r.val]
    let source := order128Certificate row.1
    obtain ⟨hrep, ⟨f⟩⟩ : ∃ hrep : IsCentralTwoCocycle (cocycle row.2.1),
        Nonempty (centralTwoModel (order64DecodedCocycle source.parentIndex source.parentRoot) hf ≃*
          centralTwoModel (cocycle row.2.1) hrep) := by
      rcases hmap r with h | h
      · change source = rep row.2.1 at h
        change ∃ hrep : IsCentralTwoCocycle
            (order64DecodedCocycle (rep row.2.1).parentIndex (rep row.2.1).parentRoot),
          Nonempty (centralTwoModel (order64DecodedCocycle source.parentIndex source.parentRoot) hf ≃*
            centralTwoModel (order64DecodedCocycle (rep row.2.1).parentIndex
              (rep row.2.1).parentRoot) hrep)
        rw [← h]
        exact ⟨hf, ⟨MulEquiv.refl _⟩⟩
      · exact Order128RootChart.root_iso_of_check source (rep row.2.1) row.2.2 inverse[r.val]! h hf
    refine ⟨row.2.1, ?_⟩
    rw [show model row.2.1 = cls (centralTwoModel (cocycle row.2.1) hrep) by simp [model, hrep]]
    exact (cls_eq_iff _ _).mpr ⟨f.symm.trans e⟩
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card (Fin n) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = n := Nat.card_fin n

/-- The order-64 rank-three and rank-four covers have 137 and 68 isomorphism classes at most. -/
theorem order_sixty_four_rank_three_four_mapped_caps :
    orderSixtyFourRankCount 3 ≤ 137 ∧ orderSixtyFourRankCount 4 ≤ 68 :=
  ⟨order_sixty_four_rank_le_mapped_root_count (by decide) _ _ _
      order64_rank_three_root_isom_source_cover checkedRankThreeRootMaps,
    order_sixty_four_rank_le_mapped_root_count (by decide) _ _ _
      order64_rank_four_root_isom_source_cover checkedRankFourRootMaps⟩

/-- At most 837,984 classes of order 384 have a dihedral quotient whose
rotation fixes at most four points of its order-64 kernel. -/
theorem gWith_order_three_hundred_eighty_four_dihedral_le_837984 :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧
      HasAtMostFixedDihedralRotation N 4 E) 384 ≤ 837984 := by
  let P (N E : FiniteGrp.{0}) := HasAtMostFixedDihedralRotation N 4 E
  let Q (r : Fin 7) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧ Group.rank N = r.val ∧ P N E
  let weight (r : Fin 7) := orderSixtyFourRotationCap r.val * (orderSixtyFourInverterCap r.val * 4)
  let caps : Fin 7 → ℕ := ![0, 1, 205, 137, 68, 7, 1]
  have hQ (r : Fin 7) : gWith (Q r) 384 ≤ orderSixtyFourRankCount r.val * weight r := by
    apply gWith_by_restricted_kernel_le (fun N => Group.rank N = r.val) P 64 384 (weight r)
    · exact fun N N' E e h => hasAtMostFixedDihedralRotation_changeKernel N N' E e h
    · intro N hN hr
      unfold weight
      rw [← hr]
      exact gWith_bounded_dihedral_order_sixty_four_kernel_le N hN
  have hR (r : Fin 7) : orderSixtyFourRankCount r.val ≤ caps r := by
    obtain ⟨h2, _, _⟩ := order_sixty_four_middle_rank_caps
    obtain ⟨h3, h4⟩ := order_sixty_four_rank_three_four_mapped_caps
    fin_cases r
    · exact order_sixty_four_rank_zero_eq_zero.le
    · exact order_sixty_four_rank_one_le_one
    · exact h2
    · exact h3
    · exact h4
    · exact g_sixty_four_rank_five_le_seven
    · exact order_sixty_four_rank_six_le_one
  calc
    _ ≤ ∑ r, gWith (Q r) 384 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hP⟩
      have hRank := (card_frattini_of_order_sixty_four hN).1
      exact ⟨⟨Group.rank N, by omega⟩, N, hN, rfl, hP⟩
    _ ≤ ∑ r, caps r * weight r := Finset.sum_le_sum fun r _ =>
      (hQ r).trans (Nat.mul_le_mul_right _ (hR r))
    _ = _ := by decide +kernel

/-- The sharper rank caps reduce the order-384 upper bound to 3646498. -/
theorem g_three_hundred_eighty_four_le_3646498 : g 384 ≤ 3646498 := by
  let Q : Fin 3 → FiniteGrp.{0} → Prop :=
    ![HasNormalThree, fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G,
      fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G]
  have h := Higman.gWith_le_sum_of_order_cover Q (P := fun _ => True) (n := 384) (by
    intro G _ _
    by_cases hthree : HasNormalThree G
    · exact ⟨0, hthree⟩
    · by_cases htwo : HasNormalSylowTwo G
      · exact ⟨1, htwo, hthree⟩
      · exact ⟨2, htwo, hthree⟩)
  rw [Fin.sum_univ_three] at h
  have hg : gWith (fun _ => True) 384 = g 384 := by simp [gWith, g]
  rw [hg] at h
  obtain ⟨h₂, _, _⟩ := g_one_hundred_twenty_eight_middle_rank_caps
  obtain ⟨h₃, h₄⟩ := order128_rank_three_four_representative_caps
  have hn := normal_sylow_three_hundred_eighty_four_classes_le_of_middle_ranks
    h₂ h₃ h₄ g_one_hundred_twenty_eight_rank_five_le
  have hm := mixed_sylow_three_hundred_eighty_four_classes_le
    gWith_symmetric_four_kernel_sixteen_le gWith_order_three_hundred_eighty_four_dihedral_le_837984
  exact h.trans (Nat.add_le_add hn hm)

end Erdos1160

/--
info: 'Erdos1160.g_three_hundred_eighty_four_le_3646498' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_hundred_eighty_four_le_3646498
