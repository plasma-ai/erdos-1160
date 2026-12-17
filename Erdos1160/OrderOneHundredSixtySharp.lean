module

public import Erdos1160.OrderOneHundredSixty
public import Erdos1160.OrderThirtyTwoRootMerge
import all Erdos1160.OrderOneHundredSixtySplitCount
import all Erdos1160.OrderFortyEightNormalTwo
import all Erdos1160.OddExtensionFibers

/-!
# The mixed Sylow family at order 160 has one kernel type
-/

@[expose] public section

namespace Erdos1160

private theorem elementary_of_order_five_aut (N : FiniteGrp.{0}) (hN : Nat.card N = 16)
    (α : MulAut N) (hα : orderOf α = 5) : Nonempty (N ≃* BinaryFour) := by
  have hnot : (⊥ : Subgroup N) ≠ ⊤ := by
    intro h
    have he := congrArg (fun P : Subgroup N => Nat.card P) h
    rw [Subgroup.card_bot, Subgroup.card_top, hN] at he
    omega
  have hΦ : frattini N = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    change x = 1
    by_contra hx'
    have horbit := closure_orbit_order_five_eq_top hN α hα hx'
    have hle : Subgroup.closure (Set.range fun n : ℕ => (α ^ n) x) ≤ frattini N := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨n, rfl⟩
      exact Subgroup.characteristic_iff_le_comap.mp (inferInstance : (frattini N).Characteristic) (α ^ n) hx
    have ht := top_unique (horbit ▸ hle)
    exact hnot (frattini_nongenerating (K := (⊥ : Subgroup N)) (by simp [ht]))
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 4) hN
  have hpow : 2 ^ Group.rank N = 2 ^ 4 := by
    rw [← card_frattini_quotient_two_pow_rank hp, ← (frattini N).index_eq_card,
      hΦ, Subgroup.index_bot, hN]
    rfl
  have hr : Group.rank N = 4 := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
  exact (cls_eq_iff N BinaryFour).mp (cls_eq_binaryFour_of_rank hp hN hr)

private theorem mixed_count :
    gWith (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = 16 ∧ HasNontrivialOrderFiveSplit N G) 160 ≤ 160 := by
  let P (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 16 ∧ HasNontrivialOrderFiveSplit N G
  let R (G : FiniteGrp.{0}) := ∃ H : FiniteGrp.{0}, Nat.card H = 10 ∧ NontrivialOrderFiveModel BinaryFour H G
  have hcover : classesWith P 160 ⊆ classesWith R 160 := by
    rintro _ ⟨G, ⟨hG, N, hN, H, hH, φ, ⟨r, hr, hnr⟩, e⟩, rfl⟩
    have hα : orderOf (φ r) = 5 := by
      let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      apply orderOf_eq_prime _ hnr
      rw [← map_pow, ← hr, pow_orderOf_eq_one, map_one]
    obtain ⟨u⟩ := elementary_of_order_five_aut N hN (φ r) hα
    exact ⟨G, ⟨hG, H, hH, nontrivialOrderFiveModel_transport u (MulEquiv.refl H)
      ⟨φ, ⟨r, hr, hnr⟩, e⟩⟩, rfl⟩
  have hfixed := gWith_by_kernel_le (fun H G => NontrivialOrderFiveModel BinaryFour H G) 10 160 80
    (fun H H' G e h => nontrivialOrderFiveModel_transport (MulEquiv.refl BinaryFour) e.symm h)
    (by
      intro H hH
      have hB : Nat.card BinaryFour = 16 := by
        change Nat.card (Fin 4 → ZMod 2) = 16
        rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
        decide
      obtain ⟨A, hA, hm⟩ := exists_nontrivial_order_five_action_cover hB hH
      exact count_of_nontrivialOrderFiveModels BinaryFour H 80 A hA hm)
  have hten : g 10 ≤ 2 := g_twice_prime_le_two Nat.prime_five (by decide)
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (hfixed.trans (Nat.mul_le_mul_right 80 hten))

/-- The smaller order-32 count and the elementary mixed kernel bound give
at most 1,894 classes of order 160. -/
theorem g_one_hundred_sixty_le_1894 : g 160 ≤ 1894 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let R (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 16 ∧ HasNontrivialOrderFiveSplit N G
  let P (i : Fin 3) : FiniteGrp.{0} → Prop := ![HasNormalPrime 5, HasNormalSylowTwo, R] i
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 160) : ∃ i, P i G := by
    by_cases hn : HasNormalPrime 5 G
    · exact ⟨0, hn⟩
    by_cases htwo : HasNormalSylowTwo G
    · exact ⟨1, htwo⟩
    obtain ⟨K, Q, hK, hQ, h⟩ := order_one_hundred_sixty_mixed_split hG hn htwo
    exact ⟨2, K, hK, Q, hQ, h⟩
  have h := gWith_le_sum_of_cover (fun _ => True) P 160 (fun G hG _ => hcover G hG)
  rw [Fin.sum_univ_three] at h
  change gWith (fun _ => True) 160 ≤ gWith (HasNormalPrime 5) 160 + gWith HasNormalSylowTwo 160 +
    gWith R 160 at h
  have hg : gWith (fun _ => True) 160 = g 160 := by simp [g, gWith]
  have h₅ : gWith (HasNormalPrime 5) 160 ≤ 1632 :=
    (normal_prime_classes_le 5 32 (by decide)).trans (Nat.mul_le_mul_left 32 g_thirty_two_le_fifty_one)
  have h₂ : gWith HasNormalSylowTwo 160 ≤ 102 :=
    (normal_sylow_two_thirty_two_prime_classes_le (p := 5) (Or.inl rfl)).trans
      (Nat.mul_le_mul_left 2 g_thirty_two_le_fifty_one)
  have hm : gWith R 160 ≤ 160 := mixed_count
  omega

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_sixty_le_1894' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_sixty_le_1894
