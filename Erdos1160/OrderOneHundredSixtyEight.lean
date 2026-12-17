module

public import Erdos1160.Classes
import Erdos1160.MarkedMoverCount
import Erdos1160.OrderEightMixedPrimeBounds
import Erdos1160.OrderOneHundredSixtyEightGeneration
import Erdos1160.OrderOneHundredSixtyEightNormalizer
import Erdos1160.OrderTwentyFourTight

/-!
# Groups of order one hundred sixty-eight

Conjugate the Sylow seven subgroup to a fixed subgroup of the ambient
symmetric group. Its normalizer inside the image has order twenty-one.
After fixing that subgroup and a mover destination, a coset in the
point stabilizer determines the image up to isomorphism.
The remaining groups have a normal subgroup of order seven or three.
-/

@[expose] public section

open Equiv Finset MulAction

namespace Erdos1160

private abbrev Ambient := Perm (Fin 8)

private def HasFaithfulSevenAction (G : FiniteGrp.{0}) : Prop :=
  Nat.card (Sylow 7 G) = 8 ∧ ∃ f : G →* Ambient, Function.Injective f ∧
    ∀ a b : Fin 8, ∃ t : G, f t a = b

private theorem card_ambient : Nat.card Ambient = 40320 := by
  rw [Nat.card_perm, Nat.card_fin]
  decide

private theorem normalizer_fixes_seven_cycle_point [Fact (Nat.Prime 7)]
    (S : Sylow 7 Ambient) (hS : Nat.card S = 7) :
    ∃ a : Fin 8, Subgroup.normalizer (S : Set Ambient) ≤ stabilizer Ambient a := by
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := S) 7 (hS.symm ▸ dvd_rfl)
  have hz' : orderOf (z : Ambient) = 7 := (Subgroup.orderOf_coe z).trans hz
  have hcyc : (z : Ambient).IsCycle :=
    Perm.isCycle_of_prime_order' (hz'.symm ▸ Nat.prime_seven) (by
      rw [hz', Fintype.card_fin]
      decide)
  have htype : (z : Ambient).cycleType = {7} := by
    rw [hcyc.cycleType, ← hcyc.orderOf, hz']
  have hsupp : #((z : Ambient).support) = 7 := by
    rw [← Perm.sum_cycleType, htype, Multiset.sum_singleton]
  have hc : #((z : Ambient).supportᶜ) = 1 := by
    rw [card_compl, hsupp, Fintype.card_fin]
  obtain ⟨a, ha⟩ := card_eq_one.mp hc
  have hfix (i : Fin 8) : (z : Ambient) i = i ↔ i = a := by
    rw [← Perm.notMem_support, ← mem_compl, ha, mem_singleton]
  have hgen : Subgroup.zpowers (z : Ambient) = (S : Subgroup Ambient) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', hS]
  have hs : (S : Subgroup Ambient) ≤ stabilizer Ambient a := by
    rw [← hgen, Subgroup.zpowers_le]
    exact (hfix a).mpr rfl
  refine ⟨a, fun t ht => (hfix (t a)).mp ?_⟩
  have htz := ((Subgroup.mem_normalizer_iff''.mp ht) (z : Ambient)).mp z.property
  have hta : t.symm ((z : Ambient) (t a)) = a := hs htz
  simpa only [apply_symm_apply] using congrArg t hta

private theorem normalizer_model_of_faithful_seven_action [Fact (Nat.Prime 7)]
    (S : Sylow 7 Ambient) (a b : Fin 8) (hab : b ≠ a)
    (hfix : Subgroup.normalizer (S : Set Ambient) ≤ stabilizer Ambient a)
    (G : FiniteGrp.{0}) (hG : Nat.card G = 168) (h : HasFaithfulSevenAction G) :
    ∃ N : Subgroup Ambient, N ≤ Subgroup.normalizer (S : Set Ambient) ∧ Nat.card N = 21 ∧
      ∃ t : Ambient, t a = b ∧ Nonempty (G ≃* Subgroup.closure ((N : Set Ambient) ∪ {t})) := by
  obtain ⟨hcount, f, hf, htrans⟩ := h
  let P : Sylow 7 G := Classical.choice inferInstance
  let C := (P : Subgroup G).map f
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 24) hG (by decide)
  have hC : Nat.card C = 7 := by
    change Nat.card ((P : Subgroup G).map f) = 7
    rw [Subgroup.card_map_of_injective hf]
    exact hP.1
  have hS : Nat.card S = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 5760) card_ambient (by decide)).1
  let Q : Sylow 7 Ambient := Sylow.ofCard C (hC.trans (hS.symm.trans S.card_eq_multiplicity))
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq Ambient Q S
  let f' := (MulAut.conj x).toMonoidHom.comp f
  have hf' : Function.Injective f' := (MulAut.conj x).injective.comp hf
  have hIm : (P : Subgroup G).map f' = (S : Subgroup Ambient) := by
    change (P : Subgroup G).map ((MulAut.conj x).toMonoidHom.comp f) = (S : Subgroup Ambient)
    rw [← Subgroup.map_map]
    exact congrArg Sylow.toSubgroup hx
  let M := Subgroup.normalizer (P : Set G)
  let N := M.map f'
  have hidx : M.index = 8 := P.card_eq_index_normalizer.symm.trans hcount
  have hM : Nat.card M = 21 := by
    have hs := M.card_mul_index
    rw [hidx, hG] at hs
    omega
  have hN : Nat.card N = 21 := (Subgroup.card_map_of_injective hf').trans hM
  have hle : N ≤ Subgroup.normalizer (S : Set Ambient) := by
    change N ≤ Subgroup.normalizer ((S : Subgroup Ambient) : Set Ambient)
    rw [← hIm]
    exact Subgroup.le_normalizer_map f'
  obtain ⟨t, ht⟩ := htrans (x.symm a) (x.symm b)
  have htb : f' t a = b := by
    change x (f t (x.symm a)) = b
    rw [ht, apply_symm_apply]
  have htM : t ∉ M := by
    intro hm
    have hn : f' t ∈ N := ⟨t, hm, rfl⟩
    exact hab (htb.symm.trans (hfix (hle hn)))
  have hgen := closure_union_normalizer_sylow_seven_eq_top hG P hcount t htM
  have hrange : Subgroup.closure ((N : Set Ambient) ∪ {f' t}) = f'.range := by
    rw [← Subgroup.map_top, ← hgen, MonoidHom.map_closure]
    simp only [Set.image_union, Set.image_singleton, Subgroup.coe_map, N, M]
  exact ⟨N, hle, hN, f' t, htb,
    ⟨(MonoidHom.ofInjective hf').trans (MulEquiv.subgroupCongr hrange.symm)⟩⟩

private theorem faithful_seven_classes_le_of_unique [Fact (Nat.Prime 7)]
    (S : Sylow 7 Ambient) (a b : Fin 8) (hab : b ≠ a)
    (hfix : Subgroup.normalizer (S : Set Ambient) ≤ stabilizer Ambient a)
    (huniq : ∀ {N N' : Subgroup Ambient}, N ≤ Subgroup.normalizer (S : Set Ambient) →
      N' ≤ Subgroup.normalizer (S : Set Ambient) → Nat.card N = 21 → Nat.card N' = 21 → N = N') :
    gWith HasFaithfulSevenAction 168 ≤ 240 := by
  classical
  by_cases hex : ∃ N : Subgroup Ambient, N ≤ Subgroup.normalizer (S : Set Ambient) ∧ Nat.card N = 21
  · obtain ⟨N, hle, hN⟩ := hex
    refine gWith_le_of_marked_mover_models HasFaithfulSevenAction N a b (hle.trans hfix) hN (by decide) ?_
    intro G hG hGfaithful
    obtain ⟨N', hle', hN', t, ht, he⟩ :=
      normalizer_model_of_faithful_seven_action S a b hab hfix G hG hGfaithful
    have hEq := huniq hle' hle hN' hN
    subst N'
    exact ⟨t, ht, he⟩
  · have hnone : classesWith HasFaithfulSevenAction 168 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨G, ⟨hG, hGfaithful⟩, _⟩
      obtain ⟨N, hle, hN, _⟩ := normalizer_model_of_faithful_seven_action S a b hab hfix G hG hGfaithful
      exact hex ⟨N, hle, hN⟩
    change (classesWith HasFaithfulSevenAction 168).ncard ≤ 240
    rw [hnone, Set.ncard_empty]
    decide

private theorem faithful_seven_classes_le : gWith HasFaithfulSevenAction 168 ≤ 240 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let S : Sylow 7 Ambient := Classical.choice inferInstance
  have hS : Nat.card S = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 5760) card_ambient (by decide)).1
  have hNorm := card_normalizer_order_seven_perm_eight_le (S : Subgroup Ambient) hS
  obtain ⟨a, hfix⟩ := normalizer_fixes_seven_cycle_point S hS
  let b : Fin 8 := if a = 0 then 1 else 0
  have hab : b ≠ a := by
    by_cases ha : a = 0
    · simp [b, ha]
    · simpa only [b, ite_eq_right ha] using Ne.symm ha
  apply faithful_seven_classes_le_of_unique S a b hab hfix
  intro N N' hle hle' hN hN'
  exact (closure_odd_order_eq_subgroup_of_card_twenty_one hle hN hNorm).symm.trans
    (closure_odd_order_eq_subgroup_of_card_twenty_one hle' hN' hNorm)

/-- The two normal-prime cases and the faithful case give an upper bound at order 168. -/
theorem g_one_hundred_sixty_eight_le_1400 : g 168 ≤ 1400 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := classesWith (HasNormalPrime 7) 168
  let B := classesWith (HasNormalPrime 3) 168
  let C := classesWith HasFaithfulSevenAction 168
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 168} ⊆ A ∪ B ∪ C := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_one_hundred_sixty_eight_sylow_cases_with_transitive_action hG with h | h | h
    · exact Or.inl (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 432 :=
    (normal_prime_classes_le 7 24 (by decide)).trans (Nat.mul_le_mul_left 24 g_twenty_four_le_eighteen)
  have hB : B.ncard ≤ 728 :=
    (normal_prime_classes_le 3 56 (by decide)).trans (Nat.mul_le_mul_left 56 g_fifty_six_le_thirteen)
  have hC : C.ncard ≤ 240 := faithful_seven_classes_le
  have hfin : (A ∪ B ∪ C).Finite :=
    ((classesWith_finite _ 168).union (classesWith_finite _ 168)).union (classesWith_finite _ 168)
  calc
    g 168 ≤ (A ∪ B ∪ C).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ A.ncard + B.ncard + C.ncard :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 1400 := by omega

/-- The order-168 count supplies the original quotient budget. -/
theorem g_one_hundred_sixty_eight_le : g 168 ≤ 5512 :=
  g_one_hundred_sixty_eight_le_1400.trans (by decide)

/--
info: 'Erdos1160.g_one_hundred_sixty_eight_le_1400' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_sixty_eight_le_1400

/--
info: 'Erdos1160.g_one_hundred_sixty_eight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_sixty_eight_le

end Erdos1160
