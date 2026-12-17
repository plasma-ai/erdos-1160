module

public import Erdos1160.Order15600PointedCount
public import Erdos1160.Order15600TransitiveAction
public import Erdos1160.Order15600PairProper
public import Erdos1160.Order15600ThirteenMover

import Erdos1160.PrimePowerOneGeneratorCount

public section

open Equiv Subgroup Finset Erdos1160.SeedThirteen

namespace Erdos1160.Order15600

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private abbrev Small (G : FiniteGrp.{0}) :=
  IsSimpleGroup G ∧ ∃ f : G →* Perm (Fin 39), Function.Injective f

private abbrev Large (G : FiniteGrp.{0}) :=
  IsSimpleGroup G ∧ ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index = 52

private theorem small_le : gWith Small 15600 ≤ 23476219067655979700859993963 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hS (S : Sylow 13 (Perm (Fin 39))) : Nat.card S = 2197 := by
    have hh : Nat.card (Perm (Fin 39)) = 13 ^ 3 * 9284425162129013818224980309468774400000000 := by
      rw [Nat.card_perm, Nat.card_fin]
      decide +kernel
    exact (sylow_card_index_of_card_eq_prime_pow_mul S hh (by decide +kernel)).1
  have hm (S : Sylow 13 (Perm (Fin 39))) : Nat.card {T : Subgroup S // Nat.card T = 13} ≤ 2197 := by
    apply (card_subgroups_of_order_le_sylow_product_shortened S 13).trans
    rw [hS]
    decide +kernel
  have hq : Nat.card {z : Perm (Fin 39) // orderOf z = 2} ≤ 10685579912451515567073279 := by
    have h := card_prime_order_permutations_le_type_sum (d := 39) Nat.prime_two
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_le_prime_power_marks_one_generator_of_exists (A := Perm (Fin 39)) (p := 13) (q := 2)
    (u := 13) Small (by decide) hm ?_ ?_).trans
  · exact (Nat.mul_le_mul_left _ hq).trans_eq (by decide +kernel)
  · intro G hG hi P
    obtain ⟨hp, t, ht, _, hg⟩ := @SeedFourteen.prime_mover_15600 G hi.1 hG P
    exact ⟨hp, t, ht, hg⟩
  · exact fun _ _ hi => hi.2

private theorem free_cycle_type (s : Ambient) (hs : orderOf s = 13) (hfree : ∀ a, s a ≠ a) :
    s.cycleType = Multiset.replicate 4 13 := by
  classical
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : IsEmpty (Function.fixedPoints s) := ⟨fun x => hfree x.val x.property⟩
  have hfix := Perm.card_fixedPoints s
  rw [Fintype.card_of_isEmpty, Fintype.card_fin] at hfix
  have hle := s.sum_cycleType_le
  rw [Fintype.card_fin] at hle
  have ht := Perm.cycleType_of_pow_prime_eq_one (hs ▸ pow_orderOf_eq_one s)
  have hsum : s.cycleType.sum = 52 := by omega
  conv_lhs at hsum => rw [ht, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  simpa only [show s.cycleType.card = 4 by omega] using ht

private theorem large_cover (c : classesWith Large 15600) :
    (representative 3).cycleType = Multiset.replicate 4 13 ∧
      ∃ y : Involutions, model (representative 3) y.val = c.val ∧ TransitivePair (representative 3) y.val := by
  classical
  obtain ⟨G, ⟨hg, hi, H, hH, hI⟩, hclass⟩ := c.property
  let : IsSimpleGroup G := hi
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : Sylow 13 G := default
  obtain ⟨hP, t, ht, _, hgen⟩ := SeedFourteen.prime_mover_15600 G hg P
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := P) 13 (by rw [hP])
  have haG : orderOf (a : G) = 13 := (Subgroup.orderOf_coe a).trans ha
  have hz : zpowers (a : G) = P.toSubgroup := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr a.property)
    rw [Nat.card_zpowers, haG, hP]
  obtain ⟨f, hf, htrans, hfree⟩ := faithful_transitive_order15600 G hg hH hI
  have htype := free_cycle_type (f a) ((orderOf_injective f hf _).trans haG) (hfree a haG)
  have hex : ∃ s : Ambient, s.cycleType = Multiset.replicate ((3 : Fin 4).val + 1) 13 := ⟨f a, htype⟩
  have hrep : (representative 3).cycleType = Multiset.replicate 4 13 := by
    unfold representative
    rw [dite_eq_left hex]
    exact hex.choose_spec
  obtain ⟨b, hb⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr (htype.trans hrep.symm))
  let j := (MulAut.conj b).toMonoidHom.comp f
  have hj : Function.Injective j := (MulAut.conj b).injective.comp hf
  have hja : j a = representative 3 := hb
  have hm := congrArg (Subgroup.map j) hgen
  rw [← hz, Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers,
    ← MonoidHom.range_eq_map, hja] at hm
  refine ⟨hrep, ⟨j t, (orderOf_injective j hj _).trans ht⟩,
    ((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr hm.symm)⟩).symm.trans hclass, ?_⟩
  intro i
  obtain ⟨g, hg'⟩ := htrans (b.symm 0) (b.symm i)
  exact ⟨j g, hm ▸ ⟨g, rfl⟩, (congrArg b hg').trans (b.apply_symm_apply i)⟩

theorem transitive_simple_le : gWith (fun G => IsSimpleGroup G) 15600 ≤ 124039586174130409115258231885832 := by
  have hLarge := transitive_count large_cover
  have ht : Nat.card Involutions ≤ 1634780361427637211832917276278628351 := by
    have hi := card_prime_order_permutations_le_type_sum (d := 52) Nat.prime_two
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at hi
    exact hi.trans (by decide +kernel)
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![Small, Large]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 15600) (P := fun G => IsSimpleGroup G) (by
    intro G hG hi
    let : IsSimpleGroup G := hi
    obtain ⟨H, hH, h | h⟩ := subgroup_index_of_simple_order15600 G hG
    · exact ⟨0, hi, exists_embedding_perm_of_le h (exists_embedding_of_simple_subgroup_index H hH rfl)⟩
    · exact ⟨1, hi, H, hH, h⟩)
  have hsum : gWith (fun G => IsSimpleGroup G) 15600 ≤ gWith Small 15600 + gWith Large 15600 := by
    simpa [F, Fin.sum_univ_two] using h
  have hl : gWith Large 15600 ≤ 124016109955062753135557371891869 :=
    ((Nat.le_div_iff_mul_le (by decide : 0 < 685464)).mpr
      (hLarge.trans (Nat.mul_le_mul_right 52 ht))).trans_eq (by decide +kernel)
  exact hsum.trans ((Nat.add_le_add small_le hl).trans_eq (by decide +kernel))

end Erdos1160.Order15600

namespace Erdos1160.SeedFourteen

theorem nonsolvable_transitive_le_15600 : gWith (fun G => ¬ Group.IsSolvable G) 15600 ≤
    124039596174130409115258231885832 :=
  proper_pair_le_15600.trans ((Nat.add_le_add_right Order15600.transitive_simple_le _).trans_eq (by decide +kernel))

end Erdos1160.SeedFourteen
