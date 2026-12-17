module

public import Erdos1160.OrderOneHundredTwentyEightHighRank
public import Erdos1160.RankWeightedRootAggregation
public import Erdos1160.RankKernelCount
import all Erdos1160.OrderOneHundredTwentyEightHighRank
import all Erdos1160.RankKernelCount

/-!
# Count groups of fixed rank from a smaller quotient of the same rank
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

/-- A group with generator rank one below the order exponent is determined by its
polar rank and a binary list of diagonal values. -/
theorem almost_full_rank_binary_classes_le (d : ℕ) :
    gWith (fun G => Group.rank G = d) (2 ^ (d + 1)) ≤ (d / 2 + 1) * 2 ^ d := by
  let I := Fin (d / 2 + 1) × (Fin d → ZMod 2)
  let code (i : I) := cls (FiniteGrp.of (Higman.HG (Higman.standardBinaryScalarFamily i.1.val i.2)))
  have hcover : classesWith (fun G => Group.rank G = d) (2 ^ (d + 1)) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hrank⟩, rfl⟩
    obtain ⟨b, _, ⟨e⟩⟩ := nearly_full_rank_binary_higman hG hrank
    obtain ⟨r, s, A, hA⟩ := Higman.exists_standard_binary_scalar_family b
    obtain ⟨u⟩ := Higman.nonempty_mulEquiv_of_quad_equiv A.toAddEquiv (AddEquiv.refl _) hA
    exact ⟨(r, s), (cls_eq_iff _ _).2 ⟨u.trans e⟩⟩
  have hcount : Nat.card I = (d / 2 + 1) * 2 ^ d := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_zmod]
  exact (Set.ncard_le_ncard hcover (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans_eq hcount)

private theorem rank_relation_layer_finrank_le (d k : ℕ) {N : Subgroup (FreeGroup (Fin d))}
    [N.Normal] (hNR : N ≤ exponentTwoLayer ⊤) (hrel : N.relIndex (exponentTwoLayer ⊤) = 2 ^ k) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace N) ≤ (d + 1).choose 2 + k * d := by
  let F := FreeGroup (Fin d)
  let R := exponentTwoLayer (⊤ : Subgroup F)
  change N ≤ R at hNR
  change N.relIndex R = 2 ^ k at hrel
  let x : Fin d → F := FreeGroup.of
  have hx := FreeGroup.closure_range_of (Fin d)
  induction k generalizing N with
  | zero =>
    have he : N = R := le_antisymm hNR (relIndex_eq_one.mp (by simpa using hrel))
    subst N
    simpa only [zero_mul, add_zero, Nat.card_fin] using exponentTwoLayerInitial_finrank_le x hx
  | succ k ih =>
    have hN : N.index = 2 ^ (k + 1 + d) := by
      rw [← relIndex_mul_index hNR, hrel, show R.index = 2 ^ d from exponentTwoLayer_freeGroup_index d,
        pow_add (2 : ℕ) (k + 1) d]
    let _ : N.FiniteIndex := ⟨hN ▸ (Nat.two_pow_pos _).ne'⟩
    have hp : IsPGroup 2 (F ⧸ N) := IsPGroup.of_card hN
    obtain ⟨M, hM, hNM, hMR, hNMrel, hLayer⟩ :=
      exists_exponentTwoLayerCardTwoAbove hNR hp (by rw [hrel, pow_succ]; exact dvd_mul_left 2 _)
    let _ := hM
    have hMrel : M.relIndex R = 2 ^ k := by
      have he := relIndex_mul_relIndex N M R hNM hMR
      rw [hNMrel, hrel, pow_succ'] at he
      exact Nat.eq_of_mul_eq_mul_left (by decide) he
    have hstep := exponentTwoLayer_finrank_le_of_finiteIndex x hNM hLayer hMR hx
      (r := 1) (by simpa using hNMrel)
    rw [one_mul, Nat.card_fin] at hstep
    calc
      _ ≤ Module.finrank (ZMod 2) (ExponentTwoLayerSpace M) + d := hstep
      _ ≤ ((d + 1).choose 2 + k * d) + d := Nat.add_le_add_right (ih hMR hMrel) _
      _ = _ := by rw [Nat.succ_mul, add_assoc]

/-- A bound for the number of rank-`d` quotient classes at any earlier exponent
propagates to every later exponent of the same rank. -/
theorem rank_two_group_classes_le_quotient_classes_mul (d k s : ℕ) :
    gWith (fun G => Group.rank G = d) (2 ^ (d + k + s)) ≤
      gWith (fun G => Group.rank G = d) (2 ^ (d + k)) *
        2 ^ (s * ((d + 1).choose 2 + k * d) + d * s.choose 2) := by
  classical
  let I := classesWith (fun G => Group.rank G = d) (2 ^ (d + k))
  let : Finite I := (classesWith_finite _ _).to_subtype
  let : Fintype I := Fintype.ofFinite I
  have hrep (i : I) : ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ (d + k) ∧ Group.rank Q = d ∧
      cls Q = i.val := by
    obtain ⟨Q, ⟨hQ, hr⟩, he⟩ := i.property
    exact ⟨Q, hQ, hr, he⟩
  choose Q hQ hr he using hrep
  choose q hq hR hrel using fun i : I => exists_rank_presentation d k (Q i) (hQ i) (hr i)
  have hμ (i : I) : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (q i).ker) ≤
      (d + 1).choose 2 + k * d := rank_relation_layer_finrank_le d k (hR i) (hrel i)
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ (d + k)) (hrG : Group.rank G = d) :
      ∃ i : I, Nonempty (G ≃* Q i) := by
    let i : I := ⟨cls G, G, ⟨hG, hrG⟩, rfl⟩
    exact ⟨i, (cls_eq_iff _ _).mp (he i).symm⟩
  have hc := fixed_rank_groups_le_weighted_root_sum (t := s) (Nat.le_add_right d k) Q hQ hr
    (fun _ => Fin d) (fun _ => Nat.card_fin d) q hq (fun _ => (d + 1).choose 2 + k * d) hμ hcover
  have hi : Nat.card I = gWith (fun G => Group.rank G = d) (2 ^ (d + k)) := Nat.card_coe_set_eq _
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, hi,
    Nat.cast_id] using hc

/-- Normalize the first central binary quotient before counting all its descendants. -/
theorem rank_two_group_classes_scalarRoot_le (d s : ℕ) :
    gWith (fun G => Group.rank G = d) (2 ^ (d + 1 + s)) ≤
      (d / 2 + 1) * 2 ^ d * 2 ^ (s * ((d + 1).choose 2 + d) + d * s.choose 2) := by
  simpa only [one_mul] using (rank_two_group_classes_le_quotient_classes_mul d 1 s).trans
    (Nat.mul_le_mul_right _ (almost_full_rank_binary_classes_le d))

end Erdos1160

/-- info: 'Erdos1160.rank_two_group_classes_le_quotient_classes_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_group_classes_le_quotient_classes_mul

/-- info: 'Erdos1160.rank_two_group_classes_scalarRoot_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_group_classes_scalarRoot_le
