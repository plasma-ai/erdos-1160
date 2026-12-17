module

public import Erdos1160.RankLayerProfileCount
public import Erdos1160.TwoGroupTable
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Rank and third-layer profiles for the last required quarter-bit row
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

/-- The smaller of the two verified labelled-kernel exponents at a profile for order `2 ^ 255`. -/
def table255ProfileBits (d s : ℕ) : ℕ :=
  let t := 255 - d
  let k := t - s
  let D := (d + 1).choose 2
  min (2 * t + (D * t + d * (t ^ 2 - t) / 2))
    ((2 + k * (D - k)) + (2 * s + ((D + d * k) * s + d * (s ^ 2 - s) / 2)))

abbrev Table255Profile (d s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  Group.rank G = d ∧ Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s

/-- The row-255 groups where the verified kernel counts do not close the profile budget. -/
def Table255Residual (G : FiniteGrp.{0}) : Prop :=
  ∃ s : ℕ, Group.rank G + s ≤ 255 ∧ Table255Profile (Group.rank G) s G ∧
    1204441 < table255ProfileBits (Group.rank G) s

private def Table255Certified (bits : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ s : ℕ, Group.rank G + s ≤ 255 ∧ Table255Profile (Group.rank G) s G ∧
    table255ProfileBits (Group.rank G) s ≤ bits

private theorem table255_profile_classes_le {d s : ℕ} (hds : d + s ≤ 255) :
    gWith (Table255Profile d s) (2 ^ 255) ≤ 2 ^ table255ProfileBits d s := by
  let t := 255 - d
  let k := t - s
  let D := (d + 1).choose 2
  have ht : d + t = 255 := by dsimp [t]; omega
  have hks : d + k + s = 255 := by dsimp [k, t]; omega
  have hsub : classesWith (Table255Profile d s) (2 ^ 255) ⊆
      classesWith (fun G => Group.rank G = d) (2 ^ 255) := by
    rintro _ ⟨G, ⟨hG, hd, _⟩, rfl⟩
    exact ⟨G, ⟨hG, hd⟩, rfl⟩
  have hR := (Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans
    (ht ▸ rank_two_group_classes_le d t)
  have hP := rank_two_group_classes_profile_le d k s
  rw [hks] at hP
  change gWith (Table255Profile d s) (2 ^ 255) ≤ _ at hR hP
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add] at hR
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add, ← pow_add, ← pow_add] at hP
  change gWith (Table255Profile d s) (2 ^ 255) ≤
    2 ^ min (2 * t + (D * t + d * (t ^ 2 - t) / 2))
      ((2 + k * (D - k)) + (2 * s + ((D + d * k) * s + d * (s ^ 2 - s) / 2)))
  rw [min_def]
  split
  · exact hR
  · exact hP

private theorem table255_certified_classes_le (bits : ℕ) :
    gWith (Table255Certified bits) (2 ^ 255) ≤ 2 ^ (16 + bits) := by
  classical
  let I := {p : Fin 256 × Fin 256 // p.1.val + p.2.val ≤ 255 ∧
    table255ProfileBits p.1.val p.2.val ≤ bits}
  let C (p : I) := classesWith (Table255Profile p.1.1.val p.1.2.val) (2 ^ 255)
  let (p : I) : Finite (C p) := (classesWith_finite _ _).to_subtype
  let code (p : (i : I) × C i) := p.2.val
  have hcover : classesWith (Table255Certified bits) (2 ^ 255) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, s, hds, hP, hE⟩, rfl⟩
    let p : I := ⟨(⟨Group.rank G, by omega⟩, ⟨s, by omega⟩), hds, hE⟩
    exact ⟨⟨p, ⟨cls G, G, ⟨hG, hP⟩, rfl⟩⟩, rfl⟩
  have htotal : gWith (Table255Certified bits) (2 ^ 255) ≤ Nat.card ((p : I) × C p) :=
    (Set.ncard_le_ncard hcover (Set.finite_range code)).trans
      (by simpa only [Nat.card_coe_set_eq] using Finite.card_range_le code)
  let := Fintype.ofFinite I
  have hI : Fintype.card I ≤ 2 ^ 16 := by
    rw [← Nat.card_eq_fintype_card]
    exact (Finite.card_subtype_le _).trans_eq
      (by rw [Nat.card_prod, Nat.card_fin]; decide)
  have hC (p : I) : Nat.card (C p) ≤ 2 ^ bits := by
    rw [Nat.card_coe_set_eq]
    exact (table255_profile_classes_le p.2.1).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) p.2.2)
  refine htotal.trans ?_
  calc
    Nat.card ((p : I) × C p) = ∑ p : I, Nat.card (C p) := Nat.card_sigma
    _ ≤ ∑ _p : I, (2 : ℕ) ^ bits := sum_le_sum fun p _ => hC p
    _ = Fintype.card I * 2 ^ bits := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ]
    _ ≤ 2 ^ 16 * 2 ^ bits := Nat.mul_le_mul_right _ hI
    _ = 2 ^ (16 + bits) := by rw [← pow_add]

private theorem table255_profile_exists (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ 255) :
    ∃ s : ℕ, Group.rank G + s ≤ 255 ∧ Table255Profile (Group.rank G) s G := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let T := exponentTwoLayer R
  have hp : IsPGroup 2 G := IsPGroup.of_card hG
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨s, hs⟩ := (hp.to_subgroup T).exists_card_eq
  have hindex : R.index = 2 ^ Group.rank G := index_exponentTwoLayer_top_of_isPGroup hp
  have hle : 2 ^ s ≤ Nat.card R := hs ▸ card_le_of_le (exponentTwoLayer_le R)
  refine ⟨s, (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp ?_, rfl, hs⟩
  calc
    2 ^ (Group.rank G + s) = 2 ^ s * R.index := by rw [pow_add, hindex, mul_comm]
    _ ≤ Nat.card R * R.index := Nat.mul_le_mul_right _ hle
    _ = 2 ^ 255 := R.card_mul_index.trans hG

/-- The specified unsafe profiles are the only additional count needed in row 255. -/
theorem twoGroupBound_255_of_residual (h : gWith Table255Residual (2 ^ 255) ≤ 2 ^ 1204457) :
    g (2 ^ 255) ^ 4 ≤ 2 ^ twoGroupBound 255 := by
  have hcover : (cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ 255}) ⊆
      classesWith (Table255Certified 1204441) (2 ^ 255) ∪ classesWith Table255Residual (2 ^ 255) := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨s, hds, hP⟩ := table255_profile_exists G hG
    by_cases hb : table255ProfileBits (Group.rank G) s ≤ 1204441
    · exact Or.inl ⟨G, ⟨hG, s, hds, hP, hb⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, s, hds, hP, lt_of_not_ge hb⟩, rfl⟩
  have hCertified := table255_certified_classes_le 1204441
  rw [show (16 : ℕ) + 1204441 = 1204457 from rfl] at hCertified
  have hG : g (2 ^ 255) ≤ 2 ^ 1204458 := calc
    g (2 ^ 255) ≤ _ := Set.ncard_le_ncard hcover ((classesWith_finite _ _).union
      (classesWith_finite _ _))
    _ ≤ gWith (Table255Certified 1204441) (2 ^ 255) + gWith Table255Residual (2 ^ 255) :=
      Set.ncard_union_le _ _
    _ ≤ 2 ^ 1204457 + 2 ^ 1204457 := Nat.add_le_add hCertified h
    _ = 2 ^ 1204458 := by
      rw [show (1204458 : ℕ) = 1204457 + 1 from rfl, pow_succ 2 1204457, Nat.mul_two]
  calc
    _ ≤ (2 ^ 1204458) ^ 4 := Nat.pow_le_pow_left hG _
    _ = _ := by
      rw [← pow_mul]
      congr 1

end Erdos1160

/-- info: 'Erdos1160.twoGroupBound_255_of_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupBound_255_of_residual
