module

public import Erdos1160.OrbitProfileModels
public import Erdos1160.ThreeOrbitProfileCounts
public import Erdos1160.PrimePowerSubgroupMarks

@[expose] public section

open Subgroup MulAction

namespace Erdos1160

abbrev binaryOrbitTags {A : Type} [Group A] (T : Sylow 2 A) (m : ℕ) :=
  {U : Subgroup T // Nat.card U = m}

noncomputable def binaryOrbitStabilizer {A : Type} [Group A] (T : Sylow 2 A) {a b c : ℕ} :
    binaryOrbitTags T a ⊕ binaryOrbitTags T b ⊕ binaryOrbitTags T c → Subgroup A :=
  Sum.elim (fun U => U.val.map T.toSubgroup.subtype)
    (Sum.elim (fun U => U.val.map T.toSubgroup.subtype) (fun U => U.val.map T.toSubgroup.subtype))

/-- A binary point stabilizer can be moved inside the chosen Sylow two subgroup. -/
theorem exists_stabilizer_le_sylow_two {A X : Type} [Group A] [Finite A] [MulAction A X]
    (T : Sylow 2 A) (x : X) (hx : IsPGroup 2 (stabilizer A x)) :
    ∃ y ∈ orbit A x, stabilizer A y ≤ T.toSubgroup := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨R, hR⟩ := hx.exists_le_sylow
  obtain ⟨a, ha⟩ := exists_smul_eq A R T
  refine ⟨a • x,⟨a,rfl⟩,?_⟩
  rw [stabilizer_smul_eq_stabilizer_map_conj, ← ha, Sylow.coe_subgroup_smul]
  exact map_mono hR

theorem exists_binary_stabilizer_orbitProfile {A X : Type} [Group A] [Finite A] [Finite X]
    [MulAction A X] (T : Sylow 2 A) {a b c h u n : ℕ} (hA : Nat.card A = h)
    (hX : Nat.card X = u*n) (hu : 0 < u) (hT : Nat.card T = a)
    (hbin : ∀ x : X, IsPGroup 2 (stabilizer A x))
    (hcase : ∀ s ∈ a.divisors, ∀ j ∈ h.divisors, s*j = h → j ≤ u*n →
      (s = a ∧ j = u) ∨ (s = b ∧ j = 2*u) ∨ (s = c ∧ j = 4*u)) :
    let K := binaryOrbitStabilizer T (a := a) (b := b) (c := c)
    let w := threeOrbitWeight (α := binaryOrbitTags T a) (β := binaryOrbitTags T b) (γ := binaryOrbitTags T c) 4
    ∃ (l : List (binaryOrbitTags T a ⊕ binaryOrbitTags T b ⊕ binaryOrbitTags T c)),
      (l.map w).sum = n ∧ ∃ e : OrbitProfileSpace K l ≃ X,
      ∀ (g : A) (i : Fin l.length) (q : A ⧸ K (l.get i)), e ⟨i,g • q⟩ = g • e ⟨i,q⟩ := by
  classical
  let K := binaryOrbitStabilizer T (a := a) (b := b) (c := c)
  let w := threeOrbitWeight (α := binaryOrbitTags T a) (β := binaryOrbitTags T b) (γ := binaryOrbitTags T c) 4
  let hp (x : X) := exists_stabilizer_le_sylow_two T x (hbin x)
  have hcov (x : X) : ∃ y ∈ orbit A x, ∃ i, K i = stabilizer A y ∧ (K i).index = u * w i := by
    obtain ⟨y,hy,hYT⟩ := hp x
    let Y := stabilizer A y
    let U := Y.subgroupOf T.toSubgroup
    have he : U.map T.toSubgroup.subtype = Y := map_subgroupOf_eq_of_le hYT
    have hc : Nat.card U = Nat.card Y := Nat.card_congr (subgroupOfEquivOfLe hYT).toEquiv
    have ha : Nat.card Y ∣ a := hT ▸ card_dvd_of_le hYT
    have hj : Y.index ∣ h := hA ▸ Y.index_dvd_card
    have hu' : Y.index ≤ u*n := by
      rw [← hX, show Y.index = Nat.card (orbit A y) from (Nat.card_congr (orbitEquivQuotientStabilizer A y)).symm]
      exact Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun z => z ∈ orbit A y))
    rcases hcase _ (Nat.mem_divisors.mpr ⟨ha,hT ▸ Nat.card_pos.ne'⟩)
        _ (Nat.mem_divisors.mpr ⟨hj,hA ▸ Nat.card_pos.ne'⟩) (Y.card_mul_index.trans hA) hu' with h | h | h
    · exact ⟨y,hy,Sum.inl ⟨U,hc.trans h.1⟩,he,by change (U.map T.toSubgroup.subtype).index = u*1; rw [he,mul_one]; exact h.2⟩
    · exact ⟨y,hy,Sum.inr (Sum.inl ⟨U,hc.trans h.1⟩),he,by change (U.map T.toSubgroup.subtype).index = u*2; rw [he,Nat.mul_comm]; exact h.2⟩
    · exact ⟨y,hy,Sum.inr (Sum.inr ⟨U,hc.trans h.1⟩),he,by change (U.map T.toSubgroup.subtype).index = u*4; rw [he,Nat.mul_comm]; exact h.2⟩
  let : Fintype (Subgroup T) := Fintype.ofFinite _
  obtain ⟨l,hl,e,he⟩ := exists_orbitProfileModel K w hu (by rintro (i | (i | i)) <;> simp [w,threeOrbitWeight]) hX hcov
  exact ⟨l, orbitProfileWords_weight _ hl, e, he⟩

end Erdos1160
