module

public import Erdos1160.BinaryExtensionRelatorChart
import Erdos1160.RankFiveMixedSixteenInversionCount

/-!
# Detecting binary action images on marked quotient generators
-/

@[expose] public section

namespace Erdos1160

local notation "Q" => Multiplicative (Fin 5 → ZMod 2)

theorem binaryMarked_range_le {H : Type*} [Group H] (φ : Q →* H) (u : Q ≃* Q) (K : Subgroup H)
    (h : ∀ i, φ (u (binaryExtensionGenerator i)) ∈ K) : φ.range ≤ K := by
  have hh : (⊤ : Subgroup Q) ≤ K.comap (φ.comp u.toMonoidHom) := by
    rw [← binaryExtensionGenerator_generates 5]
    exact (Subgroup.closure_le _).mpr fun _ ⟨i,hi⟩ => hi ▸ h i
  rintro _ ⟨q,rfl⟩
  obtain ⟨a,rfl⟩ := u.surjective q
  exact hh (Subgroup.mem_top a)

private def binaryActionPair {H : Type*} [Group H] (a : H) (h : a*a = 1) : Subgroup H where
  carrier := {z | z = 1 ∨ z = a}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [h]
  inv_mem' := by
    rintro _ (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right h)

theorem binaryMarked_in_pair {H : Type*} [Group H] (φ : Q →* H) (u : Q ≃* Q) (a : H)
    (ha : a*a = 1) (h : ∀ i, φ (u (binaryExtensionGenerator i)) = 1 ∨
      φ (u (binaryExtensionGenerator i)) = a) : ∀ q, φ q = 1 ∨ φ q = a :=
  fun q => binaryMarked_range_le φ u (binaryActionPair a ha) h ⟨q,rfl⟩

theorem exists_two_distinct_binaryMarked {H : Type*} [Group H] (φ : Q →* H) (u : Q ≃* Q)
    (hn : φ ≠ 1) (hcard : Nat.card φ.range ≠ 2) :
    ∃ i j, φ (u (binaryExtensionGenerator i)) ≠ 1 ∧ φ (u (binaryExtensionGenerator j)) ≠ 1 ∧
      φ (u (binaryExtensionGenerator i)) ≠ φ (u (binaryExtensionGenerator j)) := by
  classical
  let f (i : Fin 5) := φ (u (binaryExtensionGenerator i))
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 1 := by
    by_contra! h
    have hall := binaryMarked_in_pair φ u 1 (one_mul _) (fun k => Or.inl (h k))
    exact hn (MonoidHom.ext fun q => (hall q).elim id id)
  by_contra! h
  have hs : f i * f i = 1 := by
    change φ _ * φ _ = _
    rw [← map_mul,← pow_two,rankFiveInversionBinaryQuotient_square,map_one]
  have hp (j : Fin 5) : f j = 1 ∨ f j = f i := by
    by_cases hj : f j = 1
    · exact Or.inl hj
    · exact Or.inr (h i j hi hj).symm
  have hall := binaryMarked_in_pair φ u (f i) hs hp
  apply hcard
  let a : φ.range := ⟨f i,u (binaryExtensionGenerator i),rfl⟩
  apply (Nat.card_eq_two_iff' (1 : φ.range)).mpr
  refine ⟨a,fun he => hi (congrArg Subtype.val he),fun v hv => ?_⟩
  obtain ⟨q,hq⟩ := v.property
  rcases hall q with h | h
  · exact (hv (Subtype.ext (hq.symm.trans h))).elim
  · exact Subtype.ext (hq.symm.trans h)

end Erdos1160
