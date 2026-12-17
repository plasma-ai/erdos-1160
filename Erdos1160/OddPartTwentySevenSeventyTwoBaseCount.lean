module

public import Erdos1160.OrderSeventyTwo
public import Erdos1160.PrimePowerSemidirectExtensionCount
public import Erdos1160.RestrictedQuotientExtensionCount

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- An order-nine normal factor with an order-eight complement of rank at most two. -/
def HasRankTwoSeventyTwoSplit (Q : FiniteGrp.{0}) : Prop :=
  ∃ (D B : FiniteGrp.{0}) (φ : B →* MulAut D),
    Nat.card D = 9 ∧ Nat.card B = 8 ∧ Group.rank B ≤ 2 ∧ Nonempty (Q ≃* D ⋊[φ] B)

/-- A characteristic binary kernel whose quotient has the required semidirect product. -/
def HasCharacteristicBinaryCoreSeventyTwoSplit (r : ℕ) (L : FiniteGrp.{0}) : Prop :=
  ∃ (N : Subgroup L) (hN : N.Characteristic), Nat.card N = 2 ^ r ∧
    (letI : N.Characteristic := hN
     HasRankTwoSeventyTwoSplit (FiniteGrp.of (L ⧸ N)))

/-- A quotient isomorphism and its two factor orders give the split witness. -/
theorem hasCharacteristicBinaryCoreSeventyTwoSplit_of_split {r : ℕ} {L : FiniteGrp.{0}}
    (N : Subgroup L) [N.Characteristic] (hN : Nat.card N = 2 ^ r)
    {D B : Type} [Group D] [Finite D] [Group B] [Finite B] (φ : B →* MulAut D)
    (hD : Nat.card D = 9) (hB : Nat.card B = 8) (hd : Group.rank B ≤ 2)
    (e : L ⧸ N ≃* D ⋊[φ] B) :
    HasCharacteristicBinaryCoreSeventyTwoSplit r L :=
  ⟨N, inferInstance, hN, FiniteGrp.of D, FiniteGrp.of B, φ, hD, hB, hd, ⟨e⟩⟩

theorem card_of_hasRankTwoSeventyTwoSplit {Q : FiniteGrp.{0}}
    (hQ : HasRankTwoSeventyTwoSplit Q) : Nat.card Q = 72 := by
  obtain ⟨D, B, _, hD, hB, _, ⟨e⟩⟩ := hQ
  rw [Nat.card_congr e.toEquiv, Nat.card_congr SemidirectProduct.equivProd,
    Nat.card_prod, hD, hB]

/-- The split property yields a characteristic core and the literal quotient order. -/
theorem exists_characteristic_binary_core_seventy_two {r : ℕ} {L : FiniteGrp.{0}}
    (h : HasCharacteristicBinaryCoreSeventyTwoSplit r L) :
    ∃ N : Subgroup L, N.Characteristic ∧ Nat.card N = 2 ^ r ∧ Nat.card (L ⧸ N) = 72 := by
  obtain ⟨N, hN, hcard, hs⟩ := h
  let : N.Characteristic := hN
  exact ⟨N, hN, hcard, card_of_hasRankTwoSeventyTwoSplit hs⟩

private theorem gWith_extensionOfKernelOrder_rankTwoSeventyTwoSplit_le
    (r : ℕ) (Q : FiniteGrp.{0}) (hQ : HasRankTwoSeventyTwoSplit Q) :
    gWith (ExtensionOfKernelOrder (2 ^ r) Q) (2 ^ r * 72) ≤
      g (2 ^ r) * 2 ^ (2 * r.choose 2 + 10 * r) := by
  obtain ⟨D, B, φ, hD, hB, hd, ⟨e⟩⟩ := hQ
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [gWith_extensionOfKernelOrder_mulEquiv e]
  have h := gWith_extensionOfKernelOrder_primePowerSemidirect_le
    (p := 3) (s := 2) (u := 3) (d := 2) (by decide) φ hD hB hd r
  have he : 2 * r * 2 + 2 * r.choose 2 + r * (3 + 1).choose 2 =
      2 * r.choose 2 + 10 * r := by
    rw [show (3 + 1 : ℕ).choose 2 = 6 by decide]
    omega
  rw [he] at h
  exact h

/-- Count the binary kernel extensions using only the required quotient models. -/
theorem gWith_characteristic_binary_core_seventy_two_split_le (r : ℕ) :
    gWith (HasCharacteristicBinaryCoreSeventyTwoSplit r) (72 * 2 ^ r) ≤
      g (2 ^ r) * 2 ^ (2 * r.choose 2 + 10 * r + 9) := by
  rw [Nat.mul_comm 72 (2 ^ r)]
  let P (L : FiniteGrp.{0}) : Prop := ∃ Q : FiniteGrp.{0}, Nat.card Q = 72 ∧
    HasRankTwoSeventyTwoSplit Q ∧ ExtensionOfKernelOrder (2 ^ r) Q L
  have hcover : classesWith (HasCharacteristicBinaryCoreSeventyTwoSplit r) (2 ^ r * 72) ⊆
      classesWith P (2 ^ r * 72) := by
    rintro _ ⟨L, ⟨hL, hP⟩, rfl⟩
    obtain ⟨N, hN, hcard, hs⟩ := hP
    let : N.Characteristic := hN
    let Q := FiniteGrp.of (L ⧸ N)
    have hQ : HasRankTwoSeventyTwoSplit Q := hs
    have he : ExtensionOfKernelOrder (2 ^ r) Q L := by
      rw [← hcard]
      exact extensionOfKernelOrder_of_quotient (E := L) N (MulEquiv.refl (L ⧸ N))
    exact ⟨L, ⟨hL, Q, card_of_hasRankTwoSeventyTwoSplit hQ, hQ, he⟩, rfl⟩
  have hquot : gWith HasRankTwoSeventyTwoSplit 72 ≤ 2 ^ 9 := calc
    _ ≤ g 72 := Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 72)
    _ ≤ 291 := g_seventy_two_le_two_hundred_ninety_one
    _ ≤ _ := by decide
  calc
    _ ≤ gWith P (2 ^ r * 72) := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ gWith HasRankTwoSeventyTwoSplit 72 * (g (2 ^ r) * 2 ^ (2 * r.choose 2 + 10 * r)) :=
      gWith_extensionOfKernelOrder_by_restricted_quotient_le HasRankTwoSeventyTwoSplit
        (2 ^ r) 72 _ (fun Q _ hQ => gWith_extensionOfKernelOrder_rankTwoSeventyTwoSplit_le r Q hQ)
    _ ≤ 2 ^ 9 * (g (2 ^ r) * 2 ^ (2 * r.choose 2 + 10 * r)) := Nat.mul_le_mul_right _ hquot
    _ = g (2 ^ r) * (2 ^ 9 * 2 ^ (2 * r.choose 2 + 10 * r)) := by ac_rfl
    _ = _ := by
      rw [← pow_add, show 9 + (2 * r.choose 2 + 10 * r) = 2 * r.choose 2 + 10 * r + 9 by omega]

end Erdos1160

/-- info: 'Erdos1160.gWith_characteristic_binary_core_seventy_two_split_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_characteristic_binary_core_seventy_two_split_le
