module

public import Erdos1160.AbelianExtensionSylowCount
public import Erdos1160.RestrictedKernelCount
import Erdos1160.RankSevenFrattiniAction
import Erdos1160.OrderEightyOneCount
import Erdos1160.OrderTwentySeven

public section

open Subgroup

namespace Erdos1160.Order6561

private def CentralExtension (A Q E : FiniteGrp.{0}) : Prop :=
  ∃ S : GroupExtension A E Q, ∀ x : A, S.inl x ∈ center E

private theorem central_pair_le (A Q : FiniteGrp.{0}) (hA : Nat.card A = 81)
    (hQ : Nat.card Q = 27) (hab : IsAbelian A) :
    gWith (CentralExtension A Q) 2187 ≤ 81 ^ 6 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := hab }
  let D (a : Q →* MulAut A) := a = 1
  let U : Set (Q →* MulAut A) := {1}
  have h := gWith_abelian_extension_le_of_action_cover_of_predicate A Q (p := 3) (n := 3)
    (⊤ : Subgroup Q) (by rw [card_top, hQ]; decide) (by simp) D U (by
      intro E S hD
      refine ⟨1, ?_⟩
      change (MulAut.conj (1 : MulAut A)).toMonoidHom.comp S.quotientAction = 1
      rw [show S.quotientAction = 1 from hD]
      ext x y
      simp)
  have hsub : classesWith (CentralExtension A Q) 2187 ⊆
      classesWith (fun E => ∃ S : GroupExtension A E Q, D S.quotientAction) 2187 := by
    rintro _ ⟨E, ⟨hE, S, hc⟩, rfl⟩
    refine ⟨E, ⟨hE, S, ?_⟩, rfl⟩
    change S.quotientAction = 1
    ext q a
    obtain ⟨x, rfl⟩ := S.rightHom_surjective q
    rw [S.quotientAction_apply]
    apply S.inl_injective
    change S.inl (S.conjAct x a) = S.inl a
    rw [S.inl_conjAct_comm, (mem_center_iff.mp (hc a) x), mul_assoc, mul_inv_cancel, mul_one]
  have h₀ := Set.ncard_le_ncard hsub (classesWith_finite _ _)
  rw [hA, hQ] at h
  have hu : Nat.card U = 1 := by rw [Nat.card_coe_set_eq]; exact Set.ncard_singleton _
  rw [hu, one_mul] at h
  exact h₀.trans h

private theorem large_center_cover (N : FiniteGrp.{0}) (hN : Nat.card N = 2187)
    (hz : 27 < Nat.card (center N)) :
    ∃ A : FiniteGrp.{0}, Nat.card A = 81 ∧ IsAbelian A ∧
      ∃ Q : FiniteGrp.{0}, Nat.card Q = 27 ∧ CentralExtension A Q N := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, _, hk⟩ := IsPGroup.card_center_eq_prime_pow (p := 3) (n := 7) hN (by decide)
  have hk₄ : 4 ≤ k := by
    by_contra! hh
    exact (not_lt_of_ge (hk.le.trans (Nat.pow_le_pow_right (by decide) (by omega : k ≤ 3)))) hz
  obtain ⟨T, hT⟩ := Sylow.exists_subgroup_card_pow_prime (G := center N) 3 (n := 4)
    (hk.symm ▸ pow_dvd_pow 3 hk₄)
  let A := T.map (center N).subtype
  have hA : Nat.card A = 81 := (card_map_of_injective (center N).subtype_injective).trans hT
  have hle : A ≤ center N := map_subtype_le T
  let : A.Normal := normal_of_le_center hle
  have hi := A.card_mul_index
  rw [hA, hN] at hi
  have hQ : Nat.card (N ⧸ A) = 27 := by rw [← A.index_eq_card]; omega
  exact ⟨FiniteGrp.of A, hA, fun a b => Subtype.ext ((mem_center_iff.mp (hle b.property)) ((show A from a).val)),
    FiniteGrp.of (N ⧸ A), hQ, extensionOfQuotient A (MulEquiv.refl _), fun a => hle a.property⟩

/-- An order-2187 kernel with center larger than 27 has a central subgroup
of order 81. Each quotient of order 27 uses six relator coordinates. -/
theorem large_center_classes_le :
    gWith (fun N => 27 < Nat.card (center N)) 2187 ≤ 15 * (5 * 81 ^ 6) := by
  let P (A E : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 27 ∧ CentralExtension A Q E
  have hA := gWith_by_restricted_kernel_le IsAbelian P 81 2187 (5 * 81 ^ 6) (by
    rintro A A' E e ⟨Q, hQ, S, hc⟩
    exact ⟨Q, hQ, changeKernel e S, fun a => hc (e a)⟩) (by
    intro A hA hab
    have h := gWith_by_kernel_le (fun Q E => CentralExtension A Q E) 27 2187 (81 ^ 6) (by
      rintro Q Q' E e ⟨S, hc⟩
      exact ⟨remarkExtensionQuotient S e.symm, hc⟩) (fun Q hQ => central_pair_le A Q hA hQ hab)
    exact h.trans (Nat.mul_le_mul_right _ g_twenty_seven_le_five))
  have hsub : classesWith (fun N => 27 < Nat.card (center N)) 2187 ⊆
      classesWith (fun E => ∃ A : FiniteGrp.{0}, Nat.card A = 81 ∧ IsAbelian A ∧ P A E) 2187 := by
    rintro _ ⟨N, ⟨hN, hZ⟩, rfl⟩
    exact ⟨N, ⟨hN, large_center_cover N hN hZ⟩, rfl⟩
  have ha : gWith IsAbelian 81 ≤ g 81 :=
    Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)
  exact (Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans
    (hA.trans (Nat.mul_le_mul_right _ (ha.trans g_eighty_one_le_15)))

end Erdos1160.Order6561
