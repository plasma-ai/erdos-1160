module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.SemidirectProduct
import all Erdos1160.NormalAbelianHallCount
import Erdos1160.OrderFortyEightNormalThree
import all Erdos1160.OrderFortyEightNormalTwo
import all Erdos1160.OrderTwicePrimeSquare

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev Nine := FiniteGrp.of (Multiplicative (ZMod 9))
private abbrev Plane := FiniteGrp.of (Multiplicative (ZMod 3 × ZMod 3))
private abbrev FourBinary := FiniteGrp.of (Multiplicative (Fin 4 → ZMod 2))

private def Split (N P G : FiniteGrp.{0}) : Prop :=
  ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)

private theorem split_complement_congr (N P Q G : FiniteGrp.{0}) (e : Q ≃* P) :
    Split N P G → Split N Q G := by
  rintro ⟨φ, ⟨u⟩⟩
  exact ⟨_, ⟨u.trans (SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl N) e.symm)⟩⟩

private theorem cyclic_nine_sixteen_splits_le (P : FiniteGrp.{0}) (hP : Nat.card P = 16) :
    gWith (Split Nine P) 144 ≤ 16 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut Nine) := Finite.of_injective
    (fun e : MulAut Nine => (e : Nine → Nine)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut Nine) := default
  have hA : Nat.card (MulAut Nine) = 6 := by
    change Nat.card (MulAut (Multiplicative (ZMod 9))) = 6
    rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide +kernel
  have hS : Nat.card S ≤ 2 := by
    rw [S.card_eq_multiplicity, hA]
    decide +kernel
  exact fixed_hall_action_classes_le Nine P 144 4 2 hP S hS

private theorem card_square_one_action_hom_le {P S : Type} [Group P] [Finite P] [Group S] [Finite S]
    (hP : ∀ x : P, x ^ 2 = 1) :
    Nat.card (P →* S) ≤ Nat.card {s : S // s ^ 2 = 1} ^ Group.rank P := by
  classical
  obtain ⟨T, hT, hgen⟩ := Group.rank_spec P
  let encode (φ : P →* S) (t : T) : {s : S // s ^ 2 = 1} :=
    ⟨φ t, by rw [← map_pow, hP, map_one]⟩
  have hInj : Function.Injective encode := by
    intro φ ψ h
    exact MonoidHom.eq_of_eqOn_dense hgen fun t ht => congrArg Subtype.val (congrFun h ⟨t, ht⟩)
  have hcard : Nat.card T = Group.rank P := by simpa [Nat.card_eq_fintype_card] using hT
  exact (Nat.card_le_card_of_injective encode hInj).trans_eq (by rw [Nat.card_fun, hcard])

private theorem binary_four_plane_splits_le (S : Sylow 2 (MulAut Plane))
    (hS : Nat.card {s : S // s ^ 2 = 1} ≤ 6) :
    gWith (Split Plane FourBinary) 144 ≤ 1296 := by
  let : Finite (MulAut Plane) := Finite.of_injective
    (fun e : MulAut Plane => (e : Plane → Plane)) DFunLike.coe_injective
  let : Finite (FourBinary →* S) := Finite.of_injective
    (fun e : FourBinary →* S => (e : FourBinary → S)) DFunLike.coe_injective
  let (ψ : FourBinary →* S) : Finite (Plane ⋊[S.toSubgroup.subtype.comp ψ] FourBinary) :=
    Finite.of_equiv (Plane × FourBinary) SemidirectProduct.equivProd.symm
  let code (ψ : FourBinary →* S) := cls (FiniteGrp.of (Plane ⋊[S.toSubgroup.subtype.comp ψ] FourBinary))
  have hP : Nat.card FourBinary = 2 ^ 4 := by
    change Nat.card (Fin 4 → ZMod 2) = 2 ^ 4
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hsq (x : FourBinary) : x ^ 2 = 1 := by
    rw [pow_two]
    apply Multiplicative.toAdd.injective
    funext i
    change x.toAdd i + x.toAdd i = 0
    exact (by decide +kernel : ∀ a : ZMod 2, a + a = 0) (x.toAdd i)
  have hcover : classesWith (Split Plane FourBinary) 144 ⊆ Set.range code := by
    rintro _ ⟨G, ⟨_, φ, ⟨e⟩⟩, rfl⟩
    obtain ⟨ψ, ⟨t⟩⟩ := exists_action_in_sylow_two (IsPGroup.of_card hP) S φ
    exact ⟨ψ, (cls_eq_iff _ _).2 ⟨(e.trans t).symm⟩⟩
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range code)
    _ ≤ Nat.card (FourBinary →* S) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ Nat.card {s : S // s ^ 2 = 1} ^ Group.rank FourBinary := card_square_one_action_hom_le hsq
    _ ≤ 6 ^ Group.rank FourBinary := Nat.pow_le_pow_left hS _
    _ ≤ 1296 := Nat.pow_le_pow_right (by decide : 0 < 6) (rank_le_of_card_two_pow FourBinary hP)

private theorem normal_nine_order144_bound_of_plane_splits
    (hlow : ∀ P : FiniteGrp.{0}, Nat.card P = 16 → Group.rank P ≤ 3 → gWith (Split Plane P) 144 ≤ 736)
    (hhigh : gWith (Split Plane FourBinary) 144 ≤ 1296) :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 144 ≤ 12000 := by
  let C (G : FiniteGrp.{0}) := ∃ P : FiniteGrp.{0}, Nat.card P = 16 ∧ Split Nine P G
  let L (G : FiniteGrp.{0}) := ∃ P : FiniteGrp.{0}, Nat.card P = 16 ∧ Group.rank P ≤ 3 ∧ Split Plane P G
  let E := Split Plane FourBinary
  have hC : gWith C 144 ≤ 14 * 16 := by
    refine (gWith_by_kernel_le (Split Nine) 16 144 16
      (split_complement_congr Nine) cyclic_nine_sixteen_splits_le).trans ?_
    exact Nat.mul_le_mul_right 16 g_sixteen_le_fourteen
  have hL : gWith L 144 ≤ 14 * 736 := by
    refine (gWith_by_restricted_kernel_le (fun P => Group.rank P ≤ 3) (Split Plane) 16 144 736
      (split_complement_congr Plane) hlow).trans ?_
    have hR : gWith (fun P => Group.rank P ≤ 3) 16 ≤ g 16 :=
      Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 16)
    exact Nat.mul_le_mul_right 736 (hR.trans g_sixteen_le_fourteen)
  let T (G : FiniteGrp.{0}) : Prop := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  have hcover : classesWith T 144 ⊆ (classesWith C 144 ∪ classesWith L 144) ∪ classesWith E 144 := by
    rintro _ ⟨G, ⟨hG, N, hNor, hN⟩, rfl⟩
    let : N.Normal := hNor
    have hindex : N.index = 16 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hindex]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hQcard : Nat.card Q = 16 := hQ.symm.index_eq_card.symm.trans hindex
    let e := (SemidirectProduct.mulEquivSubgroup hQ).symm
    rcases order_prime_square_models Nat.prime_three (FiniteGrp.of N) hN with h | h
    · obtain ⟨u⟩ := h
      let u' : N ≃* Nine := u
      let v := e.trans (SemidirectProduct.congr' u' (MulEquiv.refl Q))
      exact Or.inl (Or.inl ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, _, ⟨v⟩⟩, rfl⟩)
    · obtain ⟨u⟩ := h
      let u' : N ≃* Plane := u
      by_cases hRank : Group.rank Q ≤ 3
      · let v := e.trans (SemidirectProduct.congr' u' (MulEquiv.refl Q))
        exact Or.inl (Or.inr ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, hRank, _, ⟨v⟩⟩, rfl⟩)
      · have hrank : Group.rank Q = 4 := by
          have h := rank_le_of_card_two_pow Q (a := 4) hQcard
          omega
        have he := cls_eq_binaryFour_of_rank (P := FiniteGrp.of Q) (IsPGroup.of_card (p := 2) (n := 4) hQcard) hQcard hrank
        obtain ⟨w⟩ := (cls_eq_iff (FiniteGrp.of Q) FourBinary).mp he
        exact Or.inr ⟨G, ⟨hG, _, ⟨e.trans (SemidirectProduct.congr' u' w)⟩⟩, rfl⟩
  calc
    _ ≤ ((classesWith C 144 ∪ classesWith L 144) ∪ classesWith E 144).ncard :=
      Set.ncard_le_ncard hcover (((classesWith_finite C 144).union (classesWith_finite L 144)).union
        (classesWith_finite E 144))
    _ ≤ gWith C 144 + gWith L 144 + gWith E 144 :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 12000 := by
      change gWith E 144 ≤ 1296 at hhigh
      omega

end Erdos1160
