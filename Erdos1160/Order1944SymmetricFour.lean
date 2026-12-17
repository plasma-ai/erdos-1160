module

public import Erdos1160.TwoThreeFourCubicExtension
import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.OddFifteenActionCover
import Erdos1160.OrderEightyOne
import Erdos1160.OrderEightyOneAutomorphismOrder
import Erdos1160.OrderEightyOneInvolutionBudget
import all Erdos1160.OrderNinetySixSymmetricFour
import all Erdos1160.PrimeGeneratorExtensionCount
import Erdos1160.RestrictedKernelCount
import all Erdos1160.SymmetricFourCentralExtension
import Erdos1160.TernaryFrattiniRank

/-!
# The symmetric quotient branch at order 1944

The transposition and four-cycle have lifts of the same orders. Their
conjugation actions and the cubic defect of the three-cycle lift determine
the extension class. The transposition action can be conjugated into any
fixed Sylow two-subgroup of the kernel automorphism group.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

local instance order1944SymmetricFour_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev SymmetricFour := Perm (Fin 4)

private theorem exists_triangle_cubic_lifts {N E : Type} [Group N] [Finite N] [Group E]
    (S : GroupExtension N E SymmetricFour) (hN : Nat.card N = 81)
    (R : Sylow 2 (MulAut N)) :
    ∃ T : GroupExtension N E SymmetricFour, ∃ (x y : E) (c : N),
      T.rightHom x = twoPermutation ∧ T.rightHom y = threePermutation ∧
        x ^ 2 = 1 ∧ y ^ 3 = T.inl c ∧ (x * y) ^ 4 = 1 ∧
        T.conjAct x ∈ (R : Subgroup (MulAut N)) := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  obtain ⟨x, hx, hx2⟩ := exists_pow_eq_one_lift_of_coprime S twoPermutation_sq
    (hN ▸ (by decide : Nat.Coprime 81 2))
  obtain ⟨z, hz, hz4⟩ := exists_pow_eq_one_lift_of_coprime S two_mul_threePermutation_fourth
    (hN ▸ (by decide : Nat.Coprime 81 4))
  let y := x⁻¹ * z
  have hy : S.rightHom y = threePermutation := by
    simp only [y, map_mul, map_inv, hx, hz, inv_mul_cancel_left]
  have hxy : x * y = z := mul_inv_cancel_left x z
  have hax : S.conjAct x ^ 2 = 1 := by rw [← map_pow, hx2, map_one]
  obtain ⟨e, he⟩ := exists_conj_mem_sylow_of_pow_eq_one R hax
  let T := changeKernel e.symm S
  have hT : T.conjAct x ∈ (R : Subgroup (MulAut N)) := by
    change (changeKernel e.symm S).conjAct x ∈ (R : Subgroup (MulAut N))
    rw [conjAct_changeKernel]
    change (e⁻¹)⁻¹ * S.conjAct x * e⁻¹ ∈ (R : Subgroup (MulAut N))
    simpa only [inv_inv, MulAut.conj_apply] using he
  have hyker : y ^ 3 ∈ T.rightHom.ker := by
    change S.rightHom (y ^ 3) = 1
    rw [map_pow, hy, threePermutation_cube]
  obtain ⟨c, hc⟩ := MonoidHom.mem_range.mp (T.range_inl_eq_ker_rightHom ▸ hyker)
  exact ⟨T, x, y, c, hx, hy, hx2, hc.symm, hxy.symm ▸ hz4, hT⟩

/-- The number of classes for a fixed kernel of order 81 is bounded by one
Sylow two involution, one unrestricted action, and one kernel coordinate. -/
private theorem gWith_order1944_fixed_symmetric_four_kernel_le (N : FiniteGrp.{0})
    (hN : Nat.card N = 81) (R : Sylow 2 (MulAut N)) :
    gWith (fun E => Nonempty (GroupExtension N E SymmetricFour)) 1944 ≤
      Nat.card {a : R // a ^ 2 = 1} * Nat.card (MulAut N) * 81 := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let X := classesWith (fun E => Nonempty (GroupExtension N E SymmetricFour)) 1944
  have hrep (w : X) : ∃ E : FiniteGrp.{0},
      Nat.card E = 1944 ∧ Nonempty (GroupExtension N E SymmetricFour) ∧ cls E = w.val := by
    obtain ⟨E, ⟨hE, hS⟩, hcls⟩ := w.property
    exact ⟨E, hE, hS, hcls⟩
  choose E hE hS hcls using hrep
  choose S x y c hx hy hxx hyy hxy ha using
    fun w => exists_triangle_cubic_lifts (hS w).some hN R
  let A := {a : R // a ^ 2 = 1}
  let ax (w : X) : R := ⟨(S w).conjAct (x w), ha w⟩
  have hsquare (w : X) : ax w ^ 2 = 1 := by
    apply Subtype.ext
    change (S w).conjAct (x w) ^ 2 = 1
    rw [← map_pow, hxx w, map_one]
  let code (w : X) : A × MulAut N × N :=
    (⟨ax w, hsquare w⟩, (S w).conjAct (x w * y w), c w)
  have hcode : Function.Injective code := by
    intro u v h
    have hAx : (S u).conjAct (x u) = (S v).conjAct (x v) :=
      congrArg (fun a : A × MulAut N × N => ((a.1 : R) : MulAut N)) h
    have hAxy : (S u).conjAct (x u * y u) = (S v).conjAct (x v * y v) :=
      congrArg (fun a : A × MulAut N × N => a.2.1) h
    have hAy : (S u).conjAct (y u) = (S v).conjAct (y v) := by
      rw [map_mul, map_mul, hAx] at hAxy
      exact mul_left_cancel hAxy
    have hc : c u = c v := congrArg (fun a : A × MulAut N × N => a.2.2) h
    have hEcard (w : X) : Nat.card (E w) = Nat.card N * 24 := hN.symm ▸ hE w
    have hgen (w : X) :
        Subgroup.closure ({(S w).rightHom (x w), (S w).rightHom (y w)} : Set SymmetricFour) = ⊤ := by
      rw [hx, hy]
      exact symmetric_four_two_three_generates
    have he := mulEquiv_of_same_triangle_cubic_data (S u) (S v)
      (hEcard u) (hEcard v) (c u) (hgen u) (hgen v) hAx hAy
      (hxx u) (hxx v) (hyy u) (hc.symm ▸ hyy v) (hxy u) (hxy v)
    exact Subtype.ext ((hcls u).symm.trans (((cls_eq_iff _ _).mpr he).trans (hcls v)))
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (A × MulAut N × N) := Nat.card_le_card_of_injective code hcode
    _ = _ := by rw [Nat.card_prod, Nat.card_prod, hN, Nat.mul_assoc]

/-- There are at most 340,838,858,664 classes at order 1944 with an order-81
kernel and a symmetric group on four points as quotient. -/
theorem gWith_order1944_symmetric_four_le :
    gWith (ExtensionOfKernelOrder 81 (Perm (Fin 4))) 1944 ≤ 340838858664 := by
  let N₀ := FiniteGrp.of ElementaryTernaryEightyOne
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E SymmetricFour)
  let R (N : FiniteGrp.{0}) := ¬ Nonempty (N ≃* N₀)
  let L (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 81 ∧ R N ∧ P N E
  have hN₀ : Nat.card N₀ = 81 := by
    change Nat.card ElementaryTernaryEightyOne = 81
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    decide
  have hfixed (N : FiniteGrp.{0}) (hN : Nat.card N = 81) :
      gWith (P N) 1944 ≤ 52 * Nat.card (MulAut N) * 81 ∧
        (R N → gWith (P N) 1944 ≤ 12 * 81 ^ 3 * 81) := by
    let : Finite (MulAut N) :=
      Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let T : Sylow 2 (MulAut N) := default
    obtain ⟨hT, hTsmall⟩ := order_eighty_one_aut_sylow_two_sq_eq_one_le hN T
    have hbound := gWith_order1944_fixed_symmetric_four_kernel_le N hN T
    refine ⟨hbound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hT)), ?_⟩
    intro h
    exact hbound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (hTsmall h)
      (card_mulAut_order_eighty_one_le_of_not_elementary hN h)))
  have hL : gWith L 1944 ≤ 462 * (12 * 81 ^ 3 * 81) := by
    have hb := gWith_by_restricted_kernel_le R P 81 1944 (12 * 81 ^ 3 * 81)
      (fun _ _ _ e ⟨S⟩ => ⟨changeKernel e S⟩) (fun N hN h => (hfixed N hN).2 h)
    have hg : gWith R 81 ≤ g 81 :=
      Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite 81)
    exact hb.trans (Nat.mul_le_mul_right _ (hg.trans g_eighty_one_le))
  have hcover : classesWith (ExtensionOfKernelOrder 81 SymmetricFour) 1944 ⊆
      classesWith L 1944 ∪ classesWith (P N₀) 1944 := by
    rintro _ ⟨G, ⟨hG, N, hN, ⟨S⟩⟩, rfl⟩
    by_cases h : Nonempty (N ≃* N₀)
    · exact Or.inr ⟨G, ⟨hG, ⟨changeKernel h.some.symm S⟩⟩, rfl⟩
    · exact Or.inl ⟨G, ⟨hG, N, hN, h, ⟨S⟩⟩, rfl⟩
  have h := Set.ncard_le_ncard hcover
    ((classesWith_finite L 1944).union (classesWith_finite (P N₀) 1944))
  have hE := (hfixed N₀ hN₀).1
  rw [show Nat.card (MulAut N₀) = 24261120 from card_mulAut_elementary_ternary_eighty_one] at hE
  exact h.trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add hL hE))

end Erdos1160

/-- info: 'Erdos1160.gWith_order1944_symmetric_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1944_symmetric_four_le
