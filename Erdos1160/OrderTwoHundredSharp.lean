module

public import Erdos1160.OrderEightQuinaryMonomialActions
public import Erdos1160.PrimeSquareSylowSplitCount
import all Erdos1160.OddExtensionFibers
import all Erdos1160.OrderTwicePrimeSquare
import Erdos1160.PrimeSquareAutRankReduction
import Erdos1160.DihedralBinaryKernelCount

/-!
# Counting the order-200 semidirect products by complement model
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private abbrev CyclicKernel := Multiplicative (ZMod 25)
private abbrev PlaneKernel := Multiplicative QuinaryPlane

private def kernel (i : Fin 2) : FiniteGrp.{0} :=
  ![FiniteGrp.of CyclicKernel, FiniteGrp.of PlaneKernel] i

private abbrev complement (i : Fin 5) : FiniteGrp.{0} := FiniteGrp.of (OrderEightParent i)

private def budget (k : Fin 2) (i : Fin 5) : ℕ :=
  if k = 0 then 64 else (![32, 112, 176, 64, 64] : Fin 5 → ℕ) i

private theorem cyclic_count (i : Fin 5) :
    gWith (HasSplitPresentation (kernel 0) (complement i)) 200 ≤ 64 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let K := kernel 0
  let : IsCyclic K := inferInstanceAs (IsCyclic CyclicKernel)
  let S : Sylow 2 (MulAut K) := default
  have hK : Nat.card K = 5 ^ 2 := by
    change Nat.card CyclicKernel = 5 ^ 2
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rfl
  have hS : Nat.card S ≤ 4 :=
    Nat.le_of_dvd (by decide) (card_sylow_two_mulAut_cyclic_prime_square_dvd (by decide) hK S)
  have hQ : Nat.card (complement i) = 2 ^ 3 := Nat.card_fin 8
  exact gWith_split_le_of_sylow_aut K (complement i) 200 4 3
    (IsPGroup.of_card hQ) (rank_le_of_card_two_pow _ hQ) S hS (by decide)

private theorem plane_count (i : Fin 5) :
    gWith (HasSplitPresentation (kernel 1) (complement i)) 200 ≤ budget 1 i := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := kernel 1
  let Q := complement i
  obtain ⟨S, ⟨e⟩⟩ := exists_sylow_two_equiv_quinaryMonomial
  let rep (φ : Q →* QuinaryMonomial) : Q →* MulAut K :=
    S.toSubgroup.subtype.comp (e.symm.toMonoidHom.comp φ)
  have hQ : Nat.card Q = 2 ^ 3 := Nat.card_fin 8
  let : Finite (Q →* QuinaryMonomial) := Finite.of_injective
    (fun f : Q →* QuinaryMonomial => (f : Q → QuinaryMonomial)) DFunLike.coe_injective
  apply gWith_split_le_of_representatives K Q 200 (budget 1 i)
  refine ⟨Q →* QuinaryMonomial, inferInstance, rep, order_eight_quinary_monomial_action_count i, ?_⟩
  intro φ
  obtain ⟨ψ, hψ⟩ := exists_sylow_action_representatives (IsPGroup.of_card hQ) S φ
  refine ⟨e.toMonoidHom.comp ψ, ?_⟩
  have he : rep (e.toMonoidHom.comp ψ) = S.toSubgroup.subtype.comp ψ := by
    apply MonoidHom.ext
    intro x
    change S.toSubgroup.subtype (e.symm (e (ψ x))) = S.toSubgroup.subtype (ψ x)
    rw [e.symm_apply_apply]
  rw [he]
  exact hψ

private theorem order_two_hundred_models (G : FiniteGrp.{0}) (hG : Nat.card G = 200) :
    ∃ k i, HasSplitPresentation (kernel k) (complement i) G := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hcount (d : ℕ) (hd : d ∣ 8) (hm : d ≡ 1 [MOD 5]) : d = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 8) hd
    change d % 5 = 1 % 5 at hm
    have hcases : d = 1 ∨ d = 6 := by omega
    rcases hcases with rfl | rfl
    · rfl
    · exact ((by decide : ¬ 6 ∣ 8) hd).elim
  obtain ⟨N, hN, Q, hQ, φ, ⟨e⟩⟩ :=
    split_of_card_prime_pow_mul_of_unique_sylow_count (p := 5) (a := 2)
      (by decide : Nat.Coprime 5 8) hcount G hG
  obtain ⟨i, ⟨v⟩⟩ := order_eight_encoded_models Q hQ
  rcases order_prime_square_models Nat.prime_five N hN with hu | hu <;> obtain ⟨u⟩ := hu
  · refine ⟨0, i, ?_⟩
    change ∃ χ : OrderEightParent i →* MulAut CyclicKernel,
      Nonempty (G ≃* CyclicKernel ⋊[χ] OrderEightParent i)
    exact ⟨_, ⟨e.trans (SemidirectProduct.congr' (φ₁ := φ) u v)⟩⟩
  · refine ⟨1, i, ?_⟩
    change ∃ χ : OrderEightParent i →* MulAut PlaneKernel,
      Nonempty (G ≃* PlaneKernel ⋊[χ] OrderEightParent i)
    exact ⟨_, ⟨e.trans (SemidirectProduct.congr' (φ₁ := φ) u v)⟩⟩

/-- The order-eight action counts bound the number of groups of order 200
by 768. -/
theorem g_two_hundred_le_768 : g 200 ≤ 768 := by
  let P (i : Fin 2 × Fin 5) := HasSplitPresentation (kernel i.1) (complement i.2)
  have hcover := gWith_le_sum_of_cover (fun _ => True) P 200 (by
    intro G hG _
    obtain ⟨k, i, h⟩ := order_two_hundred_models G hG
    exact ⟨(k, i), h⟩)
  have hbound (k : Fin 2) (i : Fin 5) :
      gWith (HasSplitPresentation (kernel k) (complement i)) 200 ≤ budget k i := by
    fin_cases k
    · exact cyclic_count i
    · exact plane_count i
  calc
    g 200 = gWith (fun _ => True) 200 := by simp [g, gWith]
    _ ≤ ∑ i, gWith (P i) 200 := hcover
    _ ≤ ∑ i : Fin 2 × Fin 5, budget i.1 i.2 := sum_le_sum fun i _ => hbound i.1 i.2
    _ = 768 := by decide

end Erdos1160

/-- info: 'Erdos1160.g_two_hundred_le_768' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_le_768
