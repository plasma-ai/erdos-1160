module

public import Erdos1160.BinaryCoreCentralizerAction
public import Erdos1160.BinaryLinearCoreCoverage
import Erdos1160.GeneratorTupleQuotientCover
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.BinaryLinearCoreCoverage
import all Erdos1160.OddPrimeActionBudget

/-! # A joint census for matrix and permutation actions of binary-core quotients -/

@[expose] public section

open Finset
namespace Erdos1160

/-- The number of bits allowed for a generator matrix and a permutation of the supplementary coordinates. -/
def binaryCoreProductGeneratorBits (d e : ℕ) : ℕ :=
  max 1 (d ^ 2) + e * (e.log2 + 1)

private def HasFixedBinaryProduct (a e b : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ d ≤ a, binaryCoreProductGeneratorBits d e * Group.rank D ≤ b ∧
    ∃ f : D →* MulAut (Multiplicative (Fin d → ZMod 2)) × Equiv.Perm (Fin e), Function.Injective f

/-- The supplementary degree is variable, with a unary length charged to the joint budget. -/
def HasBudgetedBinaryProduct (a b : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ d ≤ a, ∃ e, e + 1 + binaryCoreProductGeneratorBits d e * Group.rank D ≤ b ∧
    ∃ f : D →* MulAut (Multiplicative (Fin d → ZMod 2)) × Equiv.Perm (Fin e), Function.Injective f

private theorem gWith_fixed_binary_product_le (a e b n : ℕ) :
    gWith (HasFixedBinaryProduct a e b) n ≤ 2 ^ (a + b) := by
  classical
  let V (d : ℕ) := Multiplicative (Fin d → ZMod 2)
  let A (d : ℕ) := MulAut (V d) × Equiv.Perm (Fin e)
  let C (i : Fin (a + 1)) (D : FiniteGrp.{0}) :=
    (∃ f : D →* A i, Function.Injective f) ∧ Group.rank D ≤ b / binaryCoreProductGeneratorBits i e
  have hpos (d : ℕ) : 0 < binaryCoreProductGeneratorBits d e := by
    unfold binaryCoreProductGeneratorBits
    omega
  have hcount (i : Fin (a + 1)) : gWith (C i) n ≤ 2 ^ b := by
    let : Finite (MulAut (V i)) := Finite.of_injective (fun j : MulAut (V i) => (j : V i → V i)) DFunLike.coe_injective
    have hv : Nat.card (V i) = 2 ^ i.val := by
      change Nat.card (Fin i.val → ZMod 2) = _
      rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]
    have hA : Nat.card (MulAut (V i)) ≤ 2 ^ max 1 (i.val ^ 2) := by
      apply (card_mulAut_le_card_pow_rank (V i)).trans
      rw [hv, show Group.rank (V i) = i.val from rank_binary_coordinates _, ← pow_mul, ← pow_two]
      exact Nat.pow_le_pow_right (by decide) (le_max_right ..)
    have hfac : e.factorial ≤ 2 ^ (e * (e.log2 + 1)) := by
      calc
        _ ≤ e ^ e := Nat.factorial_le_pow _
        _ ≤ (2 ^ (e.log2 + 1)) ^ e := Nat.pow_le_pow_left Nat.lt_log2_self.le _
        _ = _ := by rw [← pow_mul,Nat.mul_comm]
    have hc : Nat.card (A i) ≤ 2 ^ binaryCoreProductGeneratorBits i e := by
      change Nat.card (MulAut (V i) × Equiv.Perm (Fin e)) ≤ _
      rw [Nat.card_prod,Nat.card_perm,Nat.card_fin,binaryCoreProductGeneratorBits,pow_add]
      exact Nat.mul_le_mul hA hfac
    apply (gWith_of_embeds_rank_le (A i) n _).trans ((Nat.pow_le_pow_left hc _).trans _)
    rw [← pow_mul,Nat.mul_comm]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)
  calc
    _ ≤ ∑ i, gWith (C i) n := by
      apply Higman.gWith_le_sum_of_order_cover
      rintro D _ ⟨d,hd,hb,hf⟩
      exact ⟨⟨d,by omega⟩,hf,(Nat.le_div_iff_mul_le (hpos d)).mpr ((Nat.mul_comm ..).trans_le hb)⟩
    _ ≤ ∑ _ : Fin (a + 1), 2 ^ b := sum_le_sum (fun i _ => hcount i)
    _ ≤ 2 ^ (a + b) := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add]
      exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := a))

theorem gWith_budgeted_binary_product_le (a b n : ℕ) :
    gWith (HasBudgetedBinaryProduct a b) n ≤ 2 ^ (a + b) := by
  classical
  let C (i : Fin b) := HasFixedBinaryProduct a (b - (i.val + 1)) i.val
  have hgeom (j : ℕ) : (∑ i ∈ range j, (2 : ℕ) ^ i) < 2 ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,pow_succ]; omega
  calc
    _ ≤ ∑ i, gWith (C i) n := by
      apply Higman.gWith_le_sum_of_order_cover
      rintro D _ ⟨d,hd,e,hb,hf⟩
      let i : Fin b := ⟨b - (e + 1),by omega⟩
      have he : b - (i.val + 1) = e := by dsimp [i]; omega
      refine ⟨i,d,hd,?_,?_⟩
      · change binaryCoreProductGeneratorBits d (b - (i.val + 1)) * Group.rank D ≤ i.val
        rw [he]
        dsimp [i]
        omega
      · rw [he]
        exact hf
    _ ≤ ∑ i : Fin b, 2 ^ (a + i.val) := sum_le_sum fun i _ => gWith_fixed_binary_product_le ..
    _ ≤ 2 ^ (a + b) := by
      simp only [pow_add, ← mul_sum]
      rw [Fin.sum_univ_eq_sum_range]
      exact Nat.mul_le_mul_left _ (hgeom b).le

/-- Count the lifts for every order with the specified binary valuation and odd part. -/
theorem gWith_binary_core_budgeted_product_le {a q : ℕ} (hq : Odd q) (b : ℕ) :
    gWith (HasBinaryCoreTerminalIn (HasBudgetedBinaryProduct a b)) (2 ^ a * q) ≤
      g (2 ^ a) * 2 ^ (2 * a + b + a ^ 2 + a * (q.log2 + 3)) := by
  apply (gWith_binary_core_terminal_le_of_sized_census hq _ (fun _ _ => gWith_budgeted_binary_product_le a b _)).trans
  apply Nat.mul_le_mul_left
  have hi : min a q + 1 ≤ 2 ^ a := (Nat.add_le_add_right (min_le_left _ _) 1).trans (Nat.lt_two_pow_self (n := a))
  have hq' : 3 * q ≤ 2 ^ (q.log2 + 3) := by
    rw [show q.log2 + 3 = (q.log2 + 1) + 2 by omega,pow_add,mul_comm (2 ^ (q.log2 + 1))]
    exact Nat.mul_le_mul (by decide) (Nat.lt_log2_self (n := q)).le
  have hp := Nat.pow_le_pow_left hq' a
  rw [← pow_mul,Nat.mul_comm (q.log2 + 3)] at hp
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_left _ hp)).trans_eq
  simp only [← pow_add]
  congr 1
  omega

def BinaryCoreMixedActionClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let a := n.factorization 2
  let t := m - (a + 1)
  256 ≤ t ∧ HasBinaryCoreTerminalIn (HasBudgetedBinaryProduct a (binaryCoreMatrixBudget a t)) G

/-- The auxiliary permutation action need only be faithful on the centralizer image. -/
theorem binaryCoreMixedActionClass_of_detecting_permutation {G : FiniteGrp.{0}} (P : Sylow 2 G) {m n e : ℕ}
    (hG : Nat.card G = n) (f : (G ⧸ P.normalCore) →* Equiv.Perm (Fin e))
    (hdis : binaryCoreCentralizerImage P ⊓ f.ker = ⊥)
    (ht : 256 ≤ m - (n.factorization 2 + 1))
    (hcost : e + 1 + binaryCoreProductGeneratorBits (Group.rank P.normalCore) e * Group.rank (G ⧸ P.normalCore) ≤
      binaryCoreMatrixBudget (n.factorization 2) (m - (n.factorization 2 + 1))) :
    BinaryCoreMixedActionClass m n G := by
  exact ⟨ht,P,Group.rank P.normalCore,hG ▸ rank_binary_core_le P,e,hcost,
    exists_faithful_binary_core_product_action P f hdis⟩

/-- A subgroup action of the quotient detects the remaining centralizer whenever its normal core meets the image trivially. -/
theorem binaryCoreMixedActionClass_of_cosets {G : FiniteGrp.{0}} (P : Sylow 2 G) {m n : ℕ}
    (hG : Nat.card G = n) (U : Subgroup (G ⧸ P.normalCore))
    (hdis : binaryCoreCentralizerImage P ⊓ U.normalCore = ⊥)
    (ht : 256 ≤ m - (n.factorization 2 + 1))
    (hcost : U.index + 1 + binaryCoreProductGeneratorBits (Group.rank P.normalCore) U.index * Group.rank (G ⧸ P.normalCore) ≤
      binaryCoreMatrixBudget (n.factorization 2) (m - (n.factorization 2 + 1))) :
    BinaryCoreMixedActionClass m n G := by
  let D := G ⧸ P.normalCore
  let f := MulAction.toPermHom D (D ⧸ U)
  let e := (Finite.equivFin (D ⧸ U)).trans (finCongr U.index_eq_card.symm)
  let k : D →* Equiv.Perm (Fin U.index) := e.permCongrHom.toMonoidHom.comp f
  have hker : k.ker = U.normalCore := by
    rw [U.normalCore_eq_ker]
    ext x
    change e.permCongrHom (f x) = 1 ↔ f x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  exact binaryCoreMixedActionClass_of_detecting_permutation P hG k (by rw [hker]; exact hdis) ht hcost

/-- A faithful action of a quotient by a normal subgroup also suffices when that subgroup misses the centralizer image. -/
theorem binaryCoreMixedActionClass_of_normal_quotient {G : FiniteGrp.{0}} (P : Sylow 2 G) {m n e : ℕ}
    (hG : Nat.card G = n) (N : Subgroup (G ⧸ P.normalCore)) [N.Normal]
    (hdis : binaryCoreCentralizerImage P ⊓ N = ⊥)
    (f : ((G ⧸ P.normalCore) ⧸ N) →* Equiv.Perm (Fin e)) (hf : Function.Injective f)
    (ht : 256 ≤ m - (n.factorization 2 + 1))
    (hcost : e + 1 + binaryCoreProductGeneratorBits (Group.rank P.normalCore) e * Group.rank (G ⧸ P.normalCore) ≤
      binaryCoreMatrixBudget (n.factorization 2) (m - (n.factorization 2 + 1))) :
    BinaryCoreMixedActionClass m n G := by
  let k := f.comp (QuotientGroup.mk' N)
  have hker : k.ker = N := by
    ext x
    change f (QuotientGroup.mk' N x) = 1 ↔ x ∈ N
    rw [← map_one f, hf.eq_iff]
    exact QuotientGroup.eq_one_iff x
  exact binaryCoreMixedActionClass_of_detecting_permutation P hG k (by rw [hker]; exact hdis) ht hcost

/-- Centerless centralizer images of affordable size are included regardless of splitting. -/
theorem binaryCoreMixedActionClass_of_centerless {G : FiniteGrp.{0}} (P : Sylow 2 G) {m n : ℕ}
    (hG : Nat.card G = n) (hZ : Subgroup.center (binaryCoreCentralizerImage P) = ⊥)
    (ht : 256 ≤ m - (n.factorization 2 + 1))
    (hcost : let e := Nat.card (binaryCoreCentralizerImage P)
             e + 1 + binaryCoreProductGeneratorBits (Group.rank P.normalCore) e * Group.rank (G ⧸ P.normalCore) ≤
               binaryCoreMatrixBudget (n.factorization 2) (m - (n.factorization 2 + 1))) :
    BinaryCoreMixedActionClass m n G := by
  exact ⟨ht,P,Group.rank P.normalCore,hG ▸ rank_binary_core_le P,_,hcost,
    exists_faithful_binary_core_centerless_action P hZ⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_binary_core_budgeted_product_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_binary_core_budgeted_product_le
