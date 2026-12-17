module

public import Erdos1160.HigmanClassTwoContribution
public import Erdos1160.HigmanGeometricCardinality
public import Erdos1160.ExponentTwoGanea
public import Erdos1160.Table255BurnsideArithmetic

/-!
# An elementary central square count at order `2 ^ 255`
-/

@[expose] public section

open Finset Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

private theorem table255_burnside_rank_le (d e : ℕ) (hd : d ≤ 255)
    (hId : (255 - d) * (d * (d + 1) / 2 - (255 - d)) ≤ d * d + e)
    (hNon : ∀ f < d,
      2 * f * (d - f) + (d - f) * (d - f) +
        (255 - d) * (d * (max f ((d - f) / 2) + 1) / 2) ≤ d * d + e) :
    quadraticKernelSumBound d (255 - d) / glCard d ≤ 2 ^ (e + 12) := by
  let k := 255 - d
  let D := d * (d + 1) / 2
  let G := glCard d
  let U : ℕ := 16 * 2 ^ e
  let row (f : Fin d) :=
    min G (gaussCard d f * (2 ^ (f * (d - f)) * glCard (d - f))) *
      min (gaussCard D k) (quadraticNonidentityKernelBound d k f)
  have hscale (b : ℕ) (hb : b ≤ d * d + e) : 4 * 2 ^ b ≤ U * G := by
    calc
      _ ≤ 4 * 2 ^ (d * d + e) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hb)
      _ = (4 * 2 ^ e) * 2 ^ (d * d) := by
        rw [pow_add 2 (d * d) e, Nat.mul_comm (2 ^ (d * d)) (2 ^ e), Nat.mul_assoc]
      _ ≤ (4 * 2 ^ e) * (4 * G) := Nat.mul_le_mul_left _ (pow_sq_le_four_mul_glCard d)
      _ = _ := by
        change (4 * 2 ^ e) * (4 * G) = (16 * 2 ^ e) * G
        rw [show (16 : ℕ) = 4 * 4 from rfl]
        ac_rfl
  have hid : gaussCard D k ≤ U * G :=
    (gaussCard_le_four_pow D k).trans (hscale _ hId)
  have hrow (f : Fin d) : row f ≤ U * G := by
    let r := d - f.val
    let s := max f.val (r / 2)
    have hleft : min G (gaussCard d f * (2 ^ (f.val * r) * glCard r)) ≤
        4 * 2 ^ (2 * f.val * r + r * r) := by
      calc
        _ ≤ (4 * 2 ^ (f.val * r)) * (2 ^ (f.val * r) * 2 ^ (r * r)) :=
          (min_le_right _ _).trans (Nat.mul_le_mul (gaussCard_le_four_pow d f)
            (Nat.mul_le_mul_left _ (glCard_le r)))
        _ = _ := by
          rw [show 2 * f.val * r + r * r = f.val * r + (f.val * r + r * r) by ring]
          rw [pow_add, pow_add, Nat.mul_assoc]
    have hright : min (gaussCard D k) (quadraticNonidentityKernelBound d k f) ≤
        2 ^ (k * (d * (s + 1) / 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc
      row f ≤ (4 * 2 ^ (2 * f.val * r + r * r)) * 2 ^ (k * (d * (s + 1) / 2)) :=
        Nat.mul_le_mul hleft hright
      _ = 4 * 2 ^ (2 * f.val * r + r * r + k * (d * (s + 1) / 2)) := by
        rw [Nat.mul_assoc, ← pow_add]
      _ ≤ U * G := hscale _ (hNon f.val f.isLt)
  have hsum : quadraticKernelSumBound d k ≤ ((d + 1) * U) * G := by
    change gaussCard D k + (∑ f : Fin d, row f) ≤ _
    calc
      _ ≤ U * G + ∑ _ : Fin d, U * G :=
        Nat.add_le_add hid (sum_le_sum fun f _ => hrow f)
      _ = _ := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin,
          Nat.add_mul d 1 U, Nat.add_mul (d * U) (1 * U) G, one_mul, Nat.mul_assoc d U G, add_comm]
  let : Finite (AddAut (Fin d → ZMod 2)) := finite_addAut d
  have hG : 0 < G := by
    change 0 < glCard d
    rw [← card_addAut_eq_glCard]
    exact Nat.card_pos
  have h := Nat.div_le_div_right (c := G) hsum
  rw [Nat.mul_div_cancel _ hG] at h
  refine h.trans ?_
  calc
    (d + 1) * U ≤ 256 * U := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (e + 12) := by
      change 256 * (16 * 2 ^ e) = _
      rw [← Nat.mul_assoc, show (256 : ℕ) * 16 = 2 ^ 12 from rfl, ← pow_add, Nat.add_comm]

/-- A bound on the central elementary square family at the last required dyadic table row. -/
theorem central_elementary_square_count_255_le_of_arithmetic (e : ℕ)
    (hId : ∀ d ≤ 255, (255 - d) * (d * (d + 1) / 2 - (255 - d)) ≤ d * d + e)
    (hNon : ∀ d ≤ 255, ∀ f < d,
      2 * f * (d - f) + (d - f) * (d - f) +
        (255 - d) * (d * (max f ((d - f) / 2) + 1) / 2) ≤ d * d + e) :
    gWith (fun G => HasCentralElementarySquares G) (2 ^ 255) ≤ 2 ^ (e + 20) := by
  calc
    _ ≤ ∑ d ∈ range (255 + 1), quadraticKernelSumBound d (255 - d) / glCard d :=
      central_elementary_square_count_le_split_bound 255
    _ ≤ ∑ _d ∈ range (255 + 1), (2 : ℕ) ^ (e + 12) := by
      refine sum_le_sum fun d hd => ?_
      have hd' : d ≤ 255 := Nat.le_of_lt_succ (mem_range.mp hd)
      exact table255_burnside_rank_le d e hd' (hId d hd') (hNon d hd')
    _ = 2 ^ (e + 20) := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), card_range,
        show (255 : ℕ) + 1 = 2 ^ 8 from rfl, ← pow_add]
      congr 1
      omega

/-- The central elementary square family fits below the exact quarter-bit
table budget at order `2 ^ 255`. -/
theorem central_elementary_square_count_255_le :
    gWith (fun G => HasCentralElementarySquares G) (2 ^ 255) ≤ 2 ^ 1199876 := by
  have h := central_elementary_square_count_255_le_of_arithmetic 1199856
    (fun _ hd => table255_burnside_identity_exp hd)
    (fun _ hd _ hf => by simpa only [pow_two] using table255_burnside_nonidentity_exp hd hf)
  rwa [show (1199856 : ℕ) + 20 = 1199876 from rfl] at h

/-- When the third lower exponent-two layer is trivial, the square-generated
subgroup is central and elementary abelian. -/
theorem hasCentralElementarySquares_of_third_exponentTwoLayer_eq_bot {G : Type*} [Group G]
    (h : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) = ⊥) :
    HasCentralElementarySquares G := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let S := closure (Set.range fun x : G => x ^ 2)
  have hSR : S ≤ R := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    exact square_mem_exponentTwoLayer (mem_top x)
  have hR : R ≤ center G := by
    intro x hx
    refine mem_center_iff.mpr fun y => ?_
    have hm : ⁅x, y⁆ ∈ exponentTwoLayer R := by
      exact (show ⁅R, ⊤⁆ ≤ exponentTwoLayer R from le_sup_left)
        (commutator_mem_commutator hx (mem_top y))
    rw [h, mem_bot] at hm
    exact (commutatorElement_eq_one_iff_mul_comm.mp hm).symm
  refine ⟨hSR.trans hR, fun x => Subtype.ext ?_⟩
  have hsq : (x : G) ^ 2 ∈ exponentTwoLayer R := square_mem_exponentTwoLayer (hSR x.property)
  rwa [h, mem_bot] at hsq

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.central_elementary_square_count_255_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.central_elementary_square_count_255_le
