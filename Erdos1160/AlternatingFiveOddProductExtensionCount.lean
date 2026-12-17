module

public import Erdos1160.FivePointGenerators
public import Erdos1160.MarkedOuterActionSylowDefectCount
import Erdos1160.SylowCore
import Mathlib.Tactic.FinCases

/-!
# Extensions by the product of an alternating group and an odd group

A five-cycle and the odd direct factor form a solvable subgroup of odd
order. One involution supplements that subgroup, and the Sylow two-subgroup
of the quotient has order four.
-/

@[expose] public section

namespace Erdos1160

local notation "A5" => alternatingGroup (Fin 5)

/-- For a fixed binary kernel, the odd factors and one marked involution
bound the outer actions of the quotient. The Sylow subgroup of order four
contributes three kernel-valued defects. -/
theorem gWith_extension_alternating_five_odd_product_le
    (N S : Type) [Group N] [Finite N] [Group S] [Finite S] [Group.IsSolvable S]
    {a : ℕ} (hN : Nat.card N = 2 ^ a) (hS : Odd (Nat.card S)) :
    let O := MulAut N ⧸ (MulAut.conj : N →* MulAut N).range
    gWith (fun E => Nonempty (GroupExtension N E (A5 × S))) (Nat.card N * (60 * Nat.card S)) ≤
      (4 ^ a) ^ ((Nat.card S).primeFactorsList.length + 1) * Nat.card O * Nat.card N ^ 3 := by
  intro O
  have hA : Nat.card A5 = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  obtain ⟨q, hq, hq0, hq1⟩ := exists_generators_alternating_five_with_order_two_and_fifth_power
  have hz : q 1 ≠ 1 := by
    intro he
    have hle : (⊤ : Subgroup A5) ≤ Subgroup.zpowers (q 0) := by
      rw [← hq]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Subgroup.mem_zpowers _
      · change q 1 ∈ Subgroup.zpowers (q 0)
        rw [he]
        exact (Subgroup.zpowers (q 0)).one_mem
    have hcard := Subgroup.card_le_of_le hle
    rw [Subgroup.card_top, hA, Nat.card_zpowers, hq0] at hcard
    omega
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hz5 : orderOf (q 1) = 5 := orderOf_eq_prime hq1 hz
  let Q := A5 × S
  let C := Subgroup.zpowers (q 1)
  let H : Subgroup Q := C.prod (⊤ : Subgroup S)
  let e := C.prodEquiv (⊤ : Subgroup S)
  let : Group.IsSolvable H :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  have hH : Nat.card H = 5 * Nat.card S := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Subgroup.card_top]
    change Nat.card (Subgroup.zpowers (q 1)) * Nat.card S = _
    rw [Nat.card_zpowers, hz5]
  have hHodd : Odd (Nat.card H) := hH ▸ (by decide : Odd 5).mul hS
  let x : Fin 1 → Q := fun _ => (q 0, 1)
  have hgen : H ⊔ Subgroup.closure (Set.range x) = ⊤ := by
    have hleft : H ≤ H ⊔ Subgroup.closure (Set.range x) := le_sup_left
    have hright : Subgroup.closure (Set.range x) ≤ H ⊔ Subgroup.closure (Set.range x) := le_sup_right
    apply top_unique
    rw [← Subgroup.top_prod_top]
    apply Subgroup.prod_le_iff.mpr
    constructor
    · apply Subgroup.map_le_iff_le_comap.mpr
      rw [← hq]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hright (Subgroup.subset_closure ⟨0, rfl⟩)
      · exact hleft ⟨Subgroup.mem_zpowers _, Subgroup.mem_top _⟩
    · apply Subgroup.map_le_iff_le_comap.mpr
      intro s _
      exact hleft ⟨C.one_mem, Subgroup.mem_top s⟩
  have hQ : Nat.card Q = 60 * Nat.card S := by
    change Nat.card (A5 × S) = _
    rw [Nat.card_prod, hA]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Q := default
  have hQ₂ : Nat.card Q = 2 ^ 2 * (15 * Nat.card S) := by
    rw [hQ, ← Nat.mul_assoc, show (2 : ℕ) ^ 2 * 15 = 60 by decide]
  obtain ⟨hP, hPindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hQ₂
    ((by decide : Odd 15).mul hS).not_two_dvd_nat
  have hcop : (Nat.card N).Coprime P.index := by
    rw [hN, hPindex]
    exact (Nat.coprime_two_left.mpr ((by decide : Odd 15).mul hS)).pow_left _
  have hlen : (Nat.card H).primeFactorsList.length = (Nat.card S).primeFactorsList.length + 1 := by
    rw [hH]
    have h := (Nat.perm_primeFactorsList_mul (by decide : 5 ≠ 0) (Nat.card_pos (α := S)).ne').length_eq
    rw [List.length_append, Nat.primeFactorsList_prime Nat.prime_five, List.length_singleton] at h
    exact h.trans (Nat.add_comm _ _)
  simpa only [hQ, hlen, pow_one, show (2 + 1 : ℕ).choose 2 = 3 by decide] using
    gWith_extension_le_of_solvable_odd_subgroup_and_sylow_defects N Q hN H x hgen hHodd
      (P : Subgroup Q) hP hcop

end Erdos1160

/-- info: 'Erdos1160.gWith_extension_alternating_five_odd_product_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_alternating_five_odd_product_le
