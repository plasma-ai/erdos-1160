module

public import Erdos1160.Order3024MarkedImage
import all Erdos1160.PrimeSquareAutRank
import all Erdos1160.FullIndexPrimeSylowCount
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Prod

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order3024

abbrev Linear := Perm (Fin 5) × (ZMod 7)ˣ
abbrev Invol := {a : Linear // a ^ 2 = 1}
abbrev Fourth := {a : Linear // a ^ 4 = 1}
abbrev Cube := {c : Linear // c ^ 3 = 1}
abbrev InvolPair := {b : Invol × Invol // (b.1 : Linear) * b.2 = (b.2 : Linear) * b.1}
abbrev Binary := Fourth ⊕ InvolPair

def binaryGroup : Binary → Subgroup Linear
  | .inl u => zpowers u.val
  | .inr b => zpowers b.val.1.val ⊔ zpowers b.val.2.val

def complement (b : Binary) (c : Cube) := binaryGroup b ⊔ zpowers c.val

theorem exists_complement_code (K : Subgroup Linear) (hK : Nat.card K = 12) :
    ∃ b : Binary, ∃ c : Cube, orderOf c.val = 3 ∧ complement b c = K := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let S : Sylow 2 K := default
  have hS : Nat.card S = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 3) hK (by decide)).1
  let f := K.subtype.comp S.toSubgroup.subtype
  have hf : Function.Injective f := K.subtype_injective.comp S.toSubgroup.subtype_injective
  have hcard : Nat.card f.range = 4 := (Nat.card_congr (MonoidHom.ofInjective hf).symm.toEquiv).trans hS
  have hbin : ∃ b : Binary, binaryGroup b = f.range := by
    by_cases hu : ∃ u : S, orderOf u = 4
    · obtain ⟨u, hu⟩ := hu
      have ho := (orderOf_injective f hf u).trans hu
      refine ⟨.inl ⟨f u, ho ▸ pow_orderOf_eq_one _⟩, ?_⟩
      change zpowers (f u) = f.range
      have huR : f u ∈ f.range := ⟨u, rfl⟩
      apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr huR)
      rw [Nat.card_zpowers, ho, hcard]
    · have he (x : S) : (f x) ^ 2 = 1 := by
        have hd : orderOf x ∣ 4 := hS ▸ orderOf_dvd_natCard x
        have hl := Nat.le_of_dvd (by decide : 0 < 4) hd
        have hne : orderOf x ≠ 4 := fun h => hu ⟨x, h⟩
        have hc : ∀ k : Fin 5, k.val ∣ 4 → k.val ≠ 4 → k.val ∣ 2 := by decide
        rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp (hc ⟨orderOf x, Nat.lt_succ_of_le hl⟩ hd hne), map_one]
      have hr : Group.rank S ≤ 2 := (Erdos1160.rank_le_prime_factor_length S).trans (by
        rw [hS]; decide +kernel)
      obtain ⟨a, ha⟩ := Erdos1160.exists_generating_tuple_of_rank_le hr
      let : IsMulCommutative S := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hS
      let u : Invol := ⟨f (a 0), he _⟩
      let v : Invol := ⟨f (a 1), he _⟩
      have hc : u.val * v.val = v.val * u.val := by
        simpa only [map_mul] using congrArg f (mul_comm' (a 0) (a 1))
      refine ⟨.inr ⟨(u, v), hc⟩, le_antisymm ?_ ?_⟩
      · exact sup_le (zpowers_le.mpr ⟨a 0, rfl⟩) (zpowers_le.mpr ⟨a 1, rfl⟩)
      · rw [← Subgroup.map_top f, ← ha, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact (show zpowers u.val ≤ zpowers u.val ⊔ zpowers v.val from le_sup_left) (mem_zpowers _)
        · exact (show zpowers v.val ≤ zpowers u.val ⊔ zpowers v.val from le_sup_right) (mem_zpowers _)
  obtain ⟨b, hb⟩ := hbin
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 (by rw [hK]; decide)
  have hu' : orderOf (u : Linear) = 3 := (Subgroup.orderOf_coe u).trans hu
  let c : Cube := ⟨u.val, hu' ▸ pow_orderOf_eq_one u.val⟩
  have hle : complement b c ≤ K := by
    change binaryGroup b ⊔ zpowers u.val ≤ K
    rw [hb]
    exact sup_le (by rintro _ ⟨x, rfl⟩; exact (x : K).property) (zpowers_le.mpr u.property)
  have hd4 : 4 ∣ Nat.card (complement b c) := by
    rw [← hcard, ← hb]
    exact Subgroup.card_dvd_of_le (show binaryGroup b ≤ complement b c from le_sup_left)
  have hd3 : 3 ∣ Nat.card (complement b c) := by
    rw [← hu', ← Nat.card_zpowers u.val]
    exact Subgroup.card_dvd_of_le (show zpowers u.val ≤ complement b c from le_sup_right)
  have hd := (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd hd4 hd3
  exact ⟨b, c, hu', Subgroup.eq_of_le_of_card_ge hle (hK ▸ Nat.le_of_dvd Nat.card_pos hd)⟩


private abbrev Blocks := Perm (Fin 5)
private abbrev Scalars := (ZMod 7)ˣ
private abbrev Roots (A : Type) [Group A] (k : ℕ) := {x : A // x ^ k = 1}
private abbrev BlockInvol := Roots Blocks 2
private abbrev ScalarInvol := Roots Scalars 2
private abbrev BlockPair := {b : BlockInvol × BlockInvol //
  (b.1 : Blocks) * b.2 = (b.2 : Blocks) * b.1}

private def splitRoots (k : ℕ) : Roots Linear k ≃ Roots Blocks k × Roots Scalars k where
  toFun x := (⟨x.val.1, congrArg Prod.fst x.property⟩, ⟨x.val.2, congrArg Prod.snd x.property⟩)
  invFun x := ⟨(x.1.val, x.2.val), Prod.ext x.1.property x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def splitPairs : InvolPair ≃ BlockPair × (ScalarInvol × ScalarInvol) where
  toFun x :=
    (⟨((splitRoots 2 x.val.1).1, (splitRoots 2 x.val.2).1), congrArg Prod.fst x.property⟩,
      (splitRoots 2 x.val.1).2, (splitRoots 2 x.val.2).2)
  invFun x :=
    ⟨((splitRoots 2).symm (x.1.val.1, x.2.1), (splitRoots 2).symm (x.1.val.2, x.2.2)),
      Prod.ext x.1.property (mul_comm _ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Identity, transpositions, then the products of two disjoint transpositions. -/
private def blockInvolution : Fin 26 → Blocks :=
  ![1, swap 0 1, swap 0 2,
    swap 0 3, swap 0 4, swap 1 2,
    swap 1 3, swap 1 4, swap 2 3,
    swap 2 4, swap 3 4, swap 0 1 * swap 2 3,
    swap 0 1 * swap 2 4, swap 0 1 * swap 3 4, swap 0 2 * swap 1 3,
    swap 0 2 * swap 1 4, swap 0 2 * swap 3 4, swap 0 3 * swap 1 2,
    swap 0 3 * swap 1 4, swap 0 3 * swap 2 4, swap 0 4 * swap 1 2,
    swap 0 4 * swap 1 3, swap 0 4 * swap 2 3, swap 1 2 * swap 3 4,
    swap 1 3 * swap 2 4, swap 1 4 * swap 2 3]

private theorem blockInvolution_sq : ∀ i, blockInvolution i ^ 2 = 1 := by decide +kernel

private theorem blockInvolution_separates (i j : Fin 26)
    (h : blockInvolution i = blockInvolution j) : i = j := by
  have hsep : ∀ j : Fin 26,
      (∀ x : Fin 5, blockInvolution i x = blockInvolution j x) → i = j := by
    clear h j
    fin_cases i <;> decide +kernel
  exact hsep j fun x => congrArg (fun a : Blocks => a x) h

private noncomputable def blockInvolutionEquiv : Fin 26 ≃ BlockInvol := by
  let f (i : Fin 26) : BlockInvol := ⟨blockInvolution i, blockInvolution_sq i⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  constructor
  · intro i j h
    exact blockInvolution_separates i j (congrArg Subtype.val h)
  · rw [Fintype.card_fin, Fintype.card_subtype]
    decide +kernel

private def blockCommutes (i j : Fin 26) : Prop :=
  ∀ x : Fin 5, blockInvolution i (blockInvolution j x) = blockInvolution j (blockInvolution i x)

private instance (i j : Fin 26) : Decidable (blockCommutes i j) := by
  unfold blockCommutes
  infer_instance

private def rowSize (i : Fin 26) : ℕ :=
  if i = 0 then 26 else if i.val ≤ 10 then 8 else 6

private theorem block_row_size (i : Fin 26) :
    Nat.card {j : Fin 26 // blockCommutes i j} = rowSize i := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  fin_cases i <;> decide +kernel

private theorem block_pair_card : Nat.card BlockPair = 196 := by
  let E := Equiv.prodCongr blockInvolutionEquiv blockInvolutionEquiv
  let e : {ij : Fin 26 × Fin 26 // blockCommutes ij.1 ij.2} ≃ BlockPair :=
    Equiv.subtypeEquiv E fun ij => by
      change (∀ x : Fin 5,
        blockInvolution ij.1 (blockInvolution ij.2 x) = blockInvolution ij.2 (blockInvolution ij.1 x)) ↔
        blockInvolution ij.1 * blockInvolution ij.2 = blockInvolution ij.2 * blockInvolution ij.1
      constructor
      · intro h
        apply Equiv.ext
        intro x
        exact h x
      · intro h x
        exact congrArg (fun p : Blocks => p x) h
  have h := Nat.card_congr ((Equiv.subtypeProdEquivSigmaSubtype blockCommutes).symm.trans e)
  rw [← h, Nat.card_sigma]
  simp_rw [block_row_size]
  decide +kernel

theorem code_card : Nat.card Binary = 896 ∧ Nat.card Cube = 63 := by
  have hfour : Nat.card (Roots Blocks 4) = 56 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  have hcube : Nat.card (Roots Blocks 3) = 21 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  have hs2 : Nat.card (Roots Scalars 2) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  have hs3 : Nat.card (Roots Scalars 3) = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  have hs4 : Nat.card (Roots Scalars 4) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  constructor
  · rw [Nat.card_sum, Nat.card_congr (splitRoots 4), Nat.card_congr splitPairs, Nat.card_prod,
      Nat.card_prod, Nat.card_prod, hfour, hs4, block_pair_card, hs2]
  · rw [Nat.card_congr (splitRoots 3), Nat.card_prod, hcube, hs3]

end Erdos1160.Order3024
