module

public import Mathlib.Data.Fin.Init
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Closed subsets of the four-dimensional binary space

A nonzero closed subset has one of sixty-six marked generator rows. A
greedy choice of ordered generators reduces coverage to checks in the
one-, two- and three-generator cases. Four independent generators span
the whole space.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The chosen ordered bases of the nonzero binary subspaces. -/
def fourFourActionRowBasis : Fin 66 → Fin 5 → Fin 16 :=
  ![
    ![1, 0, 0, 0, 0],
    ![2, 0, 0, 0, 0],
    ![3, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0],
    ![5, 0, 0, 0, 0],
    ![6, 0, 0, 0, 0],
    ![7, 0, 0, 0, 0],
    ![8, 0, 0, 0, 0],
    ![9, 0, 0, 0, 0],
    ![10, 0, 0, 0, 0],
    ![11, 0, 0, 0, 0],
    ![12, 0, 0, 0, 0],
    ![13, 0, 0, 0, 0],
    ![14, 0, 0, 0, 0],
    ![15, 0, 0, 0, 0],
    ![1, 2, 0, 0, 0],
    ![1, 4, 0, 0, 0],
    ![6, 7, 0, 0, 0],
    ![9, 1, 0, 0, 0],
    ![11, 1, 0, 0, 0],
    ![13, 1, 0, 0, 0],
    ![14, 15, 0, 0, 0],
    ![6, 2, 0, 0, 0],
    ![7, 2, 0, 0, 0],
    ![8, 2, 0, 0, 0],
    ![11, 2, 0, 0, 0],
    ![14, 2, 0, 0, 0],
    ![13, 2, 0, 0, 0],
    ![7, 4, 0, 0, 0],
    ![6, 3, 0, 0, 0],
    ![11, 3, 0, 0, 0],
    ![9, 3, 0, 0, 0],
    ![3, 15, 0, 0, 0],
    ![13, 14, 0, 0, 0],
    ![8, 4, 0, 0, 0],
    ![13, 4, 0, 0, 0],
    ![14, 4, 0, 0, 0],
    ![11, 4, 0, 0, 0],
    ![13, 5, 0, 0, 0],
    ![9, 5, 0, 0, 0],
    ![5, 15, 0, 0, 0],
    ![11, 14, 0, 0, 0],
    ![6, 14, 0, 0, 0],
    ![6, 15, 0, 0, 0],
    ![6, 10, 0, 0, 0],
    ![6, 11, 0, 0, 0],
    ![7, 15, 0, 0, 0],
    ![7, 14, 0, 0, 0],
    ![13, 7, 0, 0, 0],
    ![11, 7, 0, 0, 0],
    ![6, 2, 7, 0, 0],
    ![11, 2, 8, 0, 0],
    ![13, 2, 14, 0, 0],
    ![13, 1, 4, 0, 0],
    ![11, 4, 14, 0, 0],
    ![6, 7, 14, 0, 0],
    ![6, 7, 11, 0, 0],
    ![6, 2, 14, 0, 0],
    ![6, 2, 15, 0, 0],
    ![7, 2, 15, 0, 0],
    ![7, 2, 14, 0, 0],
    ![7, 4, 15, 0, 0],
    ![7, 4, 14, 0, 0],
    ![6, 11, 14, 0, 0],
    ![6, 3, 15, 0, 0],
    ![6, 2, 7, 14, 0]]

/-- The number of active entries in a basis row. -/
def fourFourActionRowRank : Fin 66 → ℕ :=
  ![
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 3, 3, 3, 3, 4]

/-- Adjoin one binary generator to a set closed under XOR. -/
def fourFourXorAdjoin (A : Finset (Fin 16)) (x : Fin 16) : Finset (Fin 16) :=
  A ∪ A.image (fun a => a ^^^ x)

/-- The subset obtained by adjoining the five row entries. -/
def fourFourActionRowSpan (j : Fin 66) : Finset (Fin 16) :=
  [fourFourActionRowBasis j 0, fourFourActionRowBasis j 1, fourFourActionRowBasis j 2,
    fourFourActionRowBasis j 3, fourFourActionRowBasis j 4].foldl fourFourXorAdjoin {0}

private def rowMasks : Fin 66 → ℕ :=
  ![
    3, 5, 9, 17, 33, 65, 129, 257,
    513, 1025, 2049, 4097, 8193, 16385, 32769, 15,
    51, 195, 771, 3075, 12291, 49155, 85, 165,
    1285, 2565, 20485, 40965, 153, 105, 2313, 1545,
    36873, 24585, 4369, 8721, 17425, 34833, 8481, 4641,
    33825, 18465, 16705, 33345, 5185, 10305, 33153, 17025,
    9345, 6273, 255, 3855, 61455, 13107, 52275, 50115,
    15555, 21845, 43605, 42405, 23205, 39321, 26265, 26985,
    38505, 65535]

private def supportMask (A : Finset (Fin 16)) : ℕ := ∑ x ∈ A, 2 ^ x.val

private def locate (A : Finset (Fin 16)) : Fin 66 :=
  ((List.finRange 66).find? fun i => rowMasks i == supportMask A).getD 0

private def oneSpan (x : Fin 16) : Finset (Fin 16) := fourFourXorAdjoin {0} x
private def twoSpan (x y : Fin 16) : Finset (Fin 16) := fourFourXorAdjoin (oneSpan x) y
private def threeSpan (x y z : Fin 16) : Finset (Fin 16) := fourFourXorAdjoin (twoSpan x y) z

private theorem oneSpan_row : ∀ x : Fin 16, x ≠ 0 →
    fourFourActionRowSpan (locate (oneSpan x)) = oneSpan x := by
  decide +kernel

private theorem twoSpan_row : ∀ (x y : Fin 16), x ≠ 0 → x < y →
    fourFourActionRowSpan (locate (twoSpan x y)) = twoSpan x y := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem threeSpan_row : ∀ (x y z : Fin 16), x ≠ 0 → x < y → y < z → z ∉ twoSpan x y →
    fourFourActionRowSpan (locate (threeSpan x y z)) = threeSpan x y z := by
  decide +kernel

private theorem fullSpan_row : fourFourActionRowSpan 65 = Finset.univ := by decide +kernel

/-- The basis row spans exactly as many points as its rank predicts. -/
theorem fourFourActionRowSpan_card (j : Fin 66) :
    (fourFourActionRowSpan j).card = 2 ^ fourFourActionRowRank j :=
  (by decide +kernel : ∀ i : Fin 66, (fourFourActionRowSpan i).card = 2 ^ fourFourActionRowRank i) j

/-- Each row has a nonempty active part of length at most four. -/
theorem fourFourActionRowRank_range (j : Fin 66) :
    0 < fourFourActionRowRank j ∧ fourFourActionRowRank j ≤ 4 :=
  (by decide +kernel : ∀ i : Fin 66, 0 < fourFourActionRowRank i ∧ fourFourActionRowRank i ≤ 4) j

/-- Every position after the active basis is zero. -/
theorem fourFourActionRowBasis_passive (j : Fin 66) (i : Fin 5)
    (hi : fourFourActionRowRank j ≤ i.val) : fourFourActionRowBasis j i = 0 :=
  (by decide +kernel : ∀ (j' : Fin 66) (i' : Fin 5),
    fourFourActionRowRank j' ≤ i'.val → fourFourActionRowBasis j' i' = 0) j i hi

private theorem xor_assoc_sixteen (a b c : Fin 16) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := Fin.xor_assoc (n := 4) rfl a b c

private theorem xor_translate_twice (x a : Fin 16) : (a ^^^ x) ^^^ x = a := by
  rw [xor_assoc_sixteen, Fin.xor_self, Fin.xor_zero]

private theorem xor_translate_injective (x : Fin 16) : Function.Injective (fun a : Fin 16 => a ^^^ x) := by
  intro a b h
  have he := congrArg (fun t : Fin 16 => t ^^^ x) h
  rwa [xor_translate_twice, xor_translate_twice] at he

private def XorClosed (A : Finset (Fin 16)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ^^^ b ∈ A

private theorem xorAdjoin_subset {A H : Finset (Fin 16)} (hA : A ⊆ H)
    (hH : XorClosed H) {x : Fin 16} (hx : x ∈ H) : fourFourXorAdjoin A x ⊆ H := by
  intro y hy
  rcases Finset.mem_union.mp hy with hy | hy
  · exact hA hy
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact hH a (hA ha) x hx

private theorem xorAdjoin_contains {A : Finset (Fin 16)} (hA : (0 : Fin 16) ∈ A) (x : Fin 16) :
    x ∈ fourFourXorAdjoin A x := by
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨0, hA, by rw [Fin.xor_comm, Fin.xor_zero]⟩

private theorem xorAdjoin_closed {A : Finset (Fin 16)} (hA : XorClosed A) (x : Fin 16) :
    XorClosed (fourFourXorAdjoin A x) := by
  have hm (a b : Fin 16) (ha : a ∈ A) (hb : b ∈ A) :
      a ^^^ (b ^^^ x) ∈ fourFourXorAdjoin A x := by
    rw [← xor_assoc_sixteen]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a ^^^ b, hA a ha b hb, rfl⟩)
  intro a ha b hb
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact Finset.mem_union_left _ (hA a ha b hb)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
    exact hm a z ha hz
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    rw [Fin.xor_comm]
    exact hm b z hb hz
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
    have he : (v ^^^ x) ^^^ (w ^^^ x) = v ^^^ w := by
      rw [← xor_assoc_sixteen (v ^^^ x) w x, xor_assoc_sixteen v x w,
        Fin.xor_comm x w, ← xor_assoc_sixteen v w x, xor_translate_twice]
    rw [he]
    exact Finset.mem_union_left _ (hA v hv w hw)

private theorem xorAdjoin_card {A : Finset (Fin 16)} (hA : XorClosed A)
    {x : Fin 16} (hx : x ∉ A) : (fourFourXorAdjoin A x).card = 2 * A.card := by
  have hd : Disjoint A (A.image fun a => a ^^^ x) := by
    refine Finset.disjoint_left.mpr (fun z hz hz' => ?_)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz'
    apply hx
    have h := hA a ha (a ^^^ x) hz
    rwa [← xor_assoc_sixteen, Fin.xor_self, Fin.xor_comm, Fin.xor_zero] at h
  rw [fourFourXorAdjoin, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (xor_translate_injective x)]
  omega

private theorem exists_least_outside {A H : Finset (Fin 16)} (hsub : A ⊆ H) (hne : A ≠ H) :
    ∃ x ∈ H, x ∉ A ∧ ∀ z ∈ H, z ∉ A → x ≤ z := by
  have h : (H \ A).Nonempty := Finset.sdiff_nonempty.mpr fun hs =>
    hne (Finset.Subset.antisymm hsub hs)
  have hm := Finset.mem_sdiff.mp ((H \ A).min'_mem h)
  exact ⟨(H \ A).min' h, hm.1, hm.2,
    fun z hz hz' => (H \ A).min'_le z (Finset.mem_sdiff.mpr ⟨hz, hz'⟩)⟩

/-- A nonzero XOR-closed subset containing zero is spanned by a listed row. -/
theorem exists_fourFourActionRow (H : Finset (Fin 16)) (h0 : 0 ∈ H)
    (hc : ∀ a ∈ H, ∀ b ∈ H, a ^^^ b ∈ H) (hne : H ≠ {0}) :
    ∃ j : Fin 66, fourFourActionRowSpan j = H := by
  have hbase : ({0} : Finset (Fin 16)) ⊆ H := Finset.singleton_subset_iff.mpr h0
  have hbaseClosed : XorClosed ({0} : Finset (Fin 16)) := by
    intro a ha b hb
    simp_all
  obtain ⟨x, hx, hx0, hxmin⟩ := exists_least_outside hbase hne.symm
  have hx' : x ≠ 0 := by simpa only [Finset.mem_singleton] using hx0
  have h1 : oneSpan x ⊆ H := xorAdjoin_subset hbase hc hx
  by_cases he1 : oneSpan x = H
  · exact ⟨locate (oneSpan x), (oneSpan_row x hx').trans he1⟩
  obtain ⟨y, hy, hy1, hymin⟩ := exists_least_outside h1 he1
  have h01 : ({0} : Finset (Fin 16)) ⊆ oneSpan x := Finset.subset_union_left
  have hx1 : x ∈ oneSpan x := xorAdjoin_contains (Finset.mem_singleton_self _) x
  have hxy : x < y := lt_of_le_of_ne (hxmin y hy (fun hh => hy1 (h01 hh)))
    (fun hh => hy1 (hh ▸ hx1))
  have h2 : twoSpan x y ⊆ H := xorAdjoin_subset h1 hc hy
  by_cases he2 : twoSpan x y = H
  · exact ⟨locate (twoSpan x y), (twoSpan_row x y hx' hxy).trans he2⟩
  obtain ⟨z, hz, hz2, _⟩ := exists_least_outside h2 he2
  have h12 : oneSpan x ⊆ twoSpan x y := Finset.subset_union_left
  have hy2 : y ∈ twoSpan x y := xorAdjoin_contains (h01 (Finset.mem_singleton_self _)) y
  have hyz : y < z := lt_of_le_of_ne (hymin z hz (fun hh => hz2 (h12 hh)))
    (fun hh => hz2 (hh ▸ hy2))
  have h3 : threeSpan x y z ⊆ H := xorAdjoin_subset h2 hc hz
  by_cases he3 : threeSpan x y z = H
  · exact ⟨locate (threeSpan x y z), (threeSpan_row x y z hx' hxy hyz hz2).trans he3⟩
  obtain ⟨w, hw, hw3, _⟩ := exists_least_outside h3 he3
  have hc1 : XorClosed (oneSpan x) := xorAdjoin_closed hbaseClosed x
  have hc2 : XorClosed (twoSpan x y) := xorAdjoin_closed hc1 y
  have hc3 : XorClosed (threeSpan x y z) := xorAdjoin_closed hc2 z
  have hcard1 : (oneSpan x).card = 2 := by
    rw [oneSpan, xorAdjoin_card hbaseClosed hx0, Finset.card_singleton]
  have hcard2 : (twoSpan x y).card = 4 := by
    rw [twoSpan, xorAdjoin_card hc1 hy1, hcard1]
  have hcard3 : (threeSpan x y z).card = 8 := by
    rw [threeSpan, xorAdjoin_card hc2 hz2, hcard2]
  have hcard4 : (fourFourXorAdjoin (threeSpan x y z) w).card = 16 := by
    rw [xorAdjoin_card hc3 hw3, hcard3]
  have h4 : fourFourXorAdjoin (threeSpan x y z) w ⊆ H := xorAdjoin_subset h3 hc hw
  have hfull : fourFourXorAdjoin (threeSpan x y z) w = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin, hcard4]
  refine ⟨65, fullSpan_row.trans (Finset.Subset.antisymm ?_ (Finset.subset_univ _))⟩
  exact hfull ▸ h4

end Erdos1160

/-- info: 'Erdos1160.exists_fourFourActionRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_fourFourActionRow
