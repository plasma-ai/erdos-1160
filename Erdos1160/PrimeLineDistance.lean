module

public import Erdos1160.PrimeSquareLineMultiplicity
import all Erdos1160.Order7200LineFlags
import all Erdos1160.PrimeSquareLineMultiplicity

/-!
# Counting conjugate subgroups at distance two

Join two conjugates of a subgroup of order `p` when a Sylow subgroup
contains both. Neighbors of a fixed vertex lead to disjoint sets of
vertices at distance two. Otherwise two noncommuting elements of order
`p` have two distinct common centralizing subgroups of order `p`.
-/

@[expose] public section

open MulAction Subgroup Finset
open scoped Pointwise
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.PrimeSquareLineGraph

attribute [local instance] subgroupConj

/-- Two noncommuting elements of order `p` have at most one common centralizing
subgroup of order `p`. -/
def UniqueCommon (G : Type) [Group G] (p : ℕ) : Prop :=
  ∀ x z : G, orderOf x = p → orderOf z = p → ¬ Commute x z →
    ∀ U V : Subgroup G, Nat.card U = p → Nat.card V = p →
      U ≤ centralizer ({x, z} : Set G) → V ≤ centralizer ({x, z} : Set G) → U = V

variable {p : ℕ} [Fact p.Prime]

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem common_line_of_unique (hcommon : UniqueCommon G p)
    (X Z U V : Subgroup G) (hx : Nat.card X = p) (hz : Nat.card Z = p)
    (hu : Nat.card U = p) (hv : Nat.card V = p) (hn : ¬ X ≤ centralizer (Z : Set G))
    (hxu : X ≤ centralizer (U : Set G)) (hzu : Z ≤ centralizer (U : Set G))
    (hxv : X ≤ centralizer (V : Set G)) (hzv : Z ≤ centralizer (V : Set G)) : U = V := by
  obtain ⟨x, hx', h⟩ := Set.not_subset.mp hn
  change x ∉ centralizer (Z : Set G) at h
  rw [mem_centralizer_iff] at h
  push Not at h
  obtain ⟨z, hz', hne⟩ := h
  have ho : orderOf x = p := by
    apply ((Nat.dvd_prime (Fact.out : p.Prime)).mp
      ((X.orderOf_dvd_natCard hx').trans hx.dvd)).resolve_left
    intro he
    apply hne
    rw [orderOf_eq_one_iff.mp he, one_mul, mul_one]
  have ho' : orderOf z = p := by
    apply ((Nat.dvd_prime (Fact.out : p.Prime)).mp
      ((Z.orderOf_dvd_natCard hz').trans hz.dvd)).resolve_left
    intro he
    apply hne
    rw [orderOf_eq_one_iff.mp he, one_mul, mul_one]
  have hle (W : Subgroup G) (hxw : X ≤ centralizer (W : Set G))
      (hzw : Z ≤ centralizer (W : Set G)) : W ≤ centralizer ({x, z} : Set G) := by
    intro w hw
    apply mem_centralizer_iff.mpr
    rintro a (rfl | ha)
    · exact (mem_centralizer_iff.mp (hxw hx') w hw).symm
    · rw [Set.mem_singleton_iff] at ha
      rw [ha]
      exact (mem_centralizer_iff.mp (hzw hz') w hw).symm
  exact hcommon x z ho ho' (fun h => hne h.eq.symm)
    U V hu hv (hle U hxu hzu) (hle V hxv hzv)

set_option maxHeartbeats 3000000 in
theorem distance_two_of_unique {L : Subgroup G}
    (hcommon : UniqueCommon G p)
    (hG : ∀ Q : Sylow p G, Nat.card Q = p ^ 2) (hL : Nat.card L = p)
    (P : Sylow p G) (hLP : L ≤ P.toSubgroup) {d r k : ℕ}
    (hd : Nat.card (Lines L) = d) (hr : Nat.card (Sylow p (normalizer (L : Set G))) = r)
    (hflags : d * r = Nat.card (Sylow p G) * k) :
    r * (k - 1) * (r * (k - 1) + 1 - k) + (r * (k - 1) + 1) ≤ d := by
  classical
  let := Fintype.ofFinite (Lines L)
  let := Fintype.ofFinite (Sylow p G)
  let col (Q : Sylow p G) := univ.filter fun x : Lines L => lineMem L x Q
  let row (x : Lines L) := univ.filter fun Q : Sylow p G => lineMem L x Q
  let adj (x : Lines L) := univ.filter fun y : Lines L =>
    ∃ Q : Sylow p G, lineMem L x Q ∧ lineMem L y Q
  have hrow (x : Lines L) : (row x).card = r := by
    simpa [row, Nat.card_eq_fintype_card, Fintype.card_subtype] using row_card P hLP hG hr x
  have hcol' (Q : Sylow p G) : (col Q).card = (col P).card := by
    obtain ⟨g, hg⟩ := exists_smul_eq G Q P
    let e := (MulAction.toPerm g : Equiv.Perm (Lines L)).subtypeEquiv
      (p := fun x => lineMem L x Q) (q := fun x => lineMem L x P)
      (fun x => hg ▸ (lineMem_smul g x Q).symm)
    simpa [col, Fintype.card_subtype] using Fintype.card_congr e
  have hcol (Q : Sylow p G) : (col Q).card = k := by
    rw [hcol']
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Sylow p G))
    rw [← hflags]
    calc
      _ = ∑ R : Sylow p G, (col R).card := by
        simp [hcol', Nat.card_eq_fintype_card]
      _ = ∑ x : Lines L, (row x).card := by
        simp only [row, col, Finset.card_filter]
        exact Finset.sum_comm
      _ = _ := by
        simp only [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [← Nat.card_eq_fintype_card, hd]
  have hself (x : Lines L) : x ∈ adj x := by
    obtain ⟨Q, hQ⟩ := Finset.card_pos.mp (show 0 < (row x).card by
      rw [hrow, ← hr]
      exact Nat.card_pos)
    exact mem_filter.mpr ⟨mem_univ _, Q, (mem_filter.mp hQ).2, (mem_filter.mp hQ).2⟩
  have hnear (x y : Lines L) (h : y ∈ adj x) : x.val ≤ centralizer (y.val : Set G) := by
    obtain ⟨Q, hx, hy⟩ := (mem_filter.mp h).2
    let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (hG Q)
    exact (show x.val ≤ Q.toSubgroup from hx).trans
      (le_centralizer_iff.mp ((show y.val ≤ Q.toSubgroup from hy).trans Q.le_centralizer))
  have hdegree (x : Lines L) : r * (k - 1) + 1 ≤ (adj x).card := by
    let s (Q : Sylow p G) := (col Q).erase x
    have hdis : (row x : Set _).PairwiseDisjoint s := by
      intro Q hQ R hR hne
      apply Finset.disjoint_left.mpr
      intro y hy hz
      obtain ⟨hne', hyQ⟩ := mem_erase.mp hy
      obtain ⟨_, hyR⟩ := mem_erase.mp hz
      apply hne
      apply Sylow.ext
      exact (span_line_pair hG hL y x hne' Q (mem_filter.mp hyQ).2
        (mem_filter.mp hQ).2).symm.trans
        (span_line_pair hG hL y x hne' R (mem_filter.mp hyR).2 (mem_filter.mp hR).2)
    have hsub : (row x).biUnion s ⊆ (adj x).erase x := by
      intro y hy
      obtain ⟨Q, hQ, hy⟩ := mem_biUnion.mp hy
      obtain ⟨hne, hyQ⟩ := mem_erase.mp hy
      exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, Q,
        (mem_filter.mp hQ).2, (mem_filter.mp hyQ).2⟩⟩
    have hs : ∀ Q ∈ row x, (s Q).card = k - 1 := by
      intro Q hQ
      have hx : x ∈ col Q := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hQ).2⟩
      exact (card_erase_of_mem hx).trans (congrArg (· - 1) (hcol Q))
    have h := card_le_card hsub
    rw [card_biUnion hdis, sum_congr rfl hs, sum_const, smul_eq_mul, hrow,
      card_erase_of_mem (hself x)] at h
    have := Finset.card_pos.mpr ⟨x, hself x⟩
    omega
  let x : Lines L := ⟨L, mem_orbit_self L⟩
  let Y := (adj x).erase x
  let s (y : Lines L) := (adj y).filter fun z => ¬ x.val ≤ centralizer (z.val : Set G)
  have hdis : (Y : Set _).PairwiseDisjoint s := by
    intro y hy w hw hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hyz, hn⟩ := mem_filter.mp hz
    apply hne
    apply Subtype.ext
    exact common_line_of_unique hcommon _ _ _ _ (card_line hL x) (card_line hL z)
      (card_line hL y) (card_line hL w) hn (hnear x y (mem_erase.mp hy).2)
      (le_centralizer_iff.mp (hnear y z hyz)) (hnear x w (mem_erase.mp hw).2)
      (le_centralizer_iff.mp (hnear w z (mem_filter.mp hz').1))
  have hlower (y : Lines L) (hy : y ∈ Y) : r * (k - 1) + 1 - k ≤ (s y).card := by
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    obtain ⟨Q, hxQ, hyQ⟩ := (mem_filter.mp hy).2
    have hsub : adj y \ col Q ⊆ s y := by
      intro z hz
      obtain ⟨hyz, hn⟩ := mem_sdiff.mp hz
      refine mem_filter.mpr ⟨hyz, fun hxz => hn (mem_filter.mpr ⟨mem_univ _, ?_⟩)⟩
      apply (lineMem_iff_normalizes hG hL z Q).mpr
      rw [← span_line_pair hG hL y x hne Q hyQ hxQ]
      exact (sup_le (hnear y z hyz) hxz).trans (centralizer_le_normalizer _)
    have hi := Finset.card_le_card (inter_subset_right (s₁ := adj y) (s₂ := col Q))
    have he := card_sdiff_add_card_inter (adj y) (col Q)
    rw [hcol] at hi
    have hd' := hdegree y
    exact le_trans (by omega) (card_le_card hsub)
  have hall := sum_le_sum hlower
  rw [← card_biUnion hdis, sum_const, smul_eq_mul] at hall
  have hsub : Y.biUnion s ⊆ univ \ adj x := by
    intro z hz
    obtain ⟨y, _, hy⟩ := mem_biUnion.mp hz
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_filter.mp hy).2 (hnear x z h)⟩
  have hb := hall.trans (card_le_card hsub)
  have he := hdegree x
  have hY : r * (k - 1) ≤ Y.card := by
    dsimp only [Y]
    rw [card_erase_of_mem (hself x)]
    omega
  have hh := (Nat.mul_le_mul_right (r * (k - 1) + 1 - k) hY).trans hb
  rw [card_sdiff_of_subset (subset_univ _), card_univ, ← Nat.card_eq_fintype_card, hd] at hh
  have hu := (Finset.card_le_univ (adj x)).trans_eq (Nat.card_eq_fintype_card.symm.trans hd)
  omega

end Erdos1160.PrimeSquareLineGraph
