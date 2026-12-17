module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

@[expose] public section

open Finset

namespace Erdos1160

/-- In a six-regular triangle-free graph, suppose automorphisms fixing a
vertex and its neighbors pointwise act transitively on the other five
neighbors of each neighbor. Below 36 vertices the six neighbors of each
vertex then have identical neighborhoods. -/
theorem six_dvd_card_of_small_local_orbits {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → Finset X) (hc : ∀ x, (N x).card = 6)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (htri : ∀ x y, y ∈ N x → Disjoint (N x) (N y))
    (hlocal : ∀ x y, y ∈ N x → ∀ a ∈ (N y).erase x, ∀ b ∈ (N y).erase x,
      ∃ e : Equiv.Perm X, e a = b ∧ e x = x ∧ (∀ z ∈ N x, e z = z) ∧
        ∀ u v, u ∈ N v ↔ e u ∈ N (e v))
    (hsmall : Fintype.card X < 36) : 6 ∣ Fintype.card X := by
  classical
  have twins (x : X) : ∀ y ∈ N x, ∀ z ∈ N x, N y = N z := by
    let tail (y : X) := (N y).erase x
    have htail (y : X) (hy : y ∈ N x) : (tail y).card = 5 := by
      rw [Finset.card_erase_of_mem ((hs _ _).mpr hy),hc]
    have hover : ∃ y ∈ N x, ∃ z ∈ N x, y ≠ z ∧ ∃ a ∈ tail y, a ∈ tail z := by
      by_contra! h
      have hdis : (N x : Set X).PairwiseDisjoint tail := by
        intro y hy z hz hne
        apply Finset.disjoint_left.mpr
        intro a ha hb
        exact h y hy z hz hne a ha hb
      let U := (N x).biUnion tail
      have hU : U.card = 30 := by
        dsimp [U]
        rw [Finset.card_biUnion hdis,Finset.sum_congr rfl htail,Finset.sum_const,smul_eq_mul,hc]
      have hd : Disjoint (N x) U := by
        apply Finset.disjoint_left.mpr
        intro z hz hu
        obtain ⟨y,hy,hz'⟩ := Finset.mem_biUnion.mp hu
        exact Finset.disjoint_left.mp (htri x y hy) hz (Finset.mem_of_mem_erase hz')
      have hcard := Finset.card_le_univ (N x ∪ U)
      rw [Finset.card_union_of_disjoint hd,hU,hc] at hcard
      omega
    obtain ⟨y,hy,z,hz,hne,a,hay,haz⟩ := hover
    have hsubset (v w : X) (hv : v ∈ N x) (hw : w ∈ N x) (ha : a ∈ tail v) (ha' : a ∈ tail w) :
        N v ⊆ N w := by
      intro b hb
      by_cases he : b = x
      · exact he ▸ (hs _ _).mpr hw
      obtain ⟨e,heq,_,hfix,hm⟩ := hlocal x v hv a ha b (Finset.mem_erase.mpr ⟨he,hb⟩)
      simpa only [heq,hfix w hw] using (hm a w).mp (Finset.mem_of_mem_erase ha')
    have heq := Finset.Subset.antisymm (hsubset y z hy hz hay haz) (hsubset z y hz hy haz hay)
    have hall (w : X) (hw : w ∈ N x) : N w = N y := by
      by_cases he : w = y
      · rw [he]
      obtain ⟨e,hzw,hyy,_,hm⟩ := hlocal y x ((hs _ _).mpr hy) z (Finset.mem_erase.mpr ⟨hne.symm,hz⟩)
        w (Finset.mem_erase.mpr ⟨he,hw⟩)
      ext b
      obtain ⟨c,rfl⟩ := e.surjective b
      rw [← hzw,← (hm c z),← hyy,← (hm c y),heq]
    exact fun y hy z hz => (hall _ hy).trans (hall _ hz).symm
  have hf (y : X) : (Finset.univ.filter fun z => N z = N y).card = 6 := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [hc]; decide : 0 < (N y).card)
    have hy := (hs x y).mp hx
    have he : (Finset.univ.filter fun z => N z = N y) = N x := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun hz => (hs x z).mp (hz ▸ hx),fun hz => twins x z hz y hy⟩
    rw [he,hc]
  have hsum := Finset.card_eq_sum_card_image N (Finset.univ : Finset X)
  rw [Finset.card_univ] at hsum
  rw [hsum]
  apply Finset.dvd_sum
  intro s hs
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hs
  rw [hf]

end Erdos1160
