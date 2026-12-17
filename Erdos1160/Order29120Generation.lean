module

public import Erdos1160.Order29120Action

/-!
# Generating a group of order 29120 in its action on 65 points

The Sylow subgroup and the element of order seven generate a point
stabilizer. Adjoining any element moving that point gives the full
group, since the Sylow subgroup acts transitively on the other points.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.Order29120

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

theorem generated (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G)
    {P : Sylow 2 G} {a j : G} (ha : orderOf a = 7) (hp : a • P = P) (hj : j • P ≠ P)
    (K : Subgroup G) (hs : P.toSubgroup ≤ K) (ha' : a ∈ K) (hj' : j ∈ K) : ∀ g : G, g ∈ K := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let B := normalizer (P : Set G)
  have hB : Nat.card B = 448 := by
    have hm := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, two_count hG hns, hG] at hm
    dsimp only [B]
    omega
  have hb : B ≤ K := by
    have hle : P.toSubgroup ≤ B ⊓ K := le_inf le_normalizer hs
    have hd := card_dvd_of_le hle
    rw [two_card hG] at hd
    have he := (B ⊓ K).orderOf_dvd_natCard (show a ∈ B ⊓ K from
      ⟨Sylow.smul_eq_iff_mem_normalizer.mp hp, ha'⟩)
    rw [ha] at he
    have h := (show Nat.Coprime 64 7 by decide).mul_dvd_of_dvd_of_dvd hd he
    have heq : B ⊓ K = B := eq_of_le_of_card_ge inf_le_left
      (hB ▸ Nat.le_of_dvd Nat.card_pos h)
    exact inf_eq_left.mp heq
  obtain ⟨f, h0, hf⟩ := coordinates hG hns hj (MulEquiv.refl P)
  intro g
  obtain ⟨u, hu, he⟩ : ∃ u ∈ K, u • P = g • P := by
    obtain ⟨_ | x, hx⟩ := f.surjective (g • P)
    · exact ⟨1, K.one_mem, (one_smul G P).trans (h0.symm.trans hx)⟩
    · exact ⟨(x : G) * j, K.mul_mem (hs x.property) hj', by
        rw [mul_smul]
        exact (hf x).symm.trans hx⟩
  have hm : u⁻¹ * g ∈ B := Sylow.smul_eq_iff_mem_normalizer.mp (by
    rw [mul_smul, ← he, inv_smul_smul])
  simpa only [mul_inv_cancel_left] using K.mul_mem hu (hb hm)

end Erdos1160.Order29120
