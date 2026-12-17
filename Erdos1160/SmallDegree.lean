module

public import Erdos1160.DegreeSupport
public import Erdos1160.EndomorphismDegrees

/-!
# Small degrees forced by the self-centralizing Sylow subgroup

The trace equations can force a small degree yet exclude all decompositions
of the endomorphism representation of that degree.
-/

@[expose] public section

open Finset

namespace Erdos1160.CharacterRows

variable {G : Type} [Group G] [Fintype G] {p a t k n d u v : ℕ}

theorem degree_one : (Irr.one : Irr G).degreeNat = 1 := by
  have h : ((Irr.one : Irr G).degreeNat : ℂ) = 1 := by
    rw [← Irr.degreeNat_spec]
    exact Irr.one_apply _
  exact_mod_cast h

theorem degree_sum (hG : Nat.card G = n) : ∑ z : Irr G, z.degreeNat ^ 2 = n := by
  rw [← hG]
  have hsum := Irr.sum_sq_degree (G := G)
  simp only [Irr.degreeNat_spec] at hsum
  exact_mod_cast hsum

theorem degree_split (χ : Irr G) (hχ : χ.degreeNat = d)
    (hd : ∀ z : Irr G, z ≠ Irr.one → z.degreeNat < d ^ 2 → u ∣ z.degreeNat ∨ v ∣ z.degreeNat) :
    ∃ x y : ℕ, d ^ 2 = 1 + u * x + v * y := by
  classical
  obtain ⟨m, hm, hsum⟩ := endomorphism_degrees χ
  let S := (univ : Finset (Irr G)).erase Irr.one
  have ht : 1 + ∑ z ∈ S, m z * z.degreeNat = d ^ 2 := by
    rw [hχ, ← add_sum_erase _ _ (mem_univ Irr.one), hm, degree_one, one_mul] at hsum
    exact hsum
  have h : ∃ x y : ℕ, ∑ z ∈ S, m z * z.degreeNat = u * x + v * y := by
    refine sum_induction _ (fun b => ∃ x y, b = u * x + v * y) ?_ ⟨0, 0, by simp⟩ ?_
    · rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
      exact ⟨x + x', y + y', by ring⟩
    intro z hz
    by_cases hzero : m z = 0
    · exact ⟨0, 0, by simp [hzero]⟩
    have hle := single_le_sum (fun i _ => Nat.zero_le (m i * Irr.degreeNat i)) hz
    have hz' := Nat.le_mul_of_pos_left z.degreeNat (Nat.pos_of_ne_zero hzero)
    rcases hd z (mem_erase.mp hz).1 (by omega) with h | h
    · obtain ⟨x, hx⟩ := dvd_mul_of_dvd_right h (m z)
      exact ⟨x, 0, by simp [hx]⟩
    · obtain ⟨y, hy⟩ := dvd_mul_of_dvd_right h (m z)
      exact ⟨0, y, by simp [hy]⟩
  obtain ⟨x, y, h⟩ := h
  exact ⟨x, y, by omega⟩

variable [IsSimpleGroup G]

theorem degree_mem (hG : Nat.card G = n) (h₂ : 2 ∣ n) (hns : ¬ Group.IsSolvable G)
    (z : Irr G) (hz : z ≠ Irr.one) : z.degreeNat ∈ degreeTable n := by
  rw [← hG] at h₂ ⊢
  exact mem_degreeTable Nat.card_pos.ne' (degree_bounds hns h₂ z hz)

def forbidsSmall (n p t k d u v : ℕ) : Prop :=
  containsDegree ((degreeTable n).erase d) n p t k ((degreeTable n).erase d) = false ∧
    containsDegree (degreeTable n) n p t k
      ((degreeTable n).filter fun b => b < d ^ 2 ∧ ¬ u ∣ b ∧ ¬ v ∣ b) = false

instance (n p t k d u v : ℕ) : Decidable (forbidsSmall n p t k d u v) := by
  unfold forbidsSmall
  infer_instance

theorem small_degree_obstruction [Fact p.Prime]
    (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G)
    (hn : 2 < n) (h₂ : 2 ∣ n) (he : n = p * a) (hna : ¬ p ∣ a)
    (htest : ForcesSelf n p a t) (ht : 0 < t) (hk : k * t = p - 1) (hk' : 0 < k)
    (hdiv : u ∣ p ∨ d ^ 2 ≤ p) (hcheck : forbidsSmall n p t k d u v)
    (himpossible : ∀ x y : ℕ, d ^ 2 ≠ 1 + u * x + v * y) : False := by
  classical
  have rows := complete_rows hn h₂ he hna hG hns htest
  have search {A B : Finset ℕ} := @CompleteRows.containsDegree (Irr G) _ _ Irr.degreeNat
    Irr.one A B n p t k rows ht hk hk' (degree_sum hG) degree_one
  have hd := degree_mem hG h₂ hns
  obtain ⟨χ, hχ⟩ : ∃ χ : Irr G, χ.degreeNat = d := by
    by_contra! h
    have hA (z : Irr G) (hz : z ≠ Irr.one) := mem_erase.mpr ⟨h z, hd z hz⟩
    exact Bool.false_ne_true (hcheck.1.symm.trans (search hA (.inl (Subset.refl _))))
  suffices hs : ∀ z : Irr G, z ≠ Irr.one → z.degreeNat < d ^ 2 →
      u ∣ z.degreeNat ∨ v ∣ z.degreeNat by
    obtain ⟨x, y, heq⟩ := degree_split χ hχ hs
    exact himpossible x y heq
  intro z hz hlt
  by_contra! hb
  have hp : ¬ p ∣ z.degreeNat := by
    intro h
    rcases hdiv with hdiv | hdiv
    · exact hb.1 (hdiv.trans h)
    · exact (not_le.mpr hlt) (hdiv.trans (Nat.le_of_dvd (Irr.degreeNat_pos _) h))
  exact Bool.false_ne_true (hcheck.2.symm.trans (search hd
    (.inr ⟨z, hz, hp, mem_filter.mpr ⟨hd z hz, hlt, hb⟩⟩)))

end Erdos1160.CharacterRows
