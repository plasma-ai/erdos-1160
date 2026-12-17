module

public import Erdos1160.BoundedOrbitCodes

/-! # The labelled-action recurrence for subgroups of index 1, 3, 9 and 27 -/

@[expose] public section

open Equiv Subgroup Finset

namespace Erdos1160.Order25920

def orbitTerm (B : ℕ → ℕ) (n d : ℕ) : ℕ :=
  if d ≤ n then (n-1).descFactorial (d-1) * B (n-d) else 0

private theorem bounded_empty_points (P X : Type) [Group P] [Finite X] {k : ℕ} (hn : Nat.card X = 0) :
    Nat.card (BoundedAction P X k) ≤ 1 := by
  let : IsEmpty X := Finite.card_eq_zero_iff.mp hn
  have hs : Subsingleton (BoundedAction P X k) := ⟨fun a b =>
    Subtype.ext (MonoidHom.ext fun _ => Equiv.ext fun x => isEmptyElim x)⟩
  exact Finite.card_le_one_iff_subsingleton.mpr hs

private theorem bounded_zero_orbits (P X : Type) [Group P] [Finite X] (hn : 0 < Nat.card X) :
    Nat.card (BoundedAction P X 0) = 0 := by
  refine @Nat.card_of_isEmpty _ ⟨?_⟩
  rintro ⟨a,S,hS,hit⟩
  obtain ⟨v⟩ := (Nat.card_pos_iff.mp hn).1
  obtain ⟨_,hy,_⟩ := hit v
  exact (Nat.not_lt_of_ge hS) ((Set.ncard_pos (Set.toFinite _)).mpr ⟨_,hy⟩)

/-- A recurrence certificate supplies the number of representations on n
labelled points whose orbits admit k representatives. -/
theorem card_bounded_action_le (P : Type) [Group P] [Finite P] (hp : Nat.card P = 81)
    (m₃ m₉ m₂₇ kmax : ℕ) (B : ℕ → ℕ → ℕ)
    (h₃ : Nat.card {H : Subgroup P // H.index = 3} ≤ m₃)
    (h₉ : Nat.card {H : Subgroup P // H.index = 9} ≤ m₉)
    (h₂₇ : Nat.card {H : Subgroup P // H.index = 27} ≤ m₂₇)
    (base : ∀ k ≤ kmax, 1 ≤ B k 0)
    (step : ∀ k < kmax, ∀ n ≤ 40, 0 < n →
      orbitTerm (B k) n 1 + m₃ * orbitTerm (B k) n 3 + m₉ * orbitTerm (B k) n 9 +
        m₂₇ * orbitTerm (B k) n 27 ≤ B (k+1) n)
    (k : ℕ) (hk : k ≤ kmax) (X : Type) [Finite X] (hX : Nat.card X ≤ 40) :
    Nat.card (BoundedAction P X k) ≤ B k (Nat.card X) := by
  classical
  let : Finite (Subgroup P) := Finite.of_injective (fun H : Subgroup P => (H : Set P)) SetLike.coe_injective
  induction k generalizing X with
  | zero =>
    by_cases hz : Nat.card X = 0
    · exact (bounded_empty_points P X hz).trans (hz ▸ base _ hk)
    · rw [bounded_zero_orbits P X (Nat.pos_of_ne_zero hz)]
      exact Nat.zero_le _
  | succ k ih =>
    by_cases hz : Nat.card X = 0
    · exact (bounded_empty_points P X hz).trans (hz ▸ base _ hk)
    let n := Nat.card X
    let x := Classical.choice (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hz)).1
    let I := {H : Subgroup P // H.index ≤ Nat.card X}
    let := Fintype.ofFinite I
    let D (i : I) := Σ f : PointedCosetEmbedding i.val x, BoundedAction P ((Set.range f.val)ᶜ : Set X) k
    let cost := orbitTerm (B k) n
    have hD (i : I) : Nat.card (D i) ≤ cost i.val.index := by
      let := Fintype.ofFinite (PointedCosetEmbedding i.val x)
      have hm (f : PointedCosetEmbedding i.val x) : Nat.card ((Set.range f.val)ᶜ : Set X) = n - i.val.index := by
        have sum := Set.ncard_compl_add_ncard (Set.range f.val)
        rw [Set.ncard_range_of_injective f.val.injective,← index_eq_card] at sum
        change (Set.range f.val)ᶜ.ncard = Nat.card X - i.val.index
        omega
      calc
        _ = ∑ f : PointedCosetEmbedding i.val x, Nat.card (BoundedAction P ((Set.range f.val)ᶜ : Set X) k) := Nat.card_sigma
        _ ≤ ∑ _f : PointedCosetEmbedding i.val x, B k (n - i.val.index) := by
          apply sum_le_sum
          intro f _
          rw [← hm f]
          exact ih (by omega) _ (by rw [hm f]; exact (Nat.sub_le _ _).trans hX)
        _ = Nat.card (PointedCosetEmbedding i.val x) * B k (n - i.val.index) := by simp [Nat.card_eq_fintype_card]
        _ ≤ _ := by
          change _ ≤ orbitTerm _ _ _
          rw [orbitTerm,ite_eq_left i.property]
          exact Nat.mul_le_mul_right _ (card_pointedCosetEmbedding_le i.val x)
    let F (d : ℕ) := Finset.univ.filter fun i : I => i.val.index = d
    have count (d : ℕ) : (F d).card ≤ Nat.card {H : Subgroup P // H.index = d} := by
      let f (i : F d) : {H : Subgroup P // H.index = d} := ⟨i.val.val,(mem_filter.mp i.property).2⟩
      exact (Nat.card_eq_finsetCard _).symm.le.trans (Nat.card_le_card_of_injective f
        (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : {H : Subgroup P // H.index = d} => z.val) h))))
    have h1 := (count 1).trans (Finite.card_le_one_iff_subsingleton.mpr
      ⟨fun a b => Subtype.ext ((index_eq_one.mp a.property).trans (index_eq_one.mp b.property).symm)⟩)
    have part (i : I) : i.val.index = 1 ∨ i.val.index = 3 ∨ i.val.index = 9 ∨ i.val.index = 27 := by
      have cert : ∀ d ∈ (81 : ℕ).divisors, d ≤ 40 → d = 1 ∨ d = 3 ∨ d = 9 ∨ d = 27 := by decide +kernel
      exact cert _ (Nat.mem_divisors.mpr ⟨hp ▸ i.val.index_dvd_card,by decide⟩) (i.property.trans hX)
    have split (i : I) : cost i.val.index = (if i.val.index = 1 then cost 1 else 0) +
        (if i.val.index = 3 then cost 3 else 0) + (if i.val.index = 9 then cost 9 else 0) +
        (if i.val.index = 27 then cost 27 else 0) := by
      rcases part i with h | h | h | h <;> simp [h]
    calc
      _ ≤ Nat.card (Σ i : I, D i) := card_boundedAction_le_orbit_codes x k
      _ = ∑ i : I, Nat.card (D i) := Nat.card_sigma
      _ ≤ ∑ i : I, cost i.val.index := sum_le_sum fun i _ => hD i
      _ = (F 1).card * cost 1 + (F 3).card * cost 3 + (F 9).card * cost 9 + (F 27).card * cost 27 := by
        simp_rw [split,Finset.sum_add_distrib,← Finset.sum_filter]
        simp [F]
      _ ≤ 1 * cost 1 + m₃ * cost 3 + m₉ * cost 9 + m₂₇ * cost 27 := by
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h1)
          (Nat.mul_le_mul_right _ ((count _).trans h₃))) (Nat.mul_le_mul_right _ ((count _).trans h₉)))
          (Nat.mul_le_mul_right _ ((count _).trans h₂₇))
      _ ≤ _ := by rw [one_mul]; exact step _ (by omega) _ hX (Nat.pos_of_ne_zero hz)

end Erdos1160.Order25920
