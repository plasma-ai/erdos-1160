module

public import Erdos1160.PairedPrimeDegreeGraph

@[expose] public section

open Finset

namespace Erdos1160.PairedPrime

/-- If every edge has the same pair of endpoint degrees, the incoming multiplicity
per terminal character divides the total number of inverse pairs. -/
theorem DegreeGraph.terminal_fiber_dvd {n p k : ℕ} {α : Type*} (g : DegreeGraph n p k α)
    {s f : ℕ} (hexclude : ∀ a, IsDegreeEdgeStart n a → a ≠ s →
      (∀ b, IsDegreeEdgeStart n b → b + 1 ≠ a) ∧
       ∀ v : ℕ, 0 < v → v ≤ k → ¬ (p : ℤ) ∣ (a : ℤ) + 2 * v)
    (hforce : ∀ v : ℕ, 0 < v → v ≤ k → (p : ℤ) ∣ ((s : ℤ) + 1) - 2 * v → v = f) :
    f ∣ k := by
  classical
  have hpairs (i : Fin k) : IsDegreeEdgeStart n (g.degree (g.left i)) :=
    ⟨g.min_degree _,g.degree_dvd _,by rw [← g.step i]; exact g.degree_dvd _⟩
  have hsource (i : Fin k) : g.degree (g.left i) = s := by
    by_contra hh
    obtain ⟨hno,hmod⟩ := hexclude _ (hpairs i) hh
    let out := univ.filter fun j : Fin k => g.left j = g.left i
    have hpos : 0 < out.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have hle : out.card ≤ k := by simpa [out] using (card_le_card (filter_subset (fun j : Fin k => g.left j = g.left i) univ))
    have hnone (j : Fin k) : g.right j ≠ g.left i := fun hj =>
      hno _ (hpairs j) ((g.step j).symm.trans (congrArg g.degree hj))
    apply hmod _ hpos hle
    simpa [out,hnone] using g.congruence (g.left i)
  let indeg (x : α) := (univ.filter (fun i : Fin k => g.right i = x)).card
  have hfiber (i : Fin k) : indeg (g.right i) = f := by
    have hpos : 0 < indeg (g.right i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have hle : indeg (g.right i) ≤ k := by
      simpa [indeg] using (card_le_card (filter_subset (fun j : Fin k => g.right j = g.right i) univ))
    have hnone (j : Fin k) : g.left j ≠ g.right i := by
      intro h
      have he := g.step i
      rw [← h,hsource j,hsource i] at he
      omega
    have h := g.congruence (g.right i)
    rw [g.step i,hsource i] at h
    apply hforce _ hpos hle
    simpa [hnone,indeg,sub_eq_add_neg] using h
  have htotal : k = (univ.image g.right).card * f := calc
    k = (univ : Finset (Fin k)).card := by simp
    _ = ∑ x ∈ univ.image g.right, indeg x := card_eq_sum_card_image g.right univ
    _ = ∑ _ ∈ univ.image g.right, f := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hfiber i
    _ = _ := by simp
  exact ⟨(univ.image g.right).card,htotal.trans (Nat.mul_comm ..)⟩

end Erdos1160.PairedPrime
