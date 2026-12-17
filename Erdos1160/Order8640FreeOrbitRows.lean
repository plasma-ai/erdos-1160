module

public import Erdos1160.Order8640OrbitRows40

@[expose] public section

open Subgroup Erdos1160.WeightedCosets
namespace Erdos1160.Order8640.Rows40

variable (A : Type) [Group A] [Finite A]

abbrev FreeMark (j : ℕ) := Mark A (5*(j+1)-1)

noncomputable def freeRow (z : (j : ℕ) × FreeMark A j) := row A ⟨5*(z.1+1)-1,z.2⟩

def freeWidth (j : ℕ) := width (5*(j+1)-1)

theorem free_covers (hA : Nat.card A = 40) (K : Subgroup A) (h5 : ¬ 5 ∣ Nat.card K) :
    ∃ (i : (j : ℕ) × FreeMark A j) (g : A),
      freeRow A i = K.map (MulAut.conj g).toMonoidHom ∧ K.index = 5*(i.1+1) := by
  obtain ⟨⟨j,u⟩,g,hrow,hidx⟩ := covers A hA K
  change K.index = j+1 at hidx
  have hi := K.index_eq_card_div
  rw [hA] at hi
  have ht : ∀ k ∈ (40 : ℕ).divisors, ¬ 5 ∣ k → 5 ∣ 40/k := by decide
  have hd := ht _ (Nat.mem_divisors.mpr ⟨hA ▸ K.card_subgroup_dvd_card,by decide⟩) h5
  have hr : j+1 = 5*((j+1)/5-1+1) := by omega
  let i := (j+1)/5-1
  have he : 5*(i+1)-1 = j := by dsimp [i]; omega
  refine ⟨⟨i,cast (congrArg (Mark A) he.symm) u⟩,g,?_,hidx.trans hr⟩
  change row A ⟨5*(i+1)-1,_⟩ = _
  have hs : (⟨5*(i+1)-1,cast (congrArg (Mark A) he.symm) u⟩ : (j : ℕ) × Mark A j) = ⟨j,u⟩ :=
    Sigma.ext he (by simp)
  rw [hs]; exact hrow

end Erdos1160.Order8640.Rows40
