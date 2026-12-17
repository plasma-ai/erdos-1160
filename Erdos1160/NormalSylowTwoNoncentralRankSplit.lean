module

public import Erdos1160.NormalSylowTwoKernelCount
public import Mathlib.GroupTheory.Frattini

/-!
# Splitting the top rank in a normal Sylow two family
-/

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

/-- Split the noncentral Frattini family at its largest allowed generator rank. -/
theorem normal_sylow_two_noncentral_frattini_rank_split (n d : ℕ) :
    gWith (HasNormalSylowTwoKernel (fun P =>
      2 ≤ Group.rank P ∧ Group.rank P ≤ d ∧ ¬ frattini P ≤ center P)) n ≤
      gWith (HasNormalSylowTwoKernel (fun P =>
        Group.rank P = d ∧ ¬ frattini P ≤ center P)) n +
      gWith (HasNormalSylowTwoKernel (fun P =>
        2 ≤ Group.rank P ∧ Group.rank P ≤ d - 1 ∧ ¬ frattini P ≤ center P)) n := by
  let A := HasNormalSylowTwoKernel (fun P => Group.rank P = d ∧ ¬ frattini P ≤ center P)
  let B := HasNormalSylowTwoKernel (fun P =>
    2 ≤ Group.rank P ∧ Group.rank P ≤ d - 1 ∧ ¬ frattini P ≤ center P)
  have hcover : classesWith (HasNormalSylowTwoKernel (fun P =>
      2 ≤ Group.rank P ∧ Group.rank P ≤ d ∧ ¬ frattini P ≤ center P)) n ⊆
        classesWith A n ∪ classesWith B n := by
    rintro _ ⟨G, ⟨hG, P, hnormal, hlo, hhi, hnoncentral⟩, rfl⟩
    change Group.rank P ≤ d at hhi
    by_cases htop : Group.rank P = d
    · exact Or.inl ⟨G, ⟨hG, P, hnormal, htop, hnoncentral⟩, rfl⟩
    · have hbelow : Group.rank P ≤ d - 1 := by omega
      exact Or.inr ⟨G, ⟨hG, P, hnormal, hlo, hbelow, hnoncentral⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover
    ((classesWith_finite A n).union (classesWith_finite B n))).trans (Set.ncard_union_le _ _)

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_noncentral_frattini_rank_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_noncentral_frattini_rank_split
