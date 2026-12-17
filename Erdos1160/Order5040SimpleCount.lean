module

public import Erdos1160.Order5040CharacterObstruction
public import Erdos1160.Order5040InverterCentralizer
public import Erdos1160.Order5040ThirtySixCount
import Erdos1160.IndexPrimeTwoGeneratorCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # A classification-free bound for the nonabelian simple groups of order 5040 -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

open Order5040 in
theorem gWith_order5040_nonabelian_simple_le :
    gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) 5040 ≤ 6085711561766702874886144 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop := ![ThirtySixBranch, HasCycleAction 15 1, HasCycleAction 15 2]
  have h := Higman.gWith_le_sum_of_order_cover (P := fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) F
    (n := 5040) (by
      rintro G hG ⟨hs, hn⟩
      let : IsSimpleGroup G := hs
      let : Fintype G := Fintype.ofFinite G
      let : Fact (Nat.Prime 7) := ⟨by decide⟩
      have hns : ¬ Group.IsSolvable G := fun h => hn ⟨⟨(IsSimpleGroup.comm_iff_isSolvable (G := G)).mpr h⟩⟩
      let P : Sylow 7 G := default
      obtain ⟨hp, ⟨hr, _⟩ | ⟨hr, hN⟩⟩ := seven_sylow_cases hG hns P
      · exact ⟨0, hs, hr⟩
      have hindex : ∃ H : Subgroup G, normalizer (P : Set G) < H ∧ H.index = 15 := by
        rcases seven_centralizer_cases hns P hp hN with h7 | h14 | h21
        · obtain ⟨x, t, hx, ht, hf, hc, hk, h6, hd, _, h70⟩ := seven_inverter_witness hG P hp hN h7
          exact (false_of_seven_column hG hns x t hx ht hf hc hd h6 h70 hk).elim
        · let : Fact (Nat.Prime 2) := ⟨by decide⟩
          exact seven_centralizer_overgroup hG hr P hp (q := 2) (Or.inl rfl) h14
        · let : Fact (Nat.Prime 3) := ⟨by decide⟩
          exact seven_centralizer_overgroup hG hr P hp (q := 3) (Or.inr rfl) h21
      obtain ⟨H, _, hi⟩ := hindex
      have hproper : H ≠ ⊤ := fun eh => by rw [eh, index_top] at hi; contradiction
      obtain ⟨f, hf⟩ := exists_embedding_of_simple_subgroup_index H hproper hi
      rcases actions_of_fifteen G hG hr f hf with h1 | h2
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩)
  rw [Fin.sum_univ_three] at h
  have h1 := cycle_action_count (d := 15) (k := 1) (by decide) (by decide)
  have h2 := cycle_action_count (d := 15) (k := 2) (by decide) (by decide)
  exact h.trans ((Nat.add_le_add (Nat.add_le_add thirty_six_count h1) h2).trans_eq (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.gWith_order5040_nonabelian_simple_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order5040_nonabelian_simple_le
