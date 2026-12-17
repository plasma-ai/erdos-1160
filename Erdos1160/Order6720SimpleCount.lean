module

public import Erdos1160.Order6720SmallAction
public import Erdos1160.Order6720DegreeThirtyFive
public import Erdos1160.Order6720ElementFour
public import Erdos1160.Order6720ClassCensus
public import Erdos1160.Order6720TerminalClasses
import Erdos1160.IndexPrimeTwoGeneratorCount
import Erdos1160.HigmanThirdLayerRankOneUnion

public section

open Equiv Subgroup

namespace Erdos1160.SeedThirteen

/-- Every simple group of order 6720 has a faithful permutation action on fifteen points. -/
theorem order6720_small_action_of_simple (G : FiniteGrp.{0}) (hg : Nat.card G = 6720)
    (hs : IsSimpleGroup G) : Order6720SmallAction G := by
  classical
  let : IsSimpleGroup G := hs
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hN := (Order6720.odd_normalizers hg).2.1
  refine ⟨hs,hN,?_⟩
  by_cases h : ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≤ 15
  · obtain ⟨H,hn,hi⟩ := h
    exact exists_embedding_perm_of_le hi (exists_embedding_of_simple_subgroup_index H hn rfl)
  push Not at h
  obtain ⟨H,h15|h35⟩ := Order6720.index_fifteen_or_thirty_five hg
  · exact exists_embedding_of_simple_subgroup_index H (by intro hh; rw [hh,index_top] at h15; contradiction) h15
  exfalso
  obtain ⟨hcap,_,hC⟩ := Order6720.primary_elements hg
  have h5 (t : G) (ht : orderOf t = 2) : ¬5 ∣ Nat.card (centralizer ({t} : Set G)) :=
    Order6720.five_not_dvd_centralizer hg t (by rw [ht]; decide)
  have h7 := Order6720.seven_not_dvd_four_centralizer_of_index_thirty_five hg H h35
  let P : Sylow 7 G := default
  obtain ⟨a,b,ha,hb,hca,hcb,hfusion⟩ :=
    Order6720.seven_involution_class_census hg hcap P (hN P) (hC P) h7 h5 h
  obtain ⟨x,hx⟩ := Order6720.exists_order_four hg
  exact Order6720.false_of_terminal_classes hg hcap h5 h7 ha hb hca hcb hfusion hx

theorem gWith_order6720_simple_le :
    gWith (fun G => IsSimpleGroup G) 6720 ≤ 46009701534740225458176000 :=
  (Higman.gWith_le_of_order_cover order6720_small_action_of_simple).trans gWith_order6720_small_action_le

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.gWith_order6720_simple_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.gWith_order6720_simple_le
