module

public import Erdos1160.AbelianOrderTwentySeven
public import Erdos1160.OrderTwentySevenChart
public import Erdos1160.OrderTwentySevenStructure
import Erdos1160.AbelianCount
import Erdos1160.OrderTwentySevenModels

/-!
# The number of groups of order twenty-seven

The nonabelian groups have a chart recorded by the cubes of the two quotient generators.
A change of generators reduces the possible charts to two, giving at most five groups altogether.
-/

@[expose] public section

namespace Erdos1160

private def HasNormalizedChart (c : Fin 2) (G : FiniteGrp.{0}) : Prop :=
  ∃ x y z : G, (∀ t : G, Commute z t) ∧ z ^ 3 = 1 ∧ x ^ 3 = z ^ (c : ℕ) ∧
    y ^ 3 = 1 ∧ y * x = z * x * y ∧
    Function.Bijective (orderTwentySevenWord x y z)

private theorem normalized_charts_iso {c : Fin 2} {G H : FiniteGrp.{0}}
    (hG : HasNormalizedChart c G) (hH : HasNormalizedChart c H) : Nonempty (G ≃* H) := by
  obtain ⟨x, y, z, hz, hz3, hx, hy, hxy, hbij⟩ := hG
  obtain ⟨x', y', z', hz', hz3', hx', hy', hxy', hbij'⟩ := hH
  let a : Fin 3 := ⟨c, c.isLt.trans (by decide)⟩
  exact orderTwentySeven_mulEquiv_of_chart a 0 x y z x' y' z' hz hz3 hx (by simpa using hy)
    hxy hbij hz' hz3' hx' (by simpa using hy') hxy' hbij'

/-- There are at most two nonabelian group classes of order twenty-seven. -/
theorem gWith_nonabelian_twenty_seven_le :
    gWith (fun G => ¬ IsAbelian G) 27 ≤ 2 := by
  classical
  let representative (c : Fin 2) :=
    if h : ∃ G : FiniteGrp.{0}, HasNormalizedChart c G then cls (Classical.choose h)
    else cls (FiniteGrp.of PUnit)
  have hsub : classesWith (fun G => ¬ IsAbelian G) 27 ⊆
      ((Finset.univ.image representative : Finset _) : Set _) := by
    rintro _ ⟨G, ⟨hG, hnc⟩, rfl⟩
    obtain ⟨a, b, x, y, z, hz, hz3, hx, hy, hxy, hbij⟩ :=
      orderTwentySeven_chart_exists hG (fun h => hnc h.is_comm.comm)
    obtain ⟨c, hc⟩ := orderTwentySeven_normalized_chart a b x y z hz hz3 hx hy hxy hbij
    have h : ∃ H : FiniteGrp.{0}, HasNormalizedChart c H := ⟨G, hc⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine ⟨c, ?_⟩
    dsimp only [representative]
    rw [dite_eq_left h, cls_eq_iff]
    exact normalized_charts_iso (Classical.choose_spec h) hc
  calc gWith (fun G => ¬ IsAbelian G) 27
      ≤ ((Finset.univ.image representative : Finset _) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.univ.image representative).card := Set.ncard_coe_finset _
    _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
    _ = 2 := by simp

/-- There are at most five group classes of order twenty-seven. -/
theorem g_twenty_seven_le_five : g 27 ≤ 5 := by
  rw [g_eq_abelian_add_nonabelian]
  exact Nat.add_le_add gWith_abelian_order_twenty_seven_le gWith_nonabelian_twenty_seven_le

/-- info: 'Erdos1160.g_twenty_seven_le_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g_twenty_seven_le_five

/-- There are exactly five groups of order twenty-seven up to isomorphism. -/
theorem g_twenty_seven : g 27 = 5 := by
  apply le_antisymm g_twenty_seven_le_five
  rw [g_eq_abelian_add_nonabelian, gWith_abelian_order_twenty_seven]
  exact Nat.add_le_add_left two_le_gWith_nonabelian_twenty_seven 3

/-- info: 'Erdos1160.g_twenty_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g_twenty_seven

end Erdos1160
