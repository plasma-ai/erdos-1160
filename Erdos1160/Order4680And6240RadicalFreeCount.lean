module

public import Erdos1160.Order4680And6240SimpleCount
public import Erdos1160.SingleSimpleSocleFullTerm
public import Erdos1160.SeedThirteenProperTerminalCap
import Erdos1160.SeedThirteenSimpleAutCatalogue
import all Erdos1160.SeedThirteenInverseFusionRows
import Erdos1160.Order3120NonsolvableCount
import Erdos1160.Order2080Solvable
import Erdos1160.Order2400SimpleDivisors

public section

open Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem proper_order_of_thirteen_row {n : ℕ} (S : Finset ℕ) (hn : 0 < n) (h60 : 60 ∈ S)
    (hcheck : ∀ s ∈ socleFactoredDivisors n, s = n ∨ s ∈ S ∨ s ∣ 3120 ∨ s ∣ 2400 ∨ s = 2080 ∨ impossibleProper s)
    (G : FiniteGrp.{0}) (hi : IsSimpleGroup G) (hns : ¬ Group.IsSolvable G) (hd : Nat.card G ∣ n) :
    Nat.card G = n ∨ Nat.card G ∈ S := by
  let : IsSimpleGroup G := hi
  rcases hcheck _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩) with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · by_cases he : Nat.card G = 3120
    · let : Fintype G := Fintype.ofFinite _
      obtain ⟨x, hx, hc, hf⟩ := Order3120.exists_generator_with_sixfold_fusion G he hns
      exact (Order3120.false_of_sixfold_fusion he x hx hc hf).elim
    · exact Or.inr (card_sixty_of_simple_proper_dvd_3120 G hns h he ▸ h60)
  · exact Or.inr (card_eq_sixty_of_simple_dvd_2400 G hns h ▸ h60)
  · exact (hns (order2080_isSolvable G h)).elim
  · exact (impossibleProper_sound h (sylowNecessary_of_simple G hns)).elim

private theorem small_socle_automorphism_bound (G : FiniteGrp.{0}) (hi : IsSimpleGroup G)
    (_ : ¬ IsMulCommutative G) (h : Nat.card G ∈ ({60, 360} : Finset ℕ)) :
    Nat.card (MulAut G) ≤ simpleAutMultiple (Nat.card G) := by
  let : IsSimpleGroup G := hi
  have hm : Nat.card G ∈ simpleSocleOrders := (by decide : ({60, 360} : Finset ℕ) ⊆ simpleSocleOrders) h
  have ha := simpleAutMultiple_dvd_bound G hm
  exact Nat.le_of_dvd (by
    rcases (by simpa only [mem_insert, mem_singleton] using h : Nat.card G = 60 ∨ Nat.card G = 360) with he | he <;>
      rw [he] <;> decide) ha

theorem radical_free_order4680_le :
    gWith (fun G => solvableRadical G = ⊥) 4680 ≤ 319830986772877773839633 := by
  let S : Finset ℕ := {60, 360}
  have h := radical_free_le_simple_add_proper_socle_cost (by decide : 1 < 4680) S simpleAutMultiple properTerminalCap
    (by decide) (proper_order_of_thirteen_row S (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) small_socle_automorphism_bound (fun s hs =>
      (simple_nonabelian_le_radical_free s).trans (properTerminalCap_sound
        ((by decide : S ⊆ properTerminalOrders) hs))) gWith_order4680_simple_le
  exact h.trans_eq (by decide +kernel)

theorem radical_free_order6240_le :
    gWith (fun G => solvableRadical G = ⊥) 6240 ≤ 20575793482388469922471891 := by
  let S : Finset ℕ := {60}
  have h := radical_free_le_simple_add_proper_socle_cost (by decide : 1 < 6240) S simpleAutMultiple properTerminalCap
    (by decide) (proper_order_of_thirteen_row S (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (fun G hi hn hs =>
      small_socle_automorphism_bound G hi hn ((by decide : S ⊆ ({60, 360} : Finset ℕ)) hs))
    (fun s hs => (simple_nonabelian_le_radical_free s).trans (properTerminalCap_sound
      ((by decide : S ⊆ properTerminalOrders) hs))) gWith_order6240_simple_le
  exact h.trans_eq (by decide +kernel)

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.radical_free_order4680_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.radical_free_order4680_le

/-- info: 'Erdos1160.SeedThirteen.radical_free_order6240_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.radical_free_order6240_le
