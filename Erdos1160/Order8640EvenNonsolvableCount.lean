module

public import Erdos1160.Order8640NonsolvableCount
public import Erdos1160.WeightedCosetEvenInvolutions
import all Erdos1160.Order8640FortyCounts
import Erdos1160.PrimeCofactor
import Erdos1160.OrderEight

/-! # The order-8640 count using even involutions on 45 points -/

@[expose] public section

open Subgroup Equiv Erdos1160.WeightedCosets
namespace Erdos1160.Order8640

set_option maxRecDepth 8192 in
theorem forty_free_even_count :
    gWith FortyFree 8640 ≤ 997722054139463848743796528491724800 := by
  classical
  let I (A : FiniteGrp.{0}) := Word (Rows40.FreeMark A) 9
  let (A : FiniteGrp.{0}) : Finite (I A) := finite_word _ _
  let J (A : FiniteGrp.{0}) (w : I A) :=
    actionRange A (Space (Rows40.freeRow A) (decode 9 w)) 45
  have hc (A : FiniteGrp.{0}) (hA : Nat.card A = 40) : Nat.card (I A) ≤ 39795 := by
    have hw (j : ℕ) : Nat.card (Rows40.FreeMark A j) ≤ Rows40.freeWidth j := Rows40.mark_size A hA _
    exact (card_word_le _ Rows40.freeWidth hw 9).trans
      (cost_le_table Rows40.freeWidth table45 9 (by decide) (by decide +kernel))
  have ht := card_even_involutions45_le
  have h := even_count FortyFree I J hc ht (by decide : 2 ∣ 8640) (by decide : 2 < 8640) (by
    intro G _ hh
    obtain ⟨hs,⟨H,hH,hm⟩,hx⟩ := hh
    let : IsSimpleGroup G := hs
    refine ⟨hs,H,hH,hm,?_⟩
    intro A m
    obtain ⟨K,hK,hi,hc⟩ := hx
    exact forty_free_model H hH m K hK hi hc)
  have h40 : g 40 ≤ 40 := g_forty_le.trans (Nat.mul_le_mul_left 8 g_eight_le_five)
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h40))

end Erdos1160.Order8640

namespace Erdos1160

open Order8640 in
theorem gWith_order8640_simple_le_even : gWith (fun G => IsSimpleGroup G) 8640 ≤ 1103722102876125404020023618389515840 := by
  let p := classesWith (Pointed 16) 8640
  let q := classesWith (Pointed 36) 8640
  let r := classesWith FortySmall 8640
  let s := classesWith FortyFree 8640
  have hp := classesWith_finite (Pointed 16) 8640
  have hq := classesWith_finite (Pointed 36) 8640
  have hr := classesWith_finite FortySmall 8640
  have hs := classesWith_finite FortyFree 8640
  have hcov : classesWith (fun G => IsSimpleGroup G) 8640 ⊆ (p ∪ q) ∪ (r ∪ s) := by
    rintro _ ⟨G,⟨hG,hsi⟩,rfl⟩
    let : IsSimpleGroup G := hsi
    have hn : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have hh := IsSimpleGroup.prime_card (α := G)
      rw [hG] at hh
      have he := (Nat.dvd_prime hh).mp (by decide : 2 ∣ 8640)
      omega
    let P : Sylow 5 G := default
    rcases maximal_cases hG hn P with ⟨H,hm,hN,hi | hi⟩ | ⟨hm,h40⟩
    · exact Or.inl (Or.inl ⟨G,⟨hG,hsi,hn,P,H,hm,hN,hi⟩,rfl⟩)
    · exact Or.inl (Or.inr ⟨G,⟨hG,hsi,hn,P,H,hm,hN,hi⟩,rfl⟩)
    · have hw : ∃ H : Subgroup G, Nat.card H = 40 ∧ IsCoatom H := ⟨_,h40,hm⟩
      rcases small_or_index_forty_five hG with he | he
      · exact Or.inr (Or.inl ⟨G,⟨hG,hsi,hw,he⟩,rfl⟩)
      · exact Or.inr (Or.inr ⟨G,⟨hG,hsi,hw,he⟩,rfl⟩)
  have h := (Set.ncard_le_ncard hcov ((hp.union hq).union (hr.union hs))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (Set.ncard_union_le p q) (Set.ncard_union_le r s)))
  exact h.trans (Nat.add_le_add (Nat.add_le_add pointed16_count pointed36_count)
    (Nat.add_le_add forty_small_count forty_free_even_count))

theorem SeedFourteen.nonsolvable_order8640_le_even :
    gWith (fun G => ¬ Group.IsSolvable G) 8640 ≤ 1103722119370911442888791301699225531 :=
  nonsolvable_le_simple_add_8640.trans (Nat.add_le_add_right gWith_order8640_simple_le_even _)

end Erdos1160

#print axioms Erdos1160.SeedFourteen.nonsolvable_order8640_le_even
