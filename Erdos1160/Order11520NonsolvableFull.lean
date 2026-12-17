module

public import Erdos1160.Order11520OrbitCatalogues
public import Erdos1160.Order11520NonsolvableCount
import Erdos1160.OrderOneHundredTwenty
import Erdos1160.OrderThreeHundredTwentySharp
import Erdos1160.Order720Count
import Erdos1160.PointwiseFive
import Mathlib.Data.Fin.VecNotation

/-! # Nonsolvable groups of order 11520 -/

@[expose] public section

open Subgroup Equiv MulAction Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem mover_inventory (d : ℕ) :
    Nat.card {x : Perm (Fin d) // orderOf x = 2} ≤
      ∑ k ∈ Finset.Icc 1 (d / 2),
        (d.factorial / ((d - 2*k).factorial * ((2^k)*k.factorial))) := by
  have h := card_prime_order_permutations_le_type_sum (d := d) Nat.prime_two
  simp_rw [Perm.card_of_cycleType,Fintype.card_fin] at h
  apply h.trans
  apply sum_le_sum
  intro k hk
  have hne : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
  split
  · simp [Multiset.sum_replicate,hne,Nat.mul_comm,mul_assoc,mul_left_comm]
  · exact Nat.zero_le _

private theorem order11520_mark_20_le :
    gWith (HasOrder11520Mark 20) 11520 ≤ 32137143991954023970161927285447600 := by
  have hh := gWith_le_marked_orbit_models (P := HasOrder11520Mark 20) (n := 11520) (h := 20) (d := 45)
    (fixed := 0) (fun A => BinTags A 4 2 1)
    (fun A => binaryOrbitStabilizer (orbitTwoSylow A) (a := 4) (b := 2) (c := 1)) (binWords 4 2 1 9) binWords_twenty_le (by
      intro G hg hmark
      obtain ⟨hs,H,hH,⟨P,hP⟩,t,ht,hgen⟩ := hmark
      let : IsSimpleGroup G := hs
      refine ⟨H,hH,?_⟩
      intro A m
      have hA : Nat.card A = 20 := (Nat.card_congr m.toEquiv).trans hH
      apply orbit_model_on_sylow_two_cosets hg m _ _ t ht hgen
      have hT : Nat.card (orbitTwoSylow A) = 4 :=
        (sylow_card_index_of_card_eq_prime_pow_mul (orbitTwoSylow A) (a := 2) (k := 5) hA (by decide)).1
      intro X _ _ hX hst
      apply binWords_model A (a := 4) (b := 2) (c := 1) (h := 20) (u := 5) (n := 9) hA hT (by decide)
        (by decide +kernel) X hX
      exact hst)
  have hsmall : g 20 ≤ 8 := by
    simpa only [g_four] using g_prime_mul_le_of_lt Nat.prime_five (by decide : 0 < 4) (by decide)
  have hI : Nat.card {x : Perm (Fin 45) // orderOf x = 2} ≤ 1251446417132166042451788445695 := (mover_inventory 45).trans (by decide +kernel)
  exact hh.trans (Nat.mul_le_mul hsmall (Nat.mul_le_mul_left _ hI))

private theorem order11520_mark_120_le :
    gWith (HasOrder11520Mark 120) 11520 ≤ 6318552960100306348339079862314055 := by
  have hh := gWith_le_marked_orbit_models (P := HasOrder11520Mark 120) (n := 11520) (h := 120) (d := 45)
    (fixed := 0) (fun A => BinTags A 8 4 2)
    (fun A => binaryOrbitStabilizer (orbitTwoSylow A) (a := 8) (b := 4) (c := 2)) (binWords 8 4 2 3) binWords_one_twenty_le (by
      intro G hg hmark
      obtain ⟨hs,H,hH,⟨P,hP⟩,t,ht,hgen⟩ := hmark
      let : IsSimpleGroup G := hs
      refine ⟨H,hH,?_⟩
      intro A m
      have hA : Nat.card A = 120 := (Nat.card_congr m.toEquiv).trans hH
      apply orbit_model_on_sylow_two_cosets hg m _ _ t ht hgen
      have hT : Nat.card (orbitTwoSylow A) = 8 :=
        (sylow_card_index_of_card_eq_prime_pow_mul (orbitTwoSylow A) (a := 3) (k := 15) hA (by decide)).1
      intro X _ _ hX hst
      apply binWords_model A (a := 8) (b := 4) (c := 2) (h := 120) (u := 15) (n := 3) hA hT (by decide)
        (by decide +kernel) X hX
      exact hst)
  have hsmall := g_one_hundred_twenty_le_two_hundred_ninety_seven
  have hI : Nat.card {x : Perm (Fin 45) // orderOf x = 2} ≤ 1251446417132166042451788445695 := (mover_inventory 45).trans (by decide +kernel)
  exact hh.trans (Nat.mul_le_mul hsmall (Nat.mul_le_mul_left _ hI))

private theorem order11520_mark_320_le :
    gWith (HasOrder11520Mark 320) 11520 ≤ 5728162109503986343880922738796200 := by
  have hh := gWith_le_marked_orbit_models (P := HasOrder11520Mark 320) (n := 11520) (h := 320) (d := 36)
    (fixed := 1) (fun A => BinTags A 64 32 16)
    (fun A => binaryOrbitStabilizer (orbitTwoSylow A) (a := 64) (b := 32) (c := 16)) (binWords 64 32 16 7) binWords_three_twenty_le (by
      intro G hg hmark
      obtain ⟨hs,H,hH,⟨P,hP⟩,t,ht,hgen⟩ := hmark
      let : IsSimpleGroup G := hs
      refine ⟨H,hH,?_⟩
      intro A m
      have hA : Nat.card A = 320 := (Nat.card_congr m.toEquiv).trans hH
      have hidx : H.index = 35+1 := by have hi := H.card_mul_index; rw [hH,hg] at hi; omega
      apply orbit_model_on_marked_cosets hg m _ _ P hP t ht hgen hidx (by decide)
      have hT : Nat.card (orbitTwoSylow A) = 64 :=
        (sylow_card_index_of_card_eq_prime_pow_mul (orbitTwoSylow A) (a := 6) (k := 5) hA (by decide)).1
      intro X _ _ hX hst
      apply binWords_model A (a := 64) (b := 32) (c := 16) (h := 320) (u := 5) (n := 7) hA hT (by decide)
        (by decide +kernel) X hX
      intro x
      let V := stabilizer A x
      have hd : Nat.card V ∣ 320 := hA ▸ V.card_subgroup_dvd_card
      have hall : ∀ s ∈ (320 : ℕ).divisors, ¬5 ∣ s → s ∣ 2^6 := by decide +kernel
      obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (hall _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) (hst x))
      exact IsPGroup.of_card hi)
  have hsmall := g_three_hundred_twenty_le_83288
  have hI : Nat.card {x : Perm (Fin 36) // orderOf x = 2} ≤ 36494410645223834692095 := (mover_inventory 36).trans (by decide +kernel)
  exact hh.trans (Nat.mul_le_mul hsmall (Nat.mul_le_mul_left _ hI))

private theorem order11520_mark_720_le :
    gWith (HasOrder11520Mark 720) 11520 ≤ 26123703349733156804400 := by
  have hh := gWith_le_marked_orbit_models (P := HasOrder11520Mark 720) (n := 11520) (h := 720) (d := 16)
    (fixed := 1) (fun A => mixedOrbitTags (orbitTwoSylow A))
    (fun A => mixedOrbitStabilizer (orbitTwoSylow A)) mixedWords mixedWords_seven_twenty_le (by
      intro G hg hmark
      obtain ⟨hs,H,hH,⟨P,hP⟩,t,ht,hgen⟩ := hmark
      let : IsSimpleGroup G := hs
      refine ⟨H,hH,?_⟩
      intro A m
      have hA : Nat.card A = 720 := (Nat.card_congr m.toEquiv).trans hH
      have hidx : H.index = 15+1 := by have hi := H.card_mul_index; rw [hH,hg] at hi; omega
      apply orbit_model_on_marked_cosets hg m _ _ P hP t ht hgen hidx (by decide)
      exact mixedWords_model A hA)
  have hsmall := g_order720_le
  have hI : Nat.card {x : Perm (Fin 16) // orderOf x = 2} ≤ 46206735 := (mover_inventory 16).trans (by decide +kernel)
  exact hh.trans (Nat.mul_le_mul hsmall (Nat.mul_le_mul_left _ hI))

theorem gWith_order11520_simple_le :
    gWith (fun G => IsSimpleGroup G) 11520 ≤ 44183859061584440365731663043362255 := by
  let F : Fin 4 → ℕ := ![20,120,320,720]
  have h := Higman.gWith_le_sum_of_order_cover (P := fun G => IsSimpleGroup G) (fun i => HasOrder11520Mark (F i)) (n := 11520) (by
    intro G hg hp
    let : IsSimpleGroup G := hp
    have hns : ¬ Group.IsSolvable G := by
      intro hns
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hns)
      have hpr : Nat.Prime (Nat.card G) := IsSimpleGroup.prime_card
      rw [hg] at hpr
      have hh := (Nat.dvd_prime hpr).mp (by decide : 2 ∣ 11520)
      omega
    let P : Sylow 5 G := default
    obtain ⟨H,_,hN,hcard,t,ht,hgen⟩ := exists_order11520_marked_stabilizer G hg hns P
    simp only [mem_insert,mem_singleton] at hcard
    rcases hcard with hc | hc | hc | hc
    · exact ⟨0,hp,H,hc,⟨P,hN⟩,t,ht,hgen⟩
    · exact ⟨1,hp,H,hc,⟨P,hN⟩,t,ht,hgen⟩
    · exact ⟨2,hp,H,hc,⟨P,hN⟩,t,ht,hgen⟩
    · exact ⟨3,hp,H,hc,⟨P,hN⟩,t,ht,hgen⟩)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  change _ ≤ gWith (HasOrder11520Mark 20) 11520 + (gWith (HasOrder11520Mark 120) 11520 +
    (gWith (HasOrder11520Mark 320) 11520 + gWith (HasOrder11520Mark 720) 11520)) at h
  exact h.trans (Nat.add_le_add order11520_mark_20_le
    (Nat.add_le_add order11520_mark_120_le (Nat.add_le_add order11520_mark_320_le order11520_mark_720_le)))

theorem gWith_order11520_nonsolvable_unconditional_le :
    gWith (fun G => ¬ Group.IsSolvable G) 11520 ≤ 64230186170666627556074449437510352 :=
  gWith_order11520_nonsolvable_le.trans (Nat.add_le_add_right
    ((Higman.gWith_le_of_order_cover (fun _ _ hp => hp.1)).trans gWith_order11520_simple_le) _)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order11520_simple_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order11520_simple_le

/-- info: 'Erdos1160.SeedFourteen.gWith_order11520_nonsolvable_unconditional_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order11520_nonsolvable_unconditional_le
