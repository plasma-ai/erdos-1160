module

public import Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedThirteenPrimeSocleCost
import Erdos1160.SeedThirteenAffineNonsolvableCounts
import Erdos1160.SeedThirteenNormalizerIncidenceRows
import Erdos1160.Order3420NonsolvableCount
import Erdos1160.Order2976NonsolvableCount

public section

open Finset Erdos1160.SeedThirteen
namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def affineAut : ℕ → ℕ
  | 2976 | 5952 => 29760
  | 3420 => 6840
  | 7080 => 205320
  | 4896 => 4896
  | n => simpleAutMultiple n

private noncomputable def affineOrders : Finset ℕ := {60,1224,2448,2976,3420,4896,5952,7080}

private theorem affineAut_dvd (H : FiniteGrp.{0}) [IsSimpleGroup H] (hm : Nat.card H ∈ affineOrders) :
    Nat.card (MulAut H) ∣ affineAut (Nat.card H) := by
  simp only [affineOrders, mem_insert, mem_singleton] at hm
  rcases hm with h | h | h | h | h | h | h | h
  · have hh := simpleAutMultiple_dvd_bound H (show Nat.card H ∈ simpleSocleOrders by rw [h]; decide +kernel)
    rw [h] at hh ⊢
    simpa [affineAut] using hh
  · have hh := simpleAutMultiple_dvd_bound H (show Nat.card H ∈ simpleSocleOrders by rw [h]; decide +kernel)
    rw [h] at hh ⊢
    simpa [affineAut] using hh
  · have hh := simpleAutMultiple_dvd_bound H (show Nat.card H ∈ simpleSocleOrders by rw [h]; decide +kernel)
    rw [h] at hh ⊢
    simpa [affineAut] using hh
  · rw [h]
    exact card_mulAut_dvd_of_prime_successor_test (p := 31) (k := 96) (by decide) h
      (by decide) (by decide) (by decide +kernel)
  · rw [h]
    exact card_mulAut_dvd_of_prime_successor_test (p := 19) (k := 180) (by decide) h
      (by decide) (by decide) (by decide +kernel)
  · rw [h]
    exact card_mulAut_dvd_of_prime_successor_test (p := 17) (k := 288) (by decide) h
      (by decide) (by decide) (by decide +kernel)
  · rw [h]
    exact card_mulAut_dvd_of_prime_successor_test (p := 31) (k := 192) (by decide) h
      (by decide) (by decide) (by decide +kernel)
  · rw [h]
    exact card_mulAut_dvd_of_prime_successor_test (p := 59) (k := 120) (by decide) h
      (by decide) (by decide) (by decide +kernel)

private def affineCap : ℕ → ℕ
  | 2976 => 285702681600
  | 3420 => 711374856199236
  | 4896 => 1265044526167552
  | 7080 => 1560
  | 5952 => 9364762497484800
  | d => primeSocleTerminalCap d

private theorem affineCap_le {d : ℕ} (hd : d ∈ insert 120 affineOrders) :
    gWith (fun G => solvableRadical G = ⊥) d ≤ affineCap d := by
  have hs (hd : 1 < d) : gWith (fun G => solvableRadical G = ⊥) d ≤
      gWith (fun G => ¬ Group.IsSolvable G) d :=
    Higman.gWith_le_of_order_cover fun G hG hR => nonsolvable_of_radical_free (hG ▸ hd) hR
  simp only [affineOrders,mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_le (d := 120) (by decide +kernel)
  · exact terminal_le (d := 60) (by decide +kernel)
  · exact terminal_le (d := 1224) (by decide +kernel)
  · exact terminal_le (d := 2448) (by decide +kernel)
  · exact (hs (by decide)).trans gWith_order2976_nonsolvable_le
  · exact (hs (by decide)).trans gWith_order3420_nonsolvable_le
  · exact (hs (by decide)).trans gWith_order4896_nonsolvable_le
  · exact (hs (by decide)).trans gWith_order5952_nonsolvable_le
  · exact (hs (by decide)).trans incidence_nonsolvable_7080

private theorem affine_row {n B : ℕ} (hn : 0 < n) (S D : Finset ℕ)
    (hdiv : ∀ m ∈ socleFactoredDivisors n, m ∈ S ∨ excludedSocleOrder m)
    (hS : S ⊆ affineOrders) (hpair : ∀ a ∈ S, ∀ b ∈ S, ¬ a * b ∣ n)
    (ht : ∀ s ∈ S, ∀ d ∈ socleFactoredDivisors (n.gcd (affineAut s)), s ∣ d → d ∈ D)
    (hD : D ⊆ insert 120 affineOrders) (fuel : ℕ) (hu : ∀ d ∈ D, n ≤ 2 ^ fuel * d)
    (hc : ∑ d ∈ D, affineCap d * refinedRadicalChiefLiftMultiplier d fuel n = B) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ B := by
  refine (nonsolvable_le_sum_of_radical_quotient_cost hn D affineCap ?_
    (fun d hd => affineCap_le (hD hd)) hu).trans_eq hc
  intro G hG hns
  have hclass (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hs : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ n) : Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    exact (hdiv _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩)).resolve_right
      (excludedSocleOrder_false H hs)
  obtain ⟨s, hs, hd, ha⟩ := exists_single_simple_radical_quotient_bounds
    (A := affineAut) hclass (fun H hi h => @affineAut_dvd H hi (hS h)) hpair G hG hns
  have hq : Nat.card (G ⧸ solvableRadical G) ∣ n := hG ▸ (solvableRadical G).card_quotient_dvd_card
  exact ht _ hs _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
    ⟨Nat.dvd_gcd hq ha, (Nat.gcd_pos_of_pos_left _ hn).ne'⟩) hd

theorem nonsolvable_affine_8928 : gWith (fun G => ¬ Group.IsSolvable G) 8928 ≤ 27427457433600 :=
  affine_row (by decide) {2976} {2976}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_affine_9792 : gWith (fun G => ¬ Group.IsSolvable G) 9792 ≤ 82875015600738926592 :=
  affine_row (by decide) {1224, 2448, 4896} {1224, 2448, 4896}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 3 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_affine_10260 : gWith (fun G => ¬ Group.IsSolvable G) 10260 ≤ 76828484471435568 :=
  affine_row (by decide) {60, 3420} {60, 3420}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_affine_11904 : gWith (fun G => ¬ Group.IsSolvable G) 11904 ≤ 952222922528265968025600 :=
  affine_row (by decide) {2976, 5952} {2976, 5952}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_affine_14688 : gWith (fun G => ¬ Group.IsSolvable G) 14688 ≤ 1739516568335695872 :=
  affine_row (by decide) {1224, 2448, 4896} {1224, 2448, 4896}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 4 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_affine_14160 : gWith (fun G => ¬ Group.IsSolvable G) 14160 ≤ 14853120 :=
  affine_row (by decide) {60, 7080} {60, 120, 7080}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

noncomputable def affineSocleRows : Finset ℕ := {8928, 9792, 10260, 11904, 14160, 14688}

theorem affineSocleRows_weighted_le :
    2 * (∑ n ∈ affineSocleRows, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 1904615227832693972740704 := by
  have h (n : ℕ) (hn : n ∈ affineSocleRows) : gWith (fun G => ¬ Group.IsSolvable G) n ≤
    (if n = 8928 then 27427457433600 else if n = 9792 then 82875015600738926592 else if n = 10260 then 76828484471435568 else if n = 11904 then 952222922528265968025600 else if n = 14160 then 14853120 else if n = 14688 then 1739516568335695872 else 0) := by
    simp only [affineSocleRows,mem_insert,mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
    · exact nonsolvable_affine_8928
    · exact nonsolvable_affine_9792
    · exact nonsolvable_affine_10260
    · exact nonsolvable_affine_11904
    · exact nonsolvable_affine_14160
    · exact nonsolvable_affine_14688
  exact (Nat.mul_le_mul_left 2 (sum_le_sum h)).trans_eq (by decide +kernel)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.affineSocleRows_weighted_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.affineSocleRows_weighted_le
