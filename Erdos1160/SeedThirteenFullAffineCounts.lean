module

public import Erdos1160.SeedThirteenEvenAffineRows
public import Erdos1160.SingleSimpleSocleClassBudget
public import Erdos1160.SeedThirteenProperTerminalCap
import all Erdos1160.SeedThirteenInverseFusionRows

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

private def affineAutCap (s : ℕ) : ℕ :=
  if s = 2976 then 29760 else if s = 3420 then 6840 else simpleAutMultiple s

private def affineFactorOrders : Finset ℕ := [60, 360, 612, 1224, 2280, 2448, 2976, 3420].toFinset

private theorem affineAutCap_bound (H : FiniteGrp.{0}) [IsSimpleGroup H] (h : Nat.card H ∈ affineFactorOrders) :
    Nat.card (MulAut H) ≤ affineAutCap (Nat.card H) := by
  by_cases h₁ : Nat.card H = 2976
  · have hr := card_mulAut_dvd_of_prime_successor_test (p := 31) (k := 96) (by decide) h₁
      (by decide) (by decide) (by decide +kernel)
    rw [h₁]
    exact Nat.le_of_dvd (by decide) hr
  by_cases h₂ : Nat.card H = 3420
  · have hr := card_mulAut_dvd_of_prime_successor_test (p := 19) (k := 180) (by decide) h₂
      (by decide) (by decide) (by decide +kernel)
    rw [h₂]
    exact Nat.le_of_dvd (by decide) hr
  have hsub : ∀ d ∈ affineFactorOrders, d ≠ 2976 → d ≠ 3420 → d ∈ simpleSocleOrders ∧ 0 < simpleAutMultiple d := by
    decide +kernel
  obtain ⟨hm, hp⟩ := hsub _ h h₁ h₂
  simpa only [affineAutCap, ite_eq_right h₁, ite_eq_right h₂] using Nat.le_of_dvd hp (simpleAutMultiple_dvd_bound H hm)

private abbrev affineDivisorCertificate (n : ℕ) (S : Finset ℕ) :=
  ∀ m ∈ socleFactoredDivisors n, m ≠ n → m ∈ S ∨ m = 120 ∨ m = 760 ∨ impossibleProper m

private theorem full_affine_count {n B : ℕ} (hn : 1 < n) (S : Finset ℕ)
    (hfull : ∀ G : FiniteGrp.{0}, IsSimpleGroup G → Nat.card G = n → ¬ Group.IsSolvable G → False)
    (hcert : affineDivisorCertificate n S) (hpair : ∀ a ∈ S, ∀ b ∈ S, ¬ a * b ∣ n)
    (hsub : S ⊆ affineFactorOrders) (ht : S ⊆ properTerminalOrders)
    (hc : ∑ d ∈ S, properTerminalCap d * (affineAutCap d / d) ^ (n / d).primeFactorsList.length = B) :
    gWith (fun G => solvableRadical G = ⊥) n ≤ B := by
  have hclass (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hns : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ n) : Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    by_cases he : Nat.card H = n
    · exact (hfull H hi he hns).elim
    rcases hcert _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd, by omega⟩) he with hm | hm | hm | hm
    · exact hm
    · have ha : admissible (Nat.card H) := Or.inr (Or.inl (by rw [hm]; decide))
      have hs := admissible_sound H hns ha
      rw [hm] at hs
      exact ((by decide : 120 ∉ simpleSocleOrders) hs).elim
    · have ha : admissible (Nat.card H) := Or.inr (Or.inr (Or.inl hm))
      have hs := admissible_sound H hns ha
      rw [hm] at hs
      exact ((by decide : 760 ∉ simpleSocleOrders) hs).elim
    · exact (impossibleProper_sound hm (sylowNecessary_of_simple H hns)).elim
  exact (radical_free_le_single_simple_socle_cost hn S affineAutCap properTerminalCap hclass hpair
    (fun H hi _ hs => @affineAutCap_bound H hi (hsub hs))
    (fun d hd => (simple_nonabelian_le_radical_free d).trans (properTerminalCap_sound (ht hd)))).trans_eq hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem radical_free_order4896_le : gWith (fun G => solvableRadical G = ⊥) 4896 ≤ 17275368960 :=
  full_affine_count (by decide) [612, 1224, 2448].toFinset
    (fun G hi hG hn => @false_of_simple_order4896 G hi hG hn)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem radical_free_order5952_le : gWith (fun G => solvableRadical G = ⊥) 5952 ≤ 2857026816000 :=
  full_affine_count (by decide) [2976].toFinset
    (fun G hi hG hn => @false_of_simple_order5952 G hi hG hn)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem radical_free_order6840_le : gWith (fun G => solvableRadical G = ⊥) 6840 ≤ 1422749715436304 :=
  full_affine_count (by decide) [60, 360, 2280, 3420].toFinset
    (fun G hi hG hn => @false_of_simple_order6840 G hi hG hn)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Erdos1160.SeedThirteen
