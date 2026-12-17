module

public import Erdos1160.Order11520OrbitActions
public import Erdos1160.TwoThreeStabilizerOrbitCatalogue

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.SeedFourteen

local instance order11520OrbitCataloguesPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order11520OrbitCataloguesPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

noncomputable def orbitTwoSylow (A : FiniteGrp.{0}) : Sylow 2 A := default

abbrev BinTags (A : FiniteGrp.{0}) (a b c : ℕ) :=
  binaryOrbitTags (orbitTwoSylow A) a ⊕ binaryOrbitTags (orbitTwoSylow A) b ⊕ binaryOrbitTags (orbitTwoSylow A) c

noncomputable def binWords (a b c n : ℕ) (A : FiniteGrp.{0}) : Finset (List (BinTags A a b c)) := by
  classical
  let : Fintype (Subgroup (orbitTwoSylow A)) := Fintype.ofFinite _
  exact orbitProfileWords (threeOrbitWeight 4) n n

noncomputable def mixedWords (A : FiniteGrp.{0}) : Finset (List (mixedOrbitTags (orbitTwoSylow A))) := by
  classical
  let : Fintype (Subgroup (orbitTwoSylow A)) := Fintype.ofFinite _
  let : Fintype A := Fintype.ofFinite _
  let : Fintype (Sylow 3 A) := Fintype.ofFinite _
  exact orbitProfileWords (threeOrbitWeight 3) 3 3

private theorem weight_mem_words {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    {l : List ι} {n : ℕ} (hl : (l.map w).sum = n) : l ∈ orbitProfileWords w n n := by
  have hlen : l.length ≤ (l.map w).sum := by
    clear hl
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.length_cons,List.map_cons,List.sum_cons]; have := hw i; omega
  exact hl ▸ mem_orbitProfileWords hw l hlen

theorem binWords_model (A : FiniteGrp.{0}) {a b c h u n : ℕ} (hA : Nat.card A = h)
    (hT : Nat.card (orbitTwoSylow A) = a) (hu : 0 < u)
    (hcase : ∀ s ∈ a.divisors, ∀ j ∈ h.divisors, s*j = h → j ≤ u*n →
      (s = a ∧ j = u) ∨ (s = b ∧ j = 2*u) ∨ (s = c ∧ j = 4*u))
    (X : Type) [Finite X] [MulAction A X] (hx : Nat.card X = u*n)
    (hbin : ∀ x : X, IsPGroup 2 (stabilizer A x)) :
    let K := binaryOrbitStabilizer (orbitTwoSylow A) (a := a) (b := b) (c := c)
    ∃ l ∈ binWords a b c n A, ∃ e : OrbitProfileSpace K l ≃ X,
      ∀ (g : A) (i : Fin l.length) (q : A ⧸ K (l.get i)), e ⟨i,g • q⟩ = g • e ⟨i,q⟩ := by
  classical
  let : Fintype (Subgroup (orbitTwoSylow A)) := Fintype.ofFinite _
  obtain ⟨l,hl,e,he⟩ := exists_binary_stabilizer_orbitProfile (orbitTwoSylow A) hA hx hu hT hbin hcase
  exact ⟨l,weight_mem_words _ (by rintro (i | (i | i)) <;> simp [threeOrbitWeight]) hl,e,he⟩

theorem mixedWords_model (A : FiniteGrp.{0}) (hA : Nat.card A = 720)
    (X : Type) [Finite X] [MulAction A X] (hx : Nat.card X = 15)
    (hfree : ∀ x : X, ¬ 5 ∣ Nat.card (stabilizer A x)) :
    let K := mixedOrbitStabilizer (orbitTwoSylow A)
    ∃ l ∈ mixedWords A, ∃ e : OrbitProfileSpace K l ≃ X,
      ∀ (g : A) (i : Fin l.length) (q : A ⧸ K (l.get i)), e ⟨i,g • q⟩ = g • e ⟨i,q⟩ := by
  classical
  let : Fintype (Subgroup (orbitTwoSylow A)) := Fintype.ofFinite _
  let : Fintype A := Fintype.ofFinite _
  let : Fintype (Sylow 3 A) := Fintype.ofFinite _
  obtain ⟨l,hl,e,he⟩ := exists_order720_stabilizer_orbitProfile (orbitTwoSylow A) hA hx hfree
  exact ⟨l,weight_mem_words _ (by rintro (i | (i | i)) <;> simp [threeOrbitWeight]) hl,e,he⟩

private theorem half_marks_le {k : ℕ} (V : Type) [Group V] [Finite V] (hv : Nat.card V = 2 ^ (k+1)) :
    Nat.card {U : Subgroup V // Nat.card U = 2^k} ≤ 2^(k+1) := by
  have hm : (2^(k+1)).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr (dvd_pow_self _ (by omega))
  have h := card_subgroups_prime_power_step_le (p := 2) (a := k) (b := k) Nat.prime_two (le_refl _) hm
    (fun T _ _ ht => card_subgroups_full_order_le_one T ht) V hv
  simpa using h

private theorem quarter_marks_le {k : ℕ} (V : Type) [Group V] [Finite V] (hv : Nat.card V = 2 ^ (k+2)) :
    Nat.card {U : Subgroup V // Nat.card U = 2^k} ≤ 2^(k+2)*2^(k+1) := by
  have hm : (2^(k+2)).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr (dvd_pow_self _ (by omega))
  have h := card_subgroups_prime_power_step_le (p := 2) (a := k+1) (b := k) Nat.prime_two (by omega) hm
    (fun T _ _ ht => half_marks_le T ht) V hv
  simpa using h

theorem binWords_twenty_le (A : FiniteGrp.{0}) (hA : Nat.card A = 20) : (binWords 4 2 1 9 A).card ≤ 3210 := by
  classical
  let T := orbitTwoSylow A
  let : Fintype (Subgroup T) := Fintype.ofFinite _
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 5) hA (by decide)).1
  apply card_orbit_profiles_twenty_le _ _ _ (card_subgroups_full_order_le_one T hT) (half_marks_le (k := 1) T hT)
  apply Finite.card_le_one_iff_subsingleton.mpr
  exact ⟨fun x y => Subtype.ext ((x.val.eq_bot_of_card_eq x.property).trans (y.val.eq_bot_of_card_eq y.property).symm)⟩

theorem binWords_one_twenty_le (A : FiniteGrp.{0}) (hA : Nat.card A = 120) : (binWords 8 4 2 3 A).card ≤ 17 := by
  classical
  let T := orbitTwoSylow A
  let : Fintype (Subgroup T) := Fintype.ofFinite _
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 15) hA (by decide)).1
  exact card_orbit_profiles_one_twenty_le _ _ _ (card_subgroups_full_order_le_one T hT)
    (half_marks_le (k := 2) T hT) (quarter_marks_le (k := 1) T hT)

theorem binWords_three_twenty_le (A : FiniteGrp.{0}) (hA : Nat.card A = 320) : (binWords 64 32 16 7 A).card ≤ 1884545 := by
  classical
  let T := orbitTwoSylow A
  let : Fintype (Subgroup T) := Fintype.ofFinite _
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 6) (k := 5) hA (by decide)).1
  exact card_orbit_profiles_three_twenty_le _ _ _ (card_subgroups_full_order_le_one T hT)
    (half_marks_le (k := 5) T hT) (quarter_marks_le (k := 4) T hT)

theorem mixedWords_seven_twenty_le (A : FiniteGrp.{0}) (hA : Nat.card A = 720) : (mixedWords A).card ≤ 717520 := by
  classical
  let T := orbitTwoSylow A
  let : Fintype (Subgroup T) := Fintype.ofFinite _
  let : Fintype A := Fintype.ofFinite _
  let : Fintype (Sylow 3 A) := Fintype.ofFinite _
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 4) (k := 45) hA (by decide)).1
  let Q : Sylow 3 A := default
  have hi := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 80) hA (by decide)).2
  have hQ : Nat.card (Sylow 3 A) ≤ 80 := Nat.le_of_dvd (by decide) (hi ▸ Q.card_dvd_index)
  apply card_orbit_profiles_seven_twenty_le _ _ _ hQ _ hA.le
  rw [Nat.card_prod]
  exact Nat.mul_le_mul (half_marks_le (k := 3) T hT) hQ

end Erdos1160.SeedFourteen
