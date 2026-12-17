module

public import Erdos1160.SharedSylowPermutationDegree
public import Erdos1160.PrimeOrderPermutationInventory

@[expose] public section

open Equiv

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem zero_of_degree_zero {n : ℕ} (hn : 1 < n)
    (hf : ∀ G : FiniteGrp.{0}, IsSimpleGroup G → Nat.card G = n →
      ∃ f : G →* Perm (Fin 0), Function.Injective f) : gWith (fun G => IsSimpleGroup G) n = 0 := by
  have hempty : {G : FiniteGrp.{0} | Nat.card G = n ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    obtain ⟨f,hinj⟩ := hf G hs hG
    have he := Nat.card_le_card_of_injective f hinj
    rw [hG,Nat.card_perm,Nat.card_fin] at he
    exact hn.not_ge (show n ≤ 1 from he)
  simp [gWith,hempty]

theorem gWith_order9000_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 9000 = 0 := by
  apply zero_of_degree_zero (by decide)
  intro G hs hG
  let : IsSimpleGroup G := hs
  exact SeedThirteen.exists_faithful_action_of_shared_sylow_index (p := 5) (a := 3) (m := 72) (u := 125) (v := 25)
    (by decide) hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem gWith_order10500_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 10500 = 0 := by
  apply zero_of_degree_zero (by decide)
  intro G hs hG
  let : IsSimpleGroup G := hs
  exact SeedThirteen.exists_faithful_action_of_shared_sylow_index (p := 5) (a := 3) (m := 84) (u := 125) (v := 25)
    (by decide) hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exists_faithful_action_of_simple_order12000 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 12000) : ∃ f : G →* Perm (Fin 16), Function.Injective f :=
  SeedThirteen.exists_faithful_action_of_shared_sylow_index (p := 5) (a := 3) (m := 96) (u := 125) (v := 25)
    (by decide) hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exists_faithful_action_of_simple_order13500 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 13500) : ∃ f : G →* Perm (Fin 18), Function.Injective f :=
  SeedThirteen.exists_faithful_action_of_shared_sylow_index (p := 5) (a := 3) (m := 108) (u := 125) (v := 25)
    (by decide) hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exists_faithful_action_of_simple_order9408 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 9408) : ∃ f : G →* Perm (Fin 24), Function.Injective f :=
  SeedThirteen.exists_faithful_action_of_shared_sylow_index (p := 7) (a := 2) (m := 192) (u := 49) (v := 7)
    (by decide) hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exists_faithful_action_of_simple_order10584 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 10584) : ∃ f : G →* Perm (Fin 27), Function.Injective f :=
  SeedThirteen.exists_faithful_action_of_shared_sylow_index (p := 7) (a := 2) (m := 216) (u := 49) (v := 7)
    (by decide) hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem gWith_order12000_simple_le :
    gWith (fun G => IsSimpleGroup G) 12000 ≤ 1420653834332185600 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hp := card_prime_order_permutations_le_type_sum (d := 16) Nat.prime_three
  simp_rw [Perm.card_of_cycleType,Fintype.card_fin] at hp
  have hcard : Nat.card {x : Perm (Fin 16) // orderOf x = 3} ≤ 1191911840 := hp.trans (by decide +kernel)
  apply (gWith_simple_le_marked_sylow_two_generators (A := Perm (Fin 16)) (u := 125) Nat.prime_five
    Nat.prime_three (by decide) ?_ ?_ (by rw [← SeedThirteen.socleFactoredDivisors_eq]; decide +kernel) ?_).trans (Nat.pow_le_pow_left hcard 2)
  · intro G hG P
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 96) hG (by decide)).1
  · rw [Nat.card_perm,Nat.card_fin]
    decide
  · intro G hs hG
    let : IsSimpleGroup G := hs
    exact exists_faithful_action_of_simple_order12000 G hG

theorem gWith_order13500_simple_le :
    gWith (fun G => IsSimpleGroup G) 13500 ≤ 2859571880895625560064 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hp := card_prime_order_permutations_le_type_sum (d := 18) Nat.prime_three
  simp_rw [Perm.card_of_cycleType,Fintype.card_fin] at hp
  have hcard : Nat.card {x : Perm (Fin 18) // orderOf x = 3} ≤ 53474964992 := hp.trans (by decide +kernel)
  apply (gWith_simple_le_marked_sylow_two_generators (A := Perm (Fin 18)) (u := 125) Nat.prime_five
    Nat.prime_three (by decide) ?_ ?_ (by rw [← SeedThirteen.socleFactoredDivisors_eq]; decide +kernel) ?_).trans (Nat.pow_le_pow_left hcard 2)
  · intro G hG P
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 108) hG (by decide)).1
  · rw [Nat.card_perm,Nat.card_fin]
    decide
  · intro G hs hG
    let : IsSimpleGroup G := hs
    exact exists_faithful_action_of_simple_order13500 G hG

end Erdos1160.SeedFourteen
