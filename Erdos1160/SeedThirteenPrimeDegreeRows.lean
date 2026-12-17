module

public import Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order3960RadicalQuotients
import Erdos1160.Order2200Solvable
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Solvability from prime-degree Sylow actions
-/

@[expose] public section

open Equiv Finset Subgroup
open scoped IsMulCommutative

namespace Erdos1160.SeedThirteen

/-- In a faithful action of prime degree, a subgroup of that prime order
has normalizer order dividing the order of the cyclic holomorph. -/
private theorem card_normalizer_dvd_of_prime_degree {G X : Type} [Group G] [Finite G]
    [Fintype X] {p : ℕ} (hp : p.Prime) (hX : Fintype.card X = p)
    (f : G →* Perm X) (hf : Function.Injective f) (P : Subgroup G) (hP : Nat.card P = p) :
    Nat.card (normalizer (P : Set G)) ∣ p * (p - 1) := by
  classical
  let u := (Perm.viaEmbeddingHom (Function.Embedding.some : X ↪ Option X)).comp f
  have hu : Function.Injective u := (Perm.viaEmbeddingHom_injective _).comp hf
  let C := P.map u
  have hC : Nat.card C = p := (card_map_of_injective hu).trans hP
  let N := normalizer (P : Set G)
  calc
    Nat.card N = Nat.card (N.map u) := (card_map_of_injective hu).symm
    _ ∣ Nat.card (normalizer (C : Set (Perm (Option X)))) :=
      card_dvd_of_le (le_normalizer_map u)
    _ ∣ p * (p - 1) :=
      card_normalizer_prime_perm_succ_dvd hp (by rw [Fintype.card_option, hX]) C hC

private theorem order4400_sylow_five_count (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 4400) (hns : ¬ Group.IsSolvable G) [Fact (Nat.Prime 5)] :
    Nat.card (Sylow 5 G) = 11 := by
  let P : Sylow 5 G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 176) hG (by decide)
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  let d := Nat.card (Sylow 5 G)
  have htop : (P : Subgroup G) ≠ ⊤ := sylow_ne_top_of_not_solvable hns P
  have hn : N ≠ ⊤ := by
    intro ht
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | ht
    · rw [hb, card_bot] at hP
      contradiction
    · exact htop ht
  have hd : 1 < d := by
    rw [show d = N.index from P.card_eq_index_normalizer]
    exact one_lt_index_of_ne_top hn
  have htest : ∀ k ∈ (176 : ℕ).divisors, 1 < k → k ≡ 1 [MOD 5] →
      k = 11 ∨ (176 / k).Coprime 480 := by decide +kernel
  rcases htest d (Nat.mem_divisors.mpr ⟨hi ▸ P.card_dvd_index, by decide⟩)
    hd (card_sylow_modEq_one 5 G) with h | hcop
  · exact h
  exfalso
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP
  have hmul : P.toSubgroup.relIndex N * d = 176 := by
    rw [show d = N.index from P.card_eq_index_normalizer]
    exact (relIndex_mul_index (show P.toSubgroup ≤ N from le_normalizer)).trans hi
  have hau : C.relIndex N ∣ Nat.card (MulAut P) := by
    have h := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rwa [normalizerMonoidHom_ker, ← index, ← relIndex] at h
  have hrel : C.relIndex N ∣ 176 / d := by
    rw [← hmul, Nat.mul_div_cancel _ (Nat.card_pos : 0 < Nat.card (Sylow 5 G))]
    exact relIndex_dvd_of_le_left N P.le_centralizer
  have h480 : Nat.card (MulAut P) ∣ 480 := card_mulAut_prime_square_dvd Nat.prime_five hP
  have hc : N ≤ C := relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes hcop hrel (hau.trans h480))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 5 (hP.symm ▸ (by decide : 5 ∣ 5 ^ 2))
  have hzc : (z : G) ∈ centralizer (N : Set G) := fun x hx =>
    (Subgroup.mem_centralizer_iff.mp (hc hx) z z.property).symm
  have hz1 : z = 1 := Subtype.ext (eq_one_of_centralizes_abelian_sylow_normalizer P htop z.property hzc)
  rw [hz1, orderOf_one] at hz
  contradiction

private theorem order4400_simple_contradiction (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 4400) (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 400) hG (by decide)
  rw [pow_one] at hP
  have h5 := order4400_sylow_five_count G hG hns
  have htest : ∀ k ∈ (400 : ℕ).divisors, k ≡ 1 [MOD 11] → k = 1 ∨ k = 100 := by decide +kernel
  have h11 : Nat.card (Sylow 11 G) = 100 :=
    (htest _ (Nat.mem_divisors.mpr ⟨hi ▸ P.card_dvd_index, by decide⟩)
      (card_sylow_modEq_one 11 G)).resolve_left (false_of_unique_prime_sylow hns P hP)
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 44 := by
    have h := N.card_mul_index
    change Nat.card N * (normalizer (P : Set G)).index = _ at h
    rw [← P.card_eq_index_normalizer, h11, hG] at h
    omega
  let X := Sylow 5 G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  have hf : Function.Injective f := injective_sylow_action_of_simple (by rw [h5]; decide)
  have hX : Fintype.card X = 11 := Nat.card_eq_fintype_card.symm.trans h5
  exact (by decide : ¬ 44 ∣ 11 * (11 - 1))
    (hN ▸ card_normalizer_dvd_of_prime_degree (by decide) hX f hf P.toSubgroup hP)

/-- The nonsolvable subtotal has zero contribution at order 4400. -/
theorem gWith_order4400_nonsolvable_eq_zero : gWith (fun G => ¬ Group.IsSolvable G) 4400 = 0 := by
  have hs (G : FiniteGrp.{0}) (hG : Nat.card G = 4400) : Group.IsSolvable G := by
    refine isSolvable_of_simple_divisor_orders ?_ G hG
    intro H hH hi
    let : IsSimpleGroup H := hi
    by_contra hn
    by_cases he : Nat.card H = 4400
    · exact order4400_simple_contradiction H he hn
    have htest : ∀ n ∈ socleFactoredDivisors 4400, n ≠ 4400 → n ∣ 2200 ∨ impossibleProper n := by
      decide +kernel
    rcases htest _ (socleFactoredDivisors_eq 4400 ▸ Nat.mem_divisors.mpr ⟨hH, by decide⟩) he with h | h
    · exact hn (isSolvable_of_card_dvd_order2200 H h)
    · exact impossibleProper_sound h (sylowNecessary_of_simple H hn)
  have he : {G : FiniteGrp.{0} | Nat.card G = 4400 ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hn⟩
    exact hn (hs G hG)
  simp [gWith, he]

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.gWith_order4400_nonsolvable_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.gWith_order4400_nonsolvable_eq_zero
