module

public import Erdos1160.FullIndexPrimeSylowCount

import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.BinaryFrattiniOddActions
import Erdos1160.OrderFiftySix
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-!
# Groups of order 280

If the Sylow five subgroup is nonnormal, transfer gives a normal
complement of order 56. A characteristic Sylow subgroup of the
complement rules out a nontrivial order-five action.
-/

@[expose] public section

open CategoryTheory MulAction

namespace Erdos1160

private theorem five_automorphism_fixes_characteristic
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Characteristic]
    (hN : ¬ 5 ∣ Nat.card (MulAut N)) (a : MulAut G) (ha : a ^ 5 = 1) :
    N ≤ FixedPoints.subgroup (Subgroup.zpowers a) G := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let f := MulAut.characteristic N
  have hfa : f a ^ 5 = 1 := by rw [← map_pow, ha, map_one]
  have hfix : f a = 1 := by
    by_contra h
    exact hN (orderOf_eq_prime hfa h ▸ orderOf_dvd_natCard (f a))
  intro x hx
  rw [FixedPoints.mem_subgroup]
  intro b
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp b.property
  change (b : MulAut G) x = x
  have hx' : a x = x := congrArg Subtype.val (DFunLike.congr_fun hfix (⟨x, hx⟩ : N))
  rw [← hi]
  exact mem_fixedBy_zpow (show x ∈ fixedBy G a from hx') i

/-- Groups of order 56 admit no automorphism of order five. -/
theorem orderOf_mulAut_ne_five_of_card_fifty_six (G : FiniteGrp.{0})
    (hG : Nat.card G = 56) (a : MulAut G) : orderOf a ≠ 5 := by
  intro ha
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A := Subgroup.zpowers a
  let F := FixedPoints.subgroup A G
  have hA : Nat.card A = 5 := (Nat.card_zpowers a).trans ha
  have hP : IsPGroup 5 A := IsPGroup.of_card (n := 1) (by simpa using hA)
  have hmod := hP.card_modEq_card_fixedPoints G
  change Nat.card G % 5 = Nat.card F % 5 at hmod
  rw [hG] at hmod
  have hdiv : Nat.card F ∣ 56 := hG ▸ F.card_subgroup_dvd_card
  have hle : Nat.card F ≤ 56 := Nat.le_of_dvd (by decide) hdiv
  have hcases : Nat.card F = 1 ∨ Nat.card F = 56 := by
    have h : ∀ k : Fin 57, (k : ℕ) ∣ 56 → 56 % 5 = (k : ℕ) % 5 →
        (k : ℕ) = 1 ∨ (k : ℕ) = 56 := by decide +kernel
    exact h ⟨_, Nat.lt_succ_of_le hle⟩ hdiv hmod
  have hF : Nat.card F = 1 := hcases.resolve_right fun hn => by
    have htop : F = ⊤ := F.eq_top_of_le_card (hG.trans hn.symm).le
    have ha1 : a = 1 := MulEquiv.ext fun x => by
      have hx : x ∈ F := htop ▸ Subgroup.mem_top x
      exact (FixedPoints.mem_subgroup A G x).mp hx ⟨a, Subgroup.mem_zpowers a⟩
    simp [ha1] at ha
  have hap : a ^ 5 = 1 := ha ▸ pow_orderOf_eq_one a
  rcases order_fifty_six_has_normal_sylow G hG with ⟨P, hPn, hPcard⟩ | ⟨P, hPn⟩
  · let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    let S : Sylow 7 G := Sylow.ofCard P (by rw [hPcard, hG]; decide +kernel)
    let : P.Characteristic := S.characteristic_of_normal hPn
    let : IsCyclic P := isCyclic_of_prime_card hPcard
    have hAut : ¬ 5 ∣ Nat.card (MulAut P) := by
      rw [IsCyclic.card_mulAut, hPcard]
      decide +kernel
    have h := Subgroup.card_le_of_le (five_automorphism_fixes_characteristic P hAut a hap)
    rw [hPcard, hF] at h
    omega
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hPcard : Nat.card P = 8 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 7) hG (by decide)).1
    let : (P : Subgroup G).Characteristic := P.characteristic_of_normal hPn
    have h := Subgroup.card_le_of_le (five_automorphism_fixes_characteristic (P : Subgroup G)
      (five_not_dvd_card_mulAut_order_eight hPcard) a hap)
    rw [show Nat.card (P : Subgroup G) = 8 from hPcard, hF] at h
    omega

/-- There are at most 2850 isomorphism classes of groups of order 280. -/
theorem g_two_hundred_eighty_le : g 280 ≤ 2850 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let C := FiniteGrp.of (CyclicPrime 5)
  let P (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 56 ∧ HasSplitPresentation N C E
  let A := classesWith (HasNormalPrime 5) 280
  let B := classesWith P 280
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 280} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases prime_sylow_normal_or_full_index_split Nat.prime_five (m := 56) (by decide)
      (full_index_count_of_finite (by decide) (by decide +kernel)) G hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 56 * g 56 := normal_prime_classes_le 5 56 (by decide)
  have hB : B.ncard ≤ g 56 * 1 := by
    apply gWith_split_le_of_fixed_complement_bound
    intro N hN
    apply gWith_split_le_of_representatives N C 280 1
    refine ⟨Unit, inferInstance, (fun _ => 1), (by simp), ?_⟩
    intro φ
    have hφ : φ = 1 := MonoidHom.ext fun x => by
      change φ x = 1
      by_contra h
      have hC : Nat.card C = 5 := by change Nat.card (CyclicPrime 5) = 5; simp [CyclicPrime]
      have hx : x ^ 5 = 1 := hC ▸ pow_card_eq_one' (x := x)
      have hp : φ x ^ 5 = 1 := by rw [← map_pow, hx, map_one]
      exact orderOf_mulAut_ne_five_of_card_fifty_six N hN (φ x) (orderOf_eq_prime hp h)
    subst φ
    exact ⟨(), ⟨MulEquiv.refl _⟩⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 56 * g 56 + g 56 * 1 := Nat.add_le_add hA hB
    _ ≤ 2850 := Nat.add_le_add (Nat.mul_le_mul_left _ g_fifty_six_le_fifty)
      (Nat.mul_le_mul_right _ g_fifty_six_le_fifty)

/-- info: 'Erdos1160.g_two_hundred_eighty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_two_hundred_eighty_le

end Erdos1160
