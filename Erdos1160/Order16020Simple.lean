module

public import Erdos1160.PrimeNormalizerInvolution
public import Erdos1160.Definitions
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order1980Simple
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup Equiv MulAction

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192 in
private theorem false_of_simple_order16020 {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 16020) : False := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 89) := ⟨by decide⟩
  have hns : ¬ Group.IsSolvable G := by
    intro h
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
    have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ (by decide : 2 ∣ 16020))
    rw [hG] at h
    omega
  let P : Sylow 5 G := default
  obtain ⟨hP,hN5,hr,hcond⟩ := actual_incidence_conditions 3 (by decide : 2 < 16020) hG
    (by decide : 16020 = 5 * 3204) (by decide) hns P
  have h5t : ∀ r ∈ (3204 : ℕ).divisors, primeSylowIncidenceConditions 3 16020 5 r → r = 801 := by decide +kernel
  rw [h5t _ hr hcond] at hN5
  have hsq (x : G) (hx : x ^ 4 = 1) : x ^ 2 = 1 := by
    have he : orderOf x ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hx
    have h4 : orderOf x ≠ 4 := by
      intro hx4
      let T : Sylow 2 G := Sylow.ofCard (zpowers x) (by rw [Nat.card_zpowers,hx4,hG];decide +kernel)
      obtain ⟨hT,hI⟩ := sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 4005) hG (by decide)
      have hcyc : IsCyclic T := isCyclic_zpowers x
      have hcent := hcyc.normalizer_le_centralizer (by rw [hG];decide)
      exact noncentral_sylow_normalizer_of_simple T (by omega) (by omega) hcent
    apply orderOf_dvd_iff_pow_eq_one.mp
    have ht : ∀ d ∈ (4 : ℕ).divisors, d ≠ 4 → d ∣ 2 := by decide
    exact ht _ (Nat.mem_divisors.mpr ⟨he,by decide⟩) h4
  obtain ⟨t,htne,ht2,htP⟩ := exists_involution_centralizing_prime_subgroup_of_four_dvd_card_normalizer
    Nat.prime_five P.toSubgroup hP (by change 4 ∣ Nat.card (normalizer (P : Set G)); rw [hN5];decide) hsq
  let X := Sylow 89 G
  let : Fintype X := Fintype.ofFinite _
  let Q : Sylow 89 G := default
  obtain ⟨_,_,hr,hcond⟩ := actual_incidence_conditions 3 (by decide : 2 < 16020) hG
    (by decide : 16020 = 89 * 180) (by decide) hns Q
  have h89t : ∀ r ∈ (180 : ℕ).divisors, primeSylowIncidenceConditions 3 16020 89 r → r = 90 := by decide +kernel
  have hn := h89t _ hr hcond
  let F := fixedBy X t
  let f := MulAction.toPermHom G X
  have hs := sign_eq_one_of_simple_of_two_lt_card (G := G) (by rw [hG];decide) f t
  have heven := card_fixedPoints_modEq_four_of_sign_eq_one (f t) (by rw [← map_pow,ht2,map_one]) hs
  have hm : Nat.card F ≡ Nat.card X [MOD 4] := by
    change Nat.card (Function.fixedPoints (f t)) ≡ Nat.card X [MOD 4]
    simpa only [Nat.card_eq_fintype_card] using heven
  change Nat.card F % 4 = Nat.card (Sylow 89 G) % 4 at hm
  rw [hn] at hm
  have hpos : 0 < Nat.card F := by omega
  obtain ⟨z⟩ := (Nat.card_pos_iff.mp hpos).1
  have hfix : t ∈ normalizer (z.val : Set G) := Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp z.property)
  have hQ : Nat.card z.val = 89 :=
    (sylow_card_index_of_card_eq_prime_pow_mul z.val (a := 1) (k := 180) hG (by decide)).1
  have htwo : Nat.card F = 2 := by
    rcases involution_centralizes_or_inverts_prime_subgroup z.val.toSubgroup hQ ht2 hfix with hc | hi
    · have hu := card_fixedBy_sylow_modEq_one_of_centralizes z.val hQ hc
      have hlt := order1040_simple_fixedBy_sylow_lt (p := 89) htne (by rw [hn];decide)
      rw [hn] at hlt
      change Nat.card F < 90 at hlt
      change Nat.card F % 89 = 1 % 89 at hu
      omega
    · have hle := card_fixedBy_sylow_le_of_inverts z.val hQ (by decide) hi
      change Nat.card F ≤ 1 + (Nat.card (Sylow 89 G) - 1) / 89 at hle
      rw [hn] at hle
      omega
  let : MulAction P F :=
    { smul := fun a q => ⟨(a.val : G) • q.val, mem_fixedBy.mpr (by
        have hcomm := mem_centralizer_iff.mp htP a.val a.property
        change t • (a.val • q.val) = a.val • q.val
        rw [← mul_smul,← hcomm,mul_smul,mem_fixedBy.mp q.property])⟩
      one_smul := fun q => Subtype.ext (one_smul G q.val)
      mul_smul := fun a b q => Subtype.ext (mul_smul a.val b.val q.val) }
  have hmod := P.isPGroup'.card_modEq_card_fixedPoints F
  change Nat.card F % 5 = Nat.card (fixedPoints P F) % 5 at hmod
  rw [htwo] at hmod
  have hxpos : 0 < Nat.card (fixedPoints P F) := by omega
  obtain ⟨v⟩ := (Nat.card_pos_iff.mp hxpos).1
  have hPN : P.toSubgroup ≤ normalizer (v.val.val : Set G) := by
    intro a ha
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun z : F => z.val) ((mem_fixedPoints.mp v.property) (⟨a,ha⟩ : P))
  have hdiv := card_dvd_of_le hPN
  have hcar := (normalizer (v.val.val : Set G)).card_mul_index
  rw [← v.val.val.card_eq_index_normalizer,hn,hG] at hcar
  have hv : Nat.card (normalizer (v.val.val : Set G)) = 178 := by omega
  rw [hP,hv] at hdiv
  exact (by decide : ¬ 5 ∣ 178) hdiv

theorem gWith_order16020_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 16020 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 16020 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hi⟩
    let : IsSimpleGroup G := hi
    exact false_of_simple_order16020 hG
  simp [gWith,he]

end Erdos1160.SeedFourteen
