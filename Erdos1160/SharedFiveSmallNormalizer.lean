module

public import Erdos1160.TwiceOddPrimeSquareSylow
public import Erdos1160.SimpleAbelianSylowTransfer
public import Erdos1160.SharedPrimeSquareIntersection

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

variable {G : Type} [Group G] [Finite G]
local instance sharedFiveSmallNormalizerPrime5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance sharedFiveSmallNormalizerPrime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Two different Sylow subgroups of order twenty-five cannot lie together
in any proper subgroup of a group of order three hundred, or at order 450. -/
theorem false_of_two_sylow_five_small_overgroup {P Q : Sylow 5 G} (hP : Nat.card P = 25)
    (hne : P ≠ Q) (K : Subgroup G) (hPK : P.toSubgroup ≤ K) (hQK : Q.toSubgroup ≤ K)
    (hc : (Nat.card K ∣ 300 ∧ Nat.card K < 300) ∨ Nat.card K = 450 ∨ Nat.card K = 1350) : False := by
  let A := P.subtype hPK
  let B := Q.subtype hQK
  have hA : Nat.card A = 25 := (Nat.card_congr (subgroupOfEquivOfLe hPK).toEquiv).trans hP
  have h25 := card_dvd_of_le hPK
  rw [hP] at h25
  have hone : Nat.card (Sylow 5 K) = 1 := by
    rcases hc with ⟨hd,hlt⟩ | h450 | h1350
    · have ht : ∀ d ∈ (300 : ℕ).divisors, 25 ∣ d → d < 300 →
          d = 150 ∨ (∀ a ∈ (d / 25).divisors, a ≡ 1 [MOD 5] → a = 1) := by decide +kernel
      rcases ht _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) h25 hlt with h | h
      · exact prime_square_sylow_count_one_of_twice_odd (p := 5) (m := 3) (k := 75) h
          (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      · have hi : A.index = Nat.card K / 25 := by rw [Subgroup.index_eq_card_div,hA]
        exact h _ (Nat.mem_divisors.mpr ⟨hi ▸ A.card_dvd_index,hi ▸ A.toSubgroup.index_ne_zero_of_finite⟩)
          (card_sylow_modEq_one 5 K)
    · exact prime_square_sylow_count_one_of_twice_odd (p := 5) (m := 9) (k := 225) h450
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact prime_square_sylow_count_one_of_twice_odd (p := 5) (m := 27) (k := 675) h1350
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let : Subsingleton (Sylow 5 K) := Finite.card_le_one_iff_subsingleton.mp hone.le
  exact hne (Sylow.subtype_injective (Subsingleton.elim A B))

theorem false_of_shared_five_line_inverting_normalizer [IsSimpleGroup G]
    (P Q : Sylow 5 G) (hP : Nat.card P = 25) (hQ : Nat.card Q = 25) (hproper : P.toSubgroup ≠ ⊤)
    (hne : P ≠ Q) (hN : Nat.card (normalizer (P : Set G)) = 50)
    (hR : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 5)
    (hH : Nat.card (normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) : Set G)) ∣ 300) : False := by
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  let C := centralizer (R : Set G)
  let N := normalizer (P : Set G)
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hP
  let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hQ
  have hPC : P.toSubgroup ≤ C := le_centralizer_iff.mp ((show R ≤ P.toSubgroup from inf_le_left).trans P.le_centralizer)
  have hQC : Q.toSubgroup ≤ C := le_centralizer_iff.mp ((show R ≤ Q.toSubgroup from inf_le_right).trans Q.le_centralizer)
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (hN ▸ (by decide : 2 ∣ 50))
  let t : G := u.val
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe u).trans hu
  have htP : t ∉ P := by
    intro h
    exact (by decide : ¬2 ∣ 25) (ht ▸ hP ▸ P.toSubgroup.orderOf_dvd_natCard h)
  have htt : t * t = 1 := by rw [← pow_two,← ht,pow_orderOf_eq_one]
  have hinv {z : G} (hz : z ∈ P) :=
    sylow_abelian_normalizer_involution_inverts P hproper (hP ▸ hN) u.property htP htt hz
  have htH : t ∈ H := by
    apply mem_normalizer_iff.mpr
    intro z
    constructor
    · intro hz
      rw [hinv (show z ∈ P from (show R ≤ P.toSubgroup from inf_le_left) hz)]
      exact R.inv_mem hz
    · intro hz
      have hmem := R.inv_mem hz
      have hh := hinv (show t*z*t⁻¹ ∈ P from (show R ≤ P.toSubgroup from inf_le_left) hz)
      have he : t * (t*z*t⁻¹) * t⁻¹ = z := by
        calc
          _ = (t*t)*z*(t*t)⁻¹ := by group
          _ = _ := by rw [htt,one_mul,inv_one,mul_one]
      rwa [← hh,he] at hmem
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := R) 5 (hR ▸ (by decide : 5 ∣ 5))
  have htC : t ∉ C := by
    intro hc
    have he := hinv (show (v : G) ∈ P from v.property.1)
    have hcom := (mem_centralizer_iff.mp hc (v : G) v.property).symm
    have hin : (v : G) = (v : G)⁻¹ := (mul_inv_eq_iff_eq_mul.mpr hcom).symm.trans he
    have hs : (v : G) ^ 2 = 1 := by rw [pow_two,← eq_inv_iff_mul_eq_one]; exact hin
    exact (by decide : ¬5 ∣ 2) (((Subgroup.orderOf_coe v).trans hv) ▸ orderOf_dvd_of_pow_eq_one hs)
  have hCH : C < H := lt_of_le_of_ne (centralizer_le_normalizer _) (fun he => htC (he ▸ htH))
  have hlt := card_lt_of_lt hCH
  exact false_of_two_sylow_five_small_overgroup hP hne C hPC hQC (Or.inl
    ⟨(card_dvd_of_le hCH.le).trans hH,hlt.trans_le (Nat.le_of_dvd (by decide) hH)⟩)

end Erdos1160.SeedFourteen
