module

public import Erdos1160.GroupExtensionKernelCount
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Erdos1160.AlternatingFourOddKernelLifts
import Erdos1160.AlternatingFourOddKernelDecoder
import Erdos1160.CoprimeSylowAutomorphismProduct
import Erdos1160.OddNilpotentAut
import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.FullIndexPrimeSylowCount

/-! # Counting alternating-four extensions of odd kernels -/

@[expose] public section

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8000

namespace Erdos1160

private abbrev A4 := alternatingGroup (Fin 4)
private abbrev V4 := alternatingGroup.kleinFour (Fin 4)

private theorem exists_alternating_four_coordinates :
    ∃ (c : A4) (v w : V4), c ^ 3 = 1 ∧ v ^ 2 = 1 ∧
      (w : A4) = c * v * c⁻¹ ∧ Subgroup.closure ({v, w} : Set V4) = ⊤ ∧
      Function.Bijective (fun x : V4 × Fin 3 => c ^ x.2.val * x.1.val) := by
  let B (x : A4) := x ^ 2 = 1
  have hB (x : A4) : x ∈ V4 ↔ B x := by
    constructor
    · intro hx
      let v : V4 := ⟨x, hx⟩
      have h := Monoid.pow_exponent_eq_one v
      rw [alternatingGroup.exponent_kleinFour_of_card_eq_four (by simp)] at h
      exact congrArg Subtype.val h
    · intro hx
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hpow : IsPGroup 2 (Subgroup.zpowers x) := IsPGroup.of_card_dvd_pow (n := 1) (by
        rw [Nat.card_zpowers, pow_one]
        exact orderOf_dvd_of_pow_eq_one hx)
      obtain ⟨P, hp⟩ := hpow.exists_le_sylow
      change x ∈ alternatingGroup.kleinFour (Fin 4)
      rw [← alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four (by simp) P]
      exact hp (Subgroup.mem_zpowers x)
  have he : ∃ c v : A4, c ^ 3 = 1 ∧ v ^ 2 = 1 ∧ B v ∧ B (c * v * c⁻¹) ∧
      (∀ x : A4, B x → x = 1 ∨ x = v ∨ x = c * v * c⁻¹ ∨ x = v * (c * v * c⁻¹)) ∧
      ∀ x : A4, ∃ y : A4, B y ∧ ∃ i : Fin 3, c ^ i.val * y = x := by
    dsimp only [B]
    decide +kernel
  classical
  obtain ⟨c, v, hc, hv, hvB, hwB, hgen, hpack⟩ := he
  let v' : V4 := ⟨v, (hB v).mpr hvB⟩
  let w : V4 := ⟨c * v * c⁻¹, (hB _).mpr hwB⟩
  refine ⟨c, v', w, hc, Subtype.ext hv, rfl, ?_, ?_⟩
  · let H := Subgroup.closure ({v', w} : Set V4)
    have hva : v' ∈ H := Subgroup.subset_closure (by simp)
    have hwa : w ∈ H := Subgroup.subset_closure (by simp)
    apply top_unique
    intro x _
    change x ∈ H
    rcases hgen x ((hB x).mp x.property) with h | h | h | h
    · exact (show x = 1 from Subtype.ext h) ▸ H.one_mem
    · rw [show x = v' from Subtype.ext h]; exact hva
    · rw [show x = w from Subtype.ext h]; exact hwa
    · exact (show x = v' * w from Subtype.ext h) ▸ H.mul_mem hva hwa
  · apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro x
      obtain ⟨y, hy, i, hi⟩ := hpack x
      exact ⟨(⟨y, (hB y).mpr hy⟩, i), hi⟩
    · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fin,
        alternatingGroup.kleinFour_card_of_card_eq_four (by simp),
        alternatingGroup.card_of_card_eq_four (by simp)]

/-- An odd-kernel extension of the alternating group on four letters is
determined by two kernel automorphisms and the cube of a lift of a three-cycle.
The involution action can be taken in one Sylow two subgroup. -/
theorem gWith_alternating_four_odd_kernel_le (K : Type) [Group K] [Finite K]
    (ho : Odd (Nat.card K)) (R : Sylow 2 (MulAut K)) :
    gWith (fun E => Nonempty (GroupExtension K E (alternatingGroup (Fin 4)))) (Nat.card K * 12) ≤
      Nat.card R * Nat.card (MulAut K) * Nat.card K := by
  classical
  obtain ⟨c, v, w, hc, hv, hw, hgen, hpack⟩ := exists_alternating_four_coordinates
  let X := classesWith (fun E => Nonempty (GroupExtension K E A4)) (Nat.card K * 12)
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (S : GroupExtension K E A4), cls E = x.val := by
    obtain ⟨E, ⟨_, ⟨S⟩⟩, hcls⟩ := x.property
    exact ⟨E, S, hcls⟩
  choose E extn hcls using hrep
  choose S a t ha ht hn hR using fun x : X =>
    exists_alternating_four_odd_kernel_lifts (extn x) ho v hv c R
  have hcube (x : X) : ∃ k : K, (S x).inl k = t x ^ 3 := by
    apply MonoidHom.mem_range.mp
    rw [(S x).range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow, ht, hc]
  choose k hk using hcube
  let code (x : X) : (R × MulAut K) × K :=
    ((⟨(S x).conjAct (a x v), hR x⟩, (S x).conjAct (t x)), k x)
  have hinj : Function.Injective code := by
    intro x y h
    have hact := congrArg (fun z : (R × MulAut K) × K => (z.1.1 : MulAut K)) h
    have htact := congrArg (fun z : (R × MulAut K) × K => z.1.2) h
    have hkxy : k x = k y := congrArg Prod.snd h
    have he := nonempty_mulEquiv_of_cube_normalizer_data V4 c hpack v w hw hgen
      (S x) (S y) (a x) (a y) (ha x) (ha y) (t x) (t y) (ht x) (ht y) (hn x) (hn y)
      hact htact (k x) (hk x) (by rw [hkxy, hk])
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).mpr he).trans (hcls y)))
  let : Finite (MulAut K) := Finite.of_injective (fun e : MulAut K => (e : K → K)) DFunLike.coe_injective
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ((R × MulAut K) × K) := Nat.card_le_card_of_injective code hinj
    _ = _ := by rw [Nat.card_prod, Nat.card_prod]

/-- Summing the alternating-four extension bound over odd kernels of the
same order costs one copy of the uniform budget per kernel class. -/
theorem gWith_alternating_four_extensionOfKernelOrder_le {k B : ℕ} (ho : Odd k)
    (hB : ∀ K : FiniteGrp.{0}, Nat.card K = k → ∃ R : Sylow 2 (MulAut K),
      Nat.card R * Nat.card (MulAut K) * k ≤ B) :
    gWith (ExtensionOfKernelOrder k (alternatingGroup (Fin 4))) (k * 12) ≤ g k * B := by
  apply gWith_by_kernel_le (fun K E => Nonempty (GroupExtension K E (alternatingGroup (Fin 4))))
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro K hK
    obtain ⟨R, hR⟩ := hB K hK
    have h := gWith_alternating_four_odd_kernel_le K (hK ▸ ho) R
    rw [hK] at h
    exact h.trans hR

/-- For odd kernel order k, the alternating-four quotient costs at most
k to the power Omega(k) + 3 per kernel isomorphism class. -/
theorem gWith_alternating_four_odd_kernel_order_le {k : ℕ} (ho : Odd k) :
    gWith (ExtensionOfKernelOrder k (alternatingGroup (Fin 4))) (k * 12) ≤
      g k * k ^ (k.primeFactorsList.length + 3) := by
  apply gWith_alternating_four_extensionOfKernelOrder_le ho
  intro K hK
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R : Sylow 2 (MulAut K) := default
  have hoK : Odd (Nat.card K) := hK.symm ▸ ho
  have hR : Nat.card R ≤ k ^ 2 := by
    have h := card_sylow_mulAut_le_prod_of_not_dvd_card hoK.not_two_dvd_nat R
      (fun p => (p ^ (Nat.card K).factorization p) ^ 2) (by
        intro p hp P T
        let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
        let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
        rw [← P.card_eq_multiplicity]
        exact card_sylow_two_mulAut_odd_nilpotent_le (hoK.of_dvd_nat P.card_subgroup_dvd_card) T)
    rw [Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := K)).ne', hK] at h
    exact h
  have hAut : Nat.card (MulAut K) ≤ k ^ k.primeFactorsList.length := by
    have h := (card_mulAut_le_card_pow_rank K).trans
      (Nat.pow_le_pow_right Nat.card_pos (rank_le_prime_factor_length K))
    simpa only [hK] using h
  exact ⟨R, (Nat.mul_le_mul_right k (Nat.mul_le_mul hR hAut)).trans_eq (by ring)⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_alternating_four_odd_kernel_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_alternating_four_odd_kernel_le

/-- info: 'Erdos1160.gWith_alternating_four_extensionOfKernelOrder_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_alternating_four_extensionOfKernelOrder_le

/-- info: 'Erdos1160.gWith_alternating_four_odd_kernel_order_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_alternating_four_odd_kernel_order_le
