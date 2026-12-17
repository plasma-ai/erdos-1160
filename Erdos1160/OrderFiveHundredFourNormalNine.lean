module

public import Erdos1160.OrderFiftySix
public import Erdos1160.PrimeSquareAutOrder
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.SplitActionCount

/-!
# Groups of order 504 with a normal Sylow three subgroup

A normal subgroup of order nine has a complement of order fifty-six.
Actions on the kernel have two-power image and are determined by their
restriction to a Sylow two subgroup of the complement.
-/

@[expose] public section

open CategoryTheory SemidirectProduct
open scoped Pointwise

namespace Erdos1160

private theorem split_order_five_hundred_four_normal_nine_le
    (N Q : FiniteGrp.{0}) (hN : Nat.card N = 9) (hQ : Nat.card Q = 56) :
    gWith (HasSplitPresentation N Q) 504 ≤ 16 ^ 3 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N) := default
  let P : Sylow 2 Q := default
  let R : Sylow 7 Q := default
  have hP : Nat.card P = 8 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 7) hQ (by decide)).1
  have hR : Nat.card R = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 8) hQ (by decide)).1
  have hAut : Nat.card (MulAut N) ∣ 48 := card_mulAut_prime_square_dvd Nat.prime_three hN
  have hS : Nat.card S ∣ 16 := by
    have h := card_sylow_mulAut_prime_square_dvd Nat.prime_three hN S
    change Nat.card S ∣ 2 ^ (48 : ℕ).factorization 2 at h
    have hFact : (2 : ℕ) ^ (48 : ℕ).factorization 2 = 16 := by decide +kernel
    exact hFact ▸ h
  let K : Subgroup Q := (P : Subgroup Q) ⊔ (R : Subgroup Q)
  have h8 : 8 ∣ Nat.card K := hP ▸ Subgroup.card_dvd_of_le le_sup_left
  have h7 : 7 ∣ Nat.card K := hR ▸ Subgroup.card_dvd_of_le le_sup_right
  have h56 : 56 ∣ Nat.card K := Nat.lcm_dvd h8 h7
  have hK : K = ⊤ := K.eq_top_of_card_eq (Nat.dvd_antisymm K.card_subgroup_dvd_card (hQ ▸ h56))
  have hgen : Subgroup.closure ((P : Set Q) ∪ (R : Set Q)) = ⊤ := by
    rw [Subgroup.closure_union]
    change Subgroup.closure ((P : Subgroup Q) : Set Q) ⊔
      Subgroup.closure ((R : Subgroup Q) : Set Q) = ⊤
    simpa only [Subgroup.closure_eq] using hK
  let : Finite (Q →* S) := Finite.of_injective
    (fun f : Q →* S => (f : Q → S)) DFunLike.coe_injective
  let : Finite (P →* S) := Finite.of_injective
    (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  have hkill (φ : Q →* S) {x : Q} (hx : x ∈ (R : Subgroup Q)) : φ x = 1 := by
    have h7 : orderOf (φ x) ∣ 7 := (orderOf_map_dvd φ x).trans
      (hR ▸ (R : Subgroup Q).orderOf_dvd_natCard hx)
    have h16 : orderOf (φ x) ∣ 16 := (orderOf_dvd_natCard (φ x)).trans hS
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide) h7 h16)
  let restrict (φ : Q →* S) : P →* S := φ.comp (P : Subgroup Q).subtype
  have hrestrict : Function.Injective restrict := by
    intro φ ψ h
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro x hx
    rcases hx with hx | hx
    · exact DFunLike.congr_fun h ⟨x, hx⟩
    · exact (hkill φ hx).trans (hkill ψ hx).symm
  have hsize : Nat.card (Q →* S) ≤ 16 ^ 3 := calc
    _ ≤ Nat.card (P →* S) := Nat.card_le_card_of_injective restrict hrestrict
    _ ≤ Nat.card S ^ Group.rank P := card_monoidHom_le_card_pow_rank
    _ ≤ 16 ^ Group.rank P := Nat.pow_le_pow_left (Nat.le_of_dvd (by decide) hS) _
    _ ≤ 16 ^ 3 := Nat.pow_le_pow_right (by decide) (rank_le_of_card_two_pow P (a := 3) hP)
  apply gWith_split_le_of_representatives N Q 504 (16 ^ 3)
  refine ⟨Q →* S, inferInstance, S.toSubgroup.subtype.comp, hsize, ?_⟩
  intro φ
  have h8 : Nat.card φ.range ∣ 8 := by
    have hd56 : Nat.card φ.range ∣ 56 := hQ ▸ Subgroup.card_range_dvd φ
    have hd := Nat.dvd_gcd hd56 (φ.range.card_subgroup_dvd_card.trans hAut)
    have hGcd : Nat.gcd 56 48 = 8 := by decide
    exact hGcd ▸ hd
  have hr : IsPGroup 2 φ.range := IsPGroup.of_card_dvd_pow (n := 3) h8
  obtain ⟨T, hT⟩ := hr.exists_le_sylow
  obtain ⟨e, he⟩ := MulAction.exists_smul_eq (MulAut N) T S
  have hmap := congrArg (fun U : Sylow 2 (MulAut N) => (U : Subgroup (MulAut N))) he
  rw [Sylow.coe_subgroup_smul] at hmap
  let χ := (MulAut.conj e).toMonoidHom.comp φ
  have hχ : χ.range ≤ S := by
    change ((MulAut.conj e).toMonoidHom.comp φ).range ≤ S
    rw [MonoidHom.range_comp]
    change T.toSubgroup.map (MulAut.conj e).toMonoidHom = S.toSubgroup at hmap
    exact hmap ▸ Subgroup.map_mono hT
  let ψ := χ.codRestrict S (fun x => hχ ⟨x, rfl⟩)
  have hψ : S.toSubgroup.subtype.comp ψ = χ := MonoidHom.ext fun _ => rfl
  refine ⟨ψ, ⟨?_⟩⟩
  rw [hψ]
  exact SemidirectProduct.congr' (φ₁ := φ) e (MulEquiv.refl Q)

/-- At most 409,600 isomorphism classes of groups of order 504 have a normal
subgroup of order nine. -/
theorem gWith_normal_nine_order_five_hundred_four_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 504 ≤ 409600 := by
  let A (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  let B (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 9 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 56 ∧ True ∧ HasSplitPresentation N Q G
  have hcover : classesWith A 504 ⊆ classesWith B 504 := by
    rintro _ ⟨G, ⟨hG, N, hnormal, hN⟩, rfl⟩
    let : N.Normal := hnormal
    have hindex : N.index = 56 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hindex]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    exact ⟨G, ⟨hG, FiniteGrp.of N, hN, FiniteGrp.of Q,
      hQ.symm.index_eq_card.symm.trans hindex, trivial,
      ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩⟩, rfl⟩
  have hB := gWith_split_le_of_kernel_and_complement_bounds 9 56 504 (16 ^ 3) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => split_order_five_hundred_four_normal_nine_le N Q hN hQ)
  have h9 : g 9 = 2 := g_prime_sq Nat.prime_three
  calc
    _ ≤ gWith B 504 := Set.ncard_le_ncard hcover (classesWith_finite B 504)
    _ ≤ g 9 * (g 56 * 16 ^ 3) := hB
    _ ≤ 409600 := by
      rw [h9]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (16 ^ 3) g_fifty_six_le_fifty)

end Erdos1160

/-- info: 'Erdos1160.gWith_normal_nine_order_five_hundred_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_nine_order_five_hundred_four_le
