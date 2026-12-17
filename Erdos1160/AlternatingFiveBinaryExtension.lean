module

public import Erdos1160.GroupExtensionKernelCount
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import all Erdos1160.AlternatingFiveCentralExtension
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

/-!
# Order-two kernels over the alternating group on five letters

The three nonidentity elements of the Klein four subgroup are conjugate.
Their lifts have the same square because the kernel is central of order two.
Choosing the lift of the third involution as the product of the first two
leaves one parameter in the local factor set.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory Equiv GroupExtension

local notation "C2" => Multiplicative (ZMod 2)

private def conjugatorPerm : Perm (Fin 5) := swap 1 2 * swap 2 3

private def conjugator : A5 :=
  ⟨conjugatorPerm, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    ⟨1, 2, by decide, rfl⟩ ⟨2, 3, by decide, rfl⟩⟩

private theorem conjugate_a_eq_b : conjugator * a * conjugator⁻¹ = b :=
  Subtype.ext (by decide +kernel : conjugatorPerm * aPerm * conjugatorPerm⁻¹ = bPerm)

private theorem conjugate_a_eq_ab : conjugator ^ 2 * a * (conjugator ^ 2)⁻¹ = a * b :=
  Subtype.ext (by decide +kernel : conjugatorPerm ^ 2 * aPerm * (conjugatorPerm ^ 2)⁻¹ = aPerm * bPerm)

private theorem ab_sq : (a * b) * (a * b) = 1 :=
  Subtype.ext (by decide +kernel : (aPerm * bPerm) * (aPerm * bPerm) = 1)

private theorem c2_sq (n : C2) : n ^ 2 = 1 :=
  (by decide +kernel : ∀ n : C2, n ^ 2 = 1) n

private theorem sq_eq_of_same_image {E : Type*} [Group E] (S : GroupExtension C2 E A5)
    {u v : E} (h : S.rightHom u = S.rightHom v) : u ^ 2 = v ^ 2 := by
  have hk : u * v⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨n, hn⟩ := hk
  have hu : u = S.inl n * v := mul_inv_eq_iff_eq_mul.mp hn.symm
  rw [hu, (central_inl S n v).mul_pow, ← map_pow, c2_sq, map_one, one_mul]

private theorem inl_factorSet_diag {E : Type*} [Group E] {S : GroupExtension C2 E A5}
    (s : S.Section) (hs : s 1 = 1) (q : A5) (hq : q * q = 1) :
    S.inl (s.factorSet q q) = (s q) ^ 2 := by
  simpa only [hq, hs, mul_one, pow_two] using factor_mul_lift s q q

private theorem factorSet_diag_eq_of_conjugate {E : Type*} [Group E]
    {S : GroupExtension C2 E A5} (s : S.Section) (hs : s 1 = 1) (q r k : A5)
    (hq : q * q = 1) (hr : r * r = 1) (h : k * q * k⁻¹ = r) :
    s.factorSet q q = s.factorSet r r := by
  have hi : S.rightHom (s k * s q * (s k)⁻¹) = S.rightHom (s r) := by
    simpa only [map_mul, map_inv, Section.rightHom_section] using h
  apply S.inl_injective
  rw [inl_factorSet_diag s hs q hq, inl_factorSet_diag s hs r hr]
  calc
    (s q) ^ 2 = s k * (s q) ^ 2 * (s k)⁻¹ := by
      rw [← inl_factorSet_diag s hs q hq, ← (central_inl S (s.factorSet q q) (s k)).eq,
        mul_assoc, mul_inv_cancel, mul_one]
    _ = (s k * s q * (s k)⁻¹) ^ 2 := by
      simp only [pow_two]
      group
    _ = (s r) ^ 2 := sq_eq_of_same_image S hi

private noncomputable def kleinNormalizedSection {E : Type*} [Group E]
    (S : GroupExtension C2 E A5) : S.Section where
  toFun q := if q = a * b then S.normalizedSection a * S.normalizedSection b
    else S.normalizedSection q
  rightInverse_rightHom q := by
    by_cases h : q = a * b
    · simpa only [ite_eq_left h, map_mul, Section.rightHom_section] using h.symm
    · simp only [ite_eq_right h, Section.rightHom_section]

private theorem kleinNormalizedSection_one {E : Type*} [Group E]
    (S : GroupExtension C2 E A5) : kleinNormalizedSection S 1 = 1 := by
  have h : (1 : A5) ≠ a * b := by decide +kernel
  change (if (1 : A5) = a * b then S.normalizedSection a * S.normalizedSection b
    else S.normalizedSection 1) = 1
  rw [ite_eq_right h, normalizedSection_one]

private theorem kleinNormalizedSection_ab {E : Type*} [Group E]
    (S : GroupExtension C2 E A5) :
    kleinNormalizedSection S (a * b) = kleinNormalizedSection S a * kleinNormalizedSection S b := by
  have ha : a ≠ a * b := by decide +kernel
  have hb : b ≠ a * b := by decide +kernel
  let z := S.normalizedSection a * S.normalizedSection b
  change (if a * b = a * b then z else S.normalizedSection (a * b)) =
    (if a = a * b then z else S.normalizedSection a) *
    (if b = a * b then z else S.normalizedSection b)
  rw [ite_eq_left rfl, ite_eq_right ha, ite_eq_right hb]

private theorem kleinNormalizedSection_code {E : Type*} [Group E]
    (S : GroupExtension C2 E A5) :
    let s := kleinNormalizedSection S
    let q := s.factorSet a a
    localCode s = ![q, q, q, (1 : C2), q] := by
  let s := kleinNormalizedSection S
  have hs : s 1 = 1 := kleinNormalizedSection_one S
  have hc : s (a * b) = s a * s b := kleinNormalizedSection_ab S
  have hbq : s.factorSet b b = s.factorSet a a :=
    (factorSet_diag_eq_of_conjugate s hs a b conjugator aa bb conjugate_a_eq_b).symm
  have hcq : s.factorSet (a * b) (a * b) = s.factorSet a a :=
    (factorSet_diag_eq_of_conjugate s hs a (a * b) (conjugator ^ 2) aa ab_sq conjugate_a_eq_ab).symm
  have hab : s.factorSet a b = 1 := by
    apply S.inl_injective
    have hm := factor_mul_lift s a b
    rw [← hc] at hm
    rw [map_one]
    exact mul_right_cancel (hm.trans (one_mul _).symm)
  have hba : s.factorSet b a = s.factorSet a a := by
    apply S.inl_injective
    let u := s a
    let v := s b
    let d := S.inl (s.factorSet b a)
    have hswap : d * (u * v) = v * u := by
      simpa only [u, v, d, ba, hc] using factor_mul_lift s b a
    have hsq : u ^ 2 * v ^ 2 = 1 := by
      change (s a) ^ 2 * (s b) ^ 2 = 1
      rw [← inl_factorSet_diag s hs a aa, ← inl_factorSet_diag s hs b bb, hbq,
        ← map_mul, ← pow_two, c2_sq, map_one]
    calc
      d = d * (u ^ 2 * v ^ 2) := by rw [hsq, mul_one]
      _ = (d * u) * (u * v) * v := by
        simp only [pow_two]
        group
      _ = u * (d * (u * v)) * v := by
        rw [(central_inl S (s.factorSet b a) u).eq, mul_assoc u d (u * v)]
      _ = (u * v) ^ 2 := by
        rw [hswap, pow_two]
        group
      _ = S.inl (s.factorSet a a) := by
        change (s a * s b) ^ 2 = _
        rw [← hc, ← inl_factorSet_diag s hs (a * b) ab_sq, hcq]
  change localCode s = ![s.factorSet a a, s.factorSet a a, s.factorSet a a, (1 : C2), s.factorSet a a]
  funext i
  fin_cases i
  · rfl
  · exact hbq
  · exact hcq
  · exact hab
  · exact hba

/-- At most two isomorphism classes of groups of order 120 have an order-two
kernel with alternating quotient on five letters. -/
theorem gWith_alternatingFive_extensionOfKernelOrder_two_le_two :
    gWith (ExtensionOfKernelOrder 2 (alternatingGroup (Fin 5))) 120 ≤ 2 := by
  classical
  let X := classesWith (ExtensionOfKernelOrder 2 A5) 120
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, Nonempty (GroupExtension C2 E A5) ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, N, hN, ⟨S⟩⟩, hE⟩ := x.property
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨E, ⟨changeKernel (mulEquivOfPrimeCardEq c2_card hN) S⟩, hE⟩
  let E (x : X) := (hrep x).choose
  let S (x : X) : GroupExtension C2 (E x) A5 := (hrep x).choose_spec.1.some
  let code (x : X) := (kleinNormalizedSection (S x)).factorSet a a
  have hinj : Function.Injective code := by
    intro x y hxy
    have hpow (n : C2) : n ^ klein.index = n := by
      rw [klein_index]
      exact (by decide +kernel : ∀ n : C2, n ^ 15 = n) n
    have hlocal : localCode (kleinNormalizedSection (S x)) = localCode (kleinNormalizedSection (S y)) := by
      rw [kleinNormalizedSection_code, kleinNormalizedSection_code]
      change (![code x, code x, code x, (1 : C2), code x] : Fin 5 → C2) =
        ![code y, code y, code y, (1 : C2), code y]
      rw [hxy]
    have hs := kleinNormalizedSection_one (S x)
    have ht := kleinNormalizedSection_one (S y)
    have he := Section.mulEquiv_of_same_central_data_on_subgroup
      (kleinNormalizedSection (S x)) (kleinNormalizedSection (S y)) hs ht
      (central_inl (S x)) (central_inl (S y)) klein hpow
      (factors_eq_of_localCode _ _ hs ht (central_inl (S x)) (central_inl (S y)) hlocal)
    apply Subtype.ext
    exact (hrep x).choose_spec.2.symm.trans (((cls_eq_iff _ _).2 he).trans (hrep y).choose_spec.2)
  change Nat.card X ≤ 2
  exact (Nat.card_le_card_of_injective code hinj).trans_eq c2_card

end Erdos1160

/--
info: 'Erdos1160.gWith_alternatingFive_extensionOfKernelOrder_two_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_alternatingFive_extensionOfKernelOrder_two_le_two
