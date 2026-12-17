module

public import Erdos1160.FrattiniInvolutionLift
public import Erdos1160.InvolutionGeneratorExtensionCount
public import Erdos1160.GroupExtensionKernelCount
public import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases

/-!
# A prime-order generator in extension counts

A generator satisfying `z ^ p = 1` for prime `p` lifts with the same
relation when `p` is coprime to the kernel order. Changing the kernel
identification puts the lift action in one chosen Sylow subgroup.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160

private theorem exists_pow_eq_one_lift_of_coprime {N E Q : Type*}
    [Group N] [Finite N] [Group E] [Group Q] (S : GroupExtension N E Q)
    {p : ℕ} {z : Q} (hz : z ^ p = 1) (hc : (Nat.card N).Coprime p) :
    ∃ w : E, S.rightHom w = z ∧ w ^ p = 1 := by
  obtain ⟨v, hv⟩ := S.rightHom_surjective z
  have hker : v ^ p ∈ S.rightHom.ker := by
    rw [MonoidHom.mem_ker, map_pow, hv, hz]
  obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hker)
  have hpow : (v ^ Nat.card N) ^ p = 1 := by
    rw [pow_right_comm, ← hu, ← map_pow, pow_card_eq_one', map_one]
  obtain ⟨i, hi⟩ := exists_pow_eq_self_of_coprime
    (hc.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hz))
  refine ⟨(v ^ Nat.card N) ^ i, ?_, ?_⟩
  · rw [map_pow, map_pow, hv, hi]
  · rw [pow_right_comm, hpow, one_pow]

private theorem conjAct_changeKernel {N E Q : Type} [Group N] [Group E] [Group Q]
    (e : MulAut N) (S : GroupExtension N E Q) (g : E) :
    (changeKernel e S).conjAct g = e⁻¹ * S.conjAct g * e := by
  ext x
  apply (changeKernel e S).inl_injective
  rw [GroupExtension.inl_conjAct_comm]
  change g * S.inl (e x) * g⁻¹ = S.inl (e ((e⁻¹ * S.conjAct g * e) x))
  simp only [MulAut.mul_apply, MulAut.inv_apply, MulEquiv.apply_symm_apply, GroupExtension.inl_conjAct_comm]

private theorem gWith_extension_eq_with_prime_generator
    (N Q : Type) [Group N] [Finite N] [Group Q]
    (q : Fin 2 → Q) {p : ℕ} [Fact p.Prime] (hp : q 1 ^ p = 1)
    (hc : (Nat.card N).Coprime p) (R : Sylow p (MulAut N)) (D : MulAut N → Prop)
    (hD : ∀ (E : FiniteGrp.{0}) (S : GroupExtension N E Q) (x : E), S.rightHom x = q 0 →
      D (S.conjAct x)) :
    (fun E : FiniteGrp.{0} => Nonempty (GroupExtension N E Q)) =
      (fun E : FiniteGrp.{0} => ∃ S : GroupExtension N E Q, ∃ l : Fin 2 → E,
        (∀ i, S.rightHom (l i) = q i) ∧ orderOf (l 1) ∣ orderOf (q 1) ∧
          D (S.conjAct (l 0)) ∧ S.conjAct (l 1) ∈ (R : Subgroup (MulAut N))) := by
  classical
  funext E
  apply propext
  constructor
  · rintro ⟨S⟩
    obtain ⟨x, hx⟩ := S.rightHom_surjective (q 0)
    have hqo := orderOf_dvd_of_pow_eq_one hp
    obtain ⟨z, hz, hzp⟩ := exists_pow_eq_one_lift_of_coprime S (pow_orderOf_eq_one (q 1))
      (hc.coprime_dvd_right hqo)
    have hzo := orderOf_dvd_of_pow_eq_one hzp
    have hzpow : z ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp (hzo.trans hqo)
    let a := S.conjAct z
    have ha : a ^ p = 1 := by rw [← map_pow, hzpow, map_one]
    have hpSub : IsPGroup p (Subgroup.zpowers a) :=
      IsPGroup.of_card_dvd_pow (n := 1) (by
        rw [Nat.card_zpowers, pow_one]
        exact orderOf_dvd_of_pow_eq_one ha)
    obtain ⟨L, hL⟩ := hpSub.exists_le_sylow
    obtain ⟨e, he⟩ := exists_smul_eq (MulAut N) L R
    let l (i : Fin 2) : E := if i = 0 then x else z
    refine ⟨changeKernel e⁻¹ S, l, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [l, changeKernel] using hx
      · simpa [l, changeKernel] using hz
    · simpa only [l, show (1 : Fin 2) ≠ 0 by decide, ite_false] using hzo
    · exact hD E (changeKernel e⁻¹ S) x hx
    · change (changeKernel e⁻¹ S).conjAct z ∈ (R : Subgroup (MulAut N))
      rw [conjAct_changeKernel, inv_inv]
      change MulAut.conj e a ∈ (R : Set (MulAut N))
      rw [← he, Sylow.coe_smul]
      exact Set.smul_mem_smul_set (hL (Subgroup.mem_zpowers a))
  · rintro ⟨S, _⟩
    exact ⟨S⟩

private theorem card_two_generator_action_conditions_le (N : Type) [Group N] [Finite N]
    {p : ℕ} [Fact p.Prime] (R : Sylow p (MulAut N)) (D : MulAut N → Prop) :
    Nat.card {f : Fin 2 → MulAut N // D (f 0) ∧ f 1 ∈ (R : Subgroup (MulAut N))} ≤
      Nat.card {e : MulAut N // D e} * Nat.card R := by
  let f (c : {f : Fin 2 → MulAut N // D (f 0) ∧ f 1 ∈ (R : Subgroup (MulAut N))}) :
      {e // D e} × R := (⟨c.1 0, c.2.1⟩, ⟨c.1 1, c.2.2⟩)
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  intro a b h
  have h0 := congrArg (fun t : {e // D e} × R => t.1.val) h
  have h1 := congrArg (fun t : {e // D e} × R => (t.2 : MulAut N)) h
  apply Subtype.ext
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- An involution on the quotient and a coprime prime-order generator
give a fixed-kernel count from one defect per involution coset. -/
theorem gWith_extension_two_generator_le_of_involution_defects
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    (q : Fin 2 → Q) (hq : Subgroup.closure (Set.range q) = ⊤)
    (hN : IsPGroup 2 N) (h0 : orderOf (q 0) = 2) {p : ℕ} [Fact p.Prime]
    (hp : q 1 ^ p = 1) (hc : (Nat.card N).Coprime p) (R : Sylow p (MulAut N)) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      (Nat.card {e : MulAut N // (frattiniQuotientMulAut N e) ^ 2 = 1} * Nat.card R) *
        Nat.card N ^ (Nat.card Q / 2 + 1) := by
  let D (e : MulAut N) := (frattiniQuotientMulAut N e) ^ 2 = 1
  let A (f : Fin 2 → MulAut N) : Prop := D (f 0) ∧ f 1 ∈ (R : Subgroup (MulAut N))
  have hq0 : q 0 ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [h0])
  rw [gWith_extension_eq_with_prime_generator N Q q hp hc R D
    (fun _ S x hx => frattiniQuotientMulAut_extension_lift_sq_eq_one hN S (hx.symm ▸ hq0))]
  exact (gWith_extension_two_generator_actions_le_of_involution N Q q hq h0 A).trans
    (Nat.mul_le_mul_right _ (card_two_generator_action_conditions_le N R D))

/-- The Frattini-involutive two-generator count summed over the kernel
isomorphism classes of the indicated power-of-two order. -/
theorem gWith_extensionOfKernelOrder_le_of_involution_defects
    (Q : Type) [Group Q] [Finite Q] (q : Fin 2 → Q) (hq : Subgroup.closure (Set.range q) = ⊤)
    (h0 : orderOf (q 0) = 2) {p n A B : ℕ} [Fact p.Prime] (hp : q 1 ^ p = 1)
    (hc : (2 ^ n).Coprime p)
    (hA : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ n →
      Nat.card {e : MulAut N // (frattiniQuotientMulAut N e) ^ 2 = 1} ≤ A)
    (hB : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ n →
      ∀ R : Sylow p (MulAut N), Nat.card R ≤ B) :
    gWith (ExtensionOfKernelOrder (2 ^ n) Q) (2 ^ n * Nat.card Q) ≤
      g (2 ^ n) * ((A * B) * (2 ^ n) ^ (Nat.card Q / 2 + 1)) := by
  apply gWith_by_kernel_le (P := fun N E => Nonempty (GroupExtension N E Q))
  · rintro N N' E e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    let R : Sylow p (MulAut N) := default
    have he := gWith_extension_two_generator_le_of_involution_defects N Q q hq
      (IsPGroup.of_card hN) h0 hp (hN.symm ▸ hc) R
    rw [hN] at he
    exact he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (hA N hN) (hB N hN R)))

/-- A coprime prime-order generator needs no transition data. The remaining
transition table has one entry per quotient element. -/
theorem gWith_extensionOfKernelOrder_le_of_coprime_generator
    (Q : Type) [Group Q] [Finite Q] (q : Fin 2 → Q) (hq : Subgroup.closure (Set.range q) = ⊤)
    {p n A B : ℕ} [Fact p.Prime] (hp : q 1 ^ p = 1) (hc : (2 ^ n).Coprime p)
    (D : (N : FiniteGrp.{0}) → MulAut N → Prop)
    (hD : ∀ (N E : FiniteGrp.{0}), Nat.card N = 2 ^ n →
      ∀ (S : GroupExtension N E Q) (x : E), S.rightHom x = q 0 → D N (S.conjAct x))
    (hA : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ n → Nat.card {e // D N e} ≤ A)
    (hB : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ n →
      ∀ R : Sylow p (MulAut N), Nat.card R ≤ B) :
    gWith (ExtensionOfKernelOrder (2 ^ n) Q) (2 ^ n * Nat.card Q) ≤
      g (2 ^ n) * ((A * B) * (2 ^ n) ^ Nat.card Q) := by
  apply gWith_by_kernel_le (P := fun N E => Nonempty (GroupExtension N E Q))
  · rintro N N' E e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    let R : Sylow p (MulAut N) := default
    let F (f : Fin 2 → MulAut N) : Prop := D N (f 0) ∧ f 1 ∈ (R : Subgroup (MulAut N))
    have he := gWith_extension_generator_actions_le_of_order_dvd N Q (Fin 2) q hq 1 F
    dsimp only [F] at he
    rw [← gWith_extension_eq_with_prime_generator N Q q hp (hN.symm ▸ hc) R (D N)
      (fun E => hD N E hN)] at he
    rw [Nat.card_fin, show (2 : ℕ) - 1 = 1 by decide, mul_one, hN] at he
    exact he.trans (Nat.mul_le_mul_right _ ((card_two_generator_action_conditions_le N R (D N)).trans
      (Nat.mul_le_mul (hA N hN) (hB N hN R))))

end Erdos1160

/-- info: 'Erdos1160.gWith_extensionOfKernelOrder_le_of_involution_defects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extensionOfKernelOrder_le_of_involution_defects

/-- info: 'Erdos1160.gWith_extensionOfKernelOrder_le_of_coprime_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extensionOfKernelOrder_le_of_coprime_generator
