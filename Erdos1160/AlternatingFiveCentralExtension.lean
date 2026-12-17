module

public import Erdos1160.CentralExtensionTransfer
public import Erdos1160.GroupExtensionKernelCount
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Erdos1160.OrderFourAndSix
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.FinCases

/-!
# Central extensions of the alternating group on five letters

The Klein four subgroup has index fifteen. Five factor-set values determine
the restriction of a normalized central extension to that subgroup.
Transfer then identifies any two extensions with the same five values.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory Equiv GroupExtension

private abbrev A5 := alternatingGroup (Fin 5)
local notation "C2" => Multiplicative (ZMod 2)

private def aPerm : Perm (Fin 5) := swap 0 1 * swap 2 3
private def bPerm : Perm (Fin 5) := swap 0 2 * swap 1 3

private def a : A5 :=
  ⟨aPerm, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    ⟨0, 1, by decide, rfl⟩ ⟨2, 3, by decide, rfl⟩⟩

private def b : A5 :=
  ⟨bPerm, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    ⟨0, 2, by decide, rfl⟩ ⟨1, 3, by decide, rfl⟩⟩

private theorem aa : a * a = 1 := Subtype.ext (by decide +kernel : aPerm * aPerm = 1)
private theorem bb : b * b = 1 := Subtype.ext (by decide +kernel : bPerm * bPerm = 1)
private theorem ba : b * a = a * b :=
  Subtype.ext (by decide +kernel : bPerm * aPerm = aPerm * bPerm)

private def kleinElem : Fin 4 → A5 := ![1, a, b, a * b]
private def kleinPerm (i : Fin 4) : Perm (Fin 5) := kleinElem i

private theorem kleinElem_injective : Function.Injective kleinElem := by
  intro i j h
  exact (by decide +kernel : ∀ i j, kleinPerm i = kleinPerm j → i = j) i j (congrArg Subtype.val h)

private def klein : Subgroup A5 where
  carrier := Set.range kleinElem
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := (by decide +kernel : ∀ i j, ∃ k, kleinPerm k = kleinPerm i * kleinPerm j) i j
    exact ⟨k, Subtype.ext hk⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i, Subtype.ext ((by decide +kernel : ∀ i, kleinPerm i = (kleinPerm i)⁻¹) i)⟩

private theorem klein_cases (x : A5) (hx : x ∈ klein) : x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  obtain ⟨i, rfl⟩ := hx
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem klein_index : klein.index = 15 := by
  have hK : Nat.card klein = 4 := by
    rw [← Nat.card_fin 4]
    exact Nat.card_congr (Equiv.ofInjective kleinElem kleinElem_injective).symm
  have hA : Nat.card A5 = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have h := klein.card_mul_index
  rw [hK, hA] at h
  omega

private theorem c2_card : Nat.card C2 = 2 := Nat.card_zmod 2

private theorem central_inl {E : Type*} [Group E] (S : GroupExtension C2 E A5)
    (n : C2) (x : E) : Commute (S.inl n) x := by
  let z : C2 := Multiplicative.ofAdd 1
  have hcases : ∀ t : C2, t = 1 ∨ t = z := by decide +kernel
  have hz : z ≠ 1 := by decide +kernel
  have h (e : MulAut C2) (t : C2) : e t = t := by
    rcases hcases t with rfl | rfl
    · exact map_one e
    · exact (hcases (e z)).resolve_left (fun h1 => hz (e.injective (h1.trans e.map_one.symm)))
  have he := S.inl_conjAct_comm (n := n) (e := x)
  rw [h] at he
  exact (mul_inv_eq_iff_eq_mul.mp he.symm).symm

private theorem factor_mul_lift {N E : Type*} [Group N] [Group E] {S : GroupExtension N E A5}
    (s : S.Section) (x y : A5) :
    S.inl (s.factorSet x y) * s (x * y) = s x * s y := by
  have h := s.coordinateEquiv_mul 1 1 x y
  change S.inl (1 * S.conjAct (s x) 1 * s.factorSet x y) * s (x * y) =
    (S.inl 1 * s x) * (S.inl 1 * s y) at h
  simpa only [map_one, one_mul] using h

private theorem central_factor_cocycle {N E : Type*} [Group N] [Group E]
    {S : GroupExtension N E A5} (s : S.Section)
    (hc : ∀ n e, Commute (S.inl n) e) (x y z : A5) :
    s.factorSet x y * s.factorSet (x * y) z = s.factorSet y z * s.factorSet x (y * z) := by
  apply S.inl_injective
  rw [map_mul, map_mul]
  apply mul_right_cancel (b := s (x * y * z))
  calc
    _ = S.inl (s.factorSet x y) * (s (x * y) * s z) := by rw [mul_assoc, factor_mul_lift]
    _ = (s x * s y) * s z := by rw [← mul_assoc, factor_mul_lift]
    _ = s x * (S.inl (s.factorSet y z) * s (y * z)) := by rw [mul_assoc, factor_mul_lift]
    _ = _ := by
      rw [← mul_assoc, ← (hc (s.factorSet y z) (s x)).eq, mul_assoc,
        ← factor_mul_lift, ← mul_assoc, mul_assoc x y z]

private noncomputable def localCode {N E : Type*} [Group N] [Group E]
    {S : GroupExtension N E A5} (s : S.Section) : Fin 5 → N :=
  ![s.factorSet a a, s.factorSet b b, s.factorSet (a * b) (a * b), s.factorSet a b, s.factorSet b a]

private theorem factors_eq_of_localCode {N E E' : Type*} [Group N] [Group E] [Group E']
    {S : GroupExtension N E A5} {T : GroupExtension N E' A5} (s : S.Section) (t : T.Section)
    (hs : s 1 = 1) (ht : t 1 = 1) (hsC : ∀ n e, Commute (S.inl n) e)
    (htC : ∀ n e, Commute (T.inl n) e) (h : localCode s = localCode t) :
    ∀ x y : A5, x ∈ klein → y ∈ klein → s.factorSet x y = t.factorSet x y := by
  have haa : s.factorSet a a = t.factorSet a a := congrFun h 0
  have hbb : s.factorSet b b = t.factorSet b b := congrFun h 1
  have hcc : s.factorSet (a * b) (a * b) = t.factorSet (a * b) (a * b) := congrFun h 2
  have hab : s.factorSet a b = t.factorSet a b := congrFun h 3
  have hba : s.factorSet b a = t.factorSet b a := congrFun h 4
  have hac : s.factorSet a (a * b) = t.factorSet a (a * b) := by
    have h₁ := central_factor_cocycle s hsC a a b
    have h₂ := central_factor_cocycle t htC a a b
    rw [aa, Section.factorSet_one_left s hs, mul_one, haa, hab] at h₁
    rw [aa, Section.factorSet_one_left t ht, mul_one] at h₂
    exact mul_left_cancel (h₁.symm.trans h₂)
  have hbc : s.factorSet b (a * b) = t.factorSet b (a * b) := by
    have h₁ := central_factor_cocycle s hsC b b a
    have h₂ := central_factor_cocycle t htC b b a
    rw [bb, ba, Section.factorSet_one_left s hs, mul_one, hbb, hba] at h₁
    rw [bb, ba, Section.factorSet_one_left t ht, mul_one] at h₂
    exact mul_left_cancel (h₁.symm.trans h₂)
  have hca : s.factorSet (a * b) a = t.factorSet (a * b) a := by
    have h₁ := central_factor_cocycle s hsC b a a
    have h₂ := central_factor_cocycle t htC b a a
    rw [ba, aa, Section.factorSet_one_right s hs, mul_one, haa, hba] at h₁
    rw [ba, aa, Section.factorSet_one_right t ht, mul_one] at h₂
    exact mul_left_cancel (h₁.trans h₂.symm)
  have hcb : s.factorSet (a * b) b = t.factorSet (a * b) b := by
    have h₁ := central_factor_cocycle s hsC a b b
    have h₂ := central_factor_cocycle t htC a b b
    rw [bb, Section.factorSet_one_right s hs, mul_one, hbb, hab] at h₁
    rw [bb, Section.factorSet_one_right t ht, mul_one] at h₂
    exact mul_left_cancel (h₁.trans h₂.symm)
  intro x y hx hy
  rcases klein_cases x hx with rfl | rfl | rfl | rfl <;>
    rcases klein_cases y hy with rfl | rfl | rfl | rfl <;>
    simp only [Section.factorSet_one_left s hs, Section.factorSet_one_left t ht,
      Section.factorSet_one_right s hs, Section.factorSet_one_right t ht,
      haa, hbb, hcc, hab, hba, hac, hbc, hca, hcb]

/-- At most thirty-two order-120 group classes admit an order-two kernel
with quotient the alternating group on five letters. -/
theorem gWith_alternatingFive_extensionOfKernelOrder_two_le :
    gWith (ExtensionOfKernelOrder 2 (alternatingGroup (Fin 5))) 120 ≤ 32 := by
  classical
  let X := classesWith (ExtensionOfKernelOrder 2 A5) 120
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, Nonempty (GroupExtension C2 E A5) ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, N, hN, ⟨S⟩⟩, hE⟩ := x.property
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨E, ⟨changeKernel (mulEquivOfPrimeCardEq c2_card hN) S⟩, hE⟩
  let E (x : X) := (hrep x).choose
  let S (x : X) : GroupExtension C2 (E x) A5 := (hrep x).choose_spec.1.some
  let code (x : X) := localCode (S x).normalizedSection
  have hinj : Function.Injective code := by
    intro x y hxy
    have hpow (n : C2) : n ^ klein.index = n := by
      rw [klein_index]
      exact (by decide +kernel : ∀ n : C2, n ^ 15 = n) n
    have he := Section.mulEquiv_of_same_central_data_on_subgroup
      (S x).normalizedSection (S y).normalizedSection (S x).normalizedSection_one
      (S y).normalizedSection_one (central_inl (S x)) (central_inl (S y)) klein hpow
      (factors_eq_of_localCode _ _ (S x).normalizedSection_one (S y).normalizedSection_one
        (central_inl (S x)) (central_inl (S y)) hxy)
    apply Subtype.ext
    exact (hrep x).choose_spec.2.symm.trans (((cls_eq_iff _ _).2 he).trans (hrep y).choose_spec.2)
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Fin 5 → C2) := Nat.card_le_card_of_injective code hinj
    _ = 32 := by
      rw [Nat.card_fun, Nat.card_fin, c2_card]
      decide

private theorem central_inl_of_card_four {N E : Type*} [CommGroup N] [Finite N] [Group E]
    (hN : Nat.card N = 4) (S : GroupExtension N E A5) (n : N) (x : E) :
    Commute (S.inl n) x := by
  have hk : S.rightHom.ker ≤ S.conjAct.ker := by
    intro t ht
    rw [← S.range_inl_eq_ker_rightHom] at ht
    obtain ⟨u, rfl⟩ := ht
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro v
    apply S.inl_injective
    rw [S.inl_conjAct_comm, MulAut.one_apply]
    exact ((show Commute u v from mul_comm u v).map S.inl).mul_inv_cancel
  let e := S.quotientKerRightHomEquivRight
  let u := QuotientGroup.lift S.rightHom.ker S.conjAct hk
  let f := u.comp e.symm.toMonoidHom
  have hA : Nat.card A5 = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hAut : Nat.card (MulAut N) ≤ 24 := by
    calc
      _ ≤ Nat.card (Equiv.Perm N) := Nat.card_le_card_of_injective MulEquiv.toEquiv
        (fun _ _ h => MulEquiv.ext fun z => congrFun (congrArg DFunLike.coe h) z)
      _ = 24 := by rw [Nat.card_perm, hN]; decide
  have htop : f.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h | h
    · have hle := Nat.card_le_card_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp h)
      rw [hA] at hle
      omega
    · exact h
  have hf : f (S.rightHom x) = S.conjAct x := by
    change u (e.symm (e (QuotientGroup.mk' S.rightHom.ker x))) = S.conjAct x
    rw [e.symm_apply_apply]
    rfl
  have hx : S.rightHom x ∈ f.ker := by rw [htop]; trivial
  have hconj : S.conjAct x = 1 := hf.symm.trans (MonoidHom.mem_ker.mp hx)
  have he := S.inl_conjAct_comm (n := n) (e := x)
  rw [hconj, MulAut.one_apply] at he
  exact (mul_inv_eq_iff_eq_mul.mp he.symm).symm

private theorem gWith_alternatingFive_fixed_kernel_four_le (N : Type) [CommGroup N] [Finite N]
    (hN : Nat.card N = 4) :
    gWith (fun E => Nonempty (GroupExtension N E A5)) 240 ≤ 1024 := by
  classical
  let X := classesWith (fun E => Nonempty (GroupExtension N E A5)) 240
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, Nonempty (GroupExtension N E A5) ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hE⟩, hcls⟩ := x.property
    exact ⟨E, hE, hcls⟩
  let E (x : X) := (hrep x).choose
  let S (x : X) : GroupExtension N (E x) A5 := (hrep x).choose_spec.1.some
  let code (x : X) := localCode (S x).normalizedSection
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow : Function.Bijective (fun n : N => n ^ klein.index) := by
    rw [klein_index]
    exact ((IsPGroup.of_card (n := 2) hN).powEquiv (by decide : Nat.Coprime 2 15)).bijective
  have hinj : Function.Injective code := by
    intro x y hxy
    have hs := (S x).normalizedSection_one
    have ht := (S y).normalizedSection_one
    have hsC := central_inl_of_card_four hN (S x)
    have htC := central_inl_of_card_four hN (S y)
    have he := Section.mulEquiv_of_same_central_data_on_subgroup_of_pow_bijective
      (S x).normalizedSection (S y).normalizedSection hs ht hsC htC klein hpow
      (factors_eq_of_localCode _ _ hs ht hsC htC hxy)
    apply Subtype.ext
    exact (hrep x).choose_spec.2.symm.trans (((cls_eq_iff _ _).2 he).trans (hrep y).choose_spec.2)
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Fin 5 → N) := Nat.card_le_card_of_injective code hinj
    _ = 1024 := by rw [Nat.card_fun, Nat.card_fin, hN]; decide

/-- At most 2048 order-240 group classes admit an order-four kernel with quotient `A₅`. -/
theorem gWith_alternatingFive_extensionOfKernelOrder_four_le :
    gWith (ExtensionOfKernelOrder 4 (alternatingGroup (Fin 5))) 240 ≤ 2048 := by
  rw [show 2048 = g 4 * 1024 by rw [g_four]]
  refine gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E A5)) 4 240 1024 ?_ ?_
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hN
    let : CommGroup N := { (inferInstance : Group N) with mul_comm := hcomm.is_comm.comm }
    exact gWith_alternatingFive_fixed_kernel_four_le N hN

end Erdos1160

/-- info: 'Erdos1160.gWith_alternatingFive_extensionOfKernelOrder_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_alternatingFive_extensionOfKernelOrder_two_le

/--
info: 'Erdos1160.gWith_alternatingFive_extensionOfKernelOrder_four_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_alternatingFive_extensionOfKernelOrder_four_le
