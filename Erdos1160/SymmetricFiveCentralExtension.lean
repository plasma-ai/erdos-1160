module

public import Erdos1160.CentralExtensionTransfer
public import Erdos1160.GroupExtensionKernelCount
import Erdos1160.OrderEightCocycleClosure
import Erdos1160.OrderEightEncoding
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Finite.Perm

/-!
# Central extensions of the symmetric group on five letters

The dihedral subgroup on four of the letters has index fifteen. The existing
order-eight cocycle certificate bounds the normalized restrictions to eight
possibilities, which determine the full extensions by transfer.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory Equiv GroupExtension

private abbrev S5 := Perm (Fin 5)
private abbrev C2 := Multiplicative (ZMod 2)

private def rotation : S5 := swap 0 1 * swap 1 2 * swap 2 3

private def reflection : S5 := swap 1 3

private def dihedralPerm (a : Fin 8) : S5 :=
  if a.val < 4 then rotation ^ a.val else reflection * rotation ^ (a.val - 4)

private theorem dihedralPerm_zero : dihedralPerm 0 = 1 := by decide +kernel

private theorem dihedralPerm_mul : ∀ a b : Fin 8,
    dihedralPerm (parentMul 3 a b) = dihedralPerm a * dihedralPerm b := by
  decide +kernel

private theorem dihedralPerm_injective : Function.Injective dihedralPerm := by
  decide +kernel

private def dihedralEmbedding : OrderEightParent 3 →* S5 where
  toFun a := dihedralPerm a
  map_one' := dihedralPerm_zero
  map_mul' := dihedralPerm_mul

private def dihedral : Subgroup S5 := dihedralEmbedding.range

private theorem dihedral_index : dihedral.index = 15 := by
  have hD : Nat.card dihedral = 8 := by
    rw [← Nat.card_fin 8]
    exact Nat.card_congr (Equiv.ofInjective dihedralPerm dihedralPerm_injective).symm
  have hS : Nat.card S5 = 120 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have h := dihedral.card_mul_index
  rw [hD, hS] at h
  omega

private noncomputable def quotientWords (q : S5) : List S5 := by
  classical
  exact if h : ∃ a : Fin 8, dihedralPerm a = q then (parentWords 3 h.choose).map dihedralPerm
    else [q]

private theorem quotientWords_dihedral (a : Fin 8) :
    quotientWords (dihedralPerm a) = (parentWords 3 a).map dihedralPerm := by
  classical
  have h : ∃ b : Fin 8, dihedralPerm b = dihedralPerm a := ⟨a, rfl⟩
  rw [quotientWords, dite_eq_left h, dihedralPerm_injective h.choose_spec]

private theorem quotientWords_one : quotientWords 1 = [] := by
  rw [← dihedralPerm_zero, quotientWords_dihedral]
  rfl

private theorem quotientWords_prod (q : S5) : (quotientWords q).prod = q := by
  classical
  by_cases h : ∃ a : Fin 8, dihedralPerm a = q
  · rw [← h.choose_spec, quotientWords_dihedral]
    exact (by decide +kernel : ∀ a : Fin 8,
      ((parentWords 3 a).map dihedralPerm).prod = dihedralPerm a) h.choose
  · simp [quotientWords, h]

private theorem quotientWords_append (p : Fin 8 × Fin 8) (hp : p ∈ gaugeEdges 3) :
    quotientWords (dihedralPerm p.1 * dihedralPerm p.2) =
      quotientWords (dihedralPerm p.1) ++ quotientWords (dihedralPerm p.2) := by
  have hAppend : ∀ v ∈ gaugeEdges 3,
      parentWords 3 (parentMul 3 v.1 v.2) = parentWords 3 v.1 ++ parentWords 3 v.2 := by
    decide +kernel
  rw [← dihedralPerm_mul, quotientWords_dihedral, quotientWords_dihedral, quotientWords_dihedral,
    hAppend p hp, List.map_append]

private theorem c2_card : Nat.card C2 = 2 := Nat.card_zmod 2

private theorem c2_pow_index (n : C2) : n ^ dihedral.index = n := by
  rw [dihedral_index]
  exact (by decide +kernel : ∀ n : C2, n ^ 15 = n) n

private theorem central_inl {E : Type*} [Group E] (S : GroupExtension C2 E S5)
    (n : C2) (x : E) : Commute (S.inl n) x := by
  have hAut : Nat.card (MulAut C2) = 1 := by rw [IsCyclic.card_mulAut, c2_card]; decide
  have : Subsingleton (MulAut C2) := (Nat.card_eq_one_iff_unique.mp hAut).1
  have h := S.inl_conjAct_comm (n := n) (e := x)
  rw [show S.conjAct x = 1 from Subsingleton.elim _ _, MulAut.one_apply] at h
  exact (mul_inv_eq_iff_eq_mul.mp h.symm).symm

private noncomputable def wordSection {E : Type*} [Group E] (S : GroupExtension C2 E S5) :
    S.Section where
  toFun q := ((quotientWords q).map S.surjInvRightHom).prod
  rightInverse_rightHom q := by
    change S.rightHom (((quotientWords q).map S.surjInvRightHom).prod) = q
    rw [map_list_prod, List.map_map]
    simp only [Function.comp_def, GroupExtension.Section.rightHom_section]
    change ((quotientWords q).map id).prod = q
    rw [List.map_id, quotientWords_prod]

private theorem wordSection_one {E : Type*} [Group E] (S : GroupExtension C2 E S5) :
    wordSection S 1 = 1 := by
  change ((quotientWords 1).map S.surjInvRightHom).prod = 1
  rw [quotientWords_one, List.map_nil, List.prod_nil]

private theorem wordSection_factor_one {E : Type*} [Group E] (S : GroupExtension C2 E S5)
    {x y : S5} (h : quotientWords (x * y) = quotientWords x ++ quotientWords y) :
    (wordSection S).factorSet x y = 1 := by
  have hm : wordSection S (x * y) = wordSection S x * wordSection S y := by
    change ((quotientWords (x * y)).map S.surjInvRightHom).prod =
      ((quotientWords x).map S.surjInvRightHom).prod *
      ((quotientWords y).map S.surjInvRightHom).prod
    rw [h, List.map_append, List.prod_append]
  change Function.invFun S.inl
    (wordSection S x * wordSection S y * (wordSection S (x * y))⁻¹) = 1
  rw [hm, mul_inv_cancel, ← map_one S.inl]
  exact Function.leftInverse_invFun S.inl_injective _

private theorem factor_mul_lift {E : Type*} [Group E] {S : GroupExtension C2 E S5}
    (s : S.Section) (x y : S5) : S.inl (s.factorSet x y) * s (x * y) = s x * s y := by
  have h := s.coordinateEquiv_mul 1 1 x y
  change S.inl (1 * S.conjAct (s x) 1 * s.factorSet x y) * s (x * y) =
    (S.inl 1 * s x) * (S.inl 1 * s y) at h
  simpa only [map_one, one_mul] using h

private theorem central_factor_cocycle {E : Type*} [Group E] {S : GroupExtension C2 E S5}
    (s : S.Section) (x y z : S5) :
    s.factorSet x y * s.factorSet (x * y) z = s.factorSet y z * s.factorSet x (y * z) := by
  apply S.inl_injective
  rw [map_mul, map_mul]
  apply mul_right_cancel (b := s (x * y * z))
  calc
    _ = S.inl (s.factorSet x y) * (s (x * y) * s z) := by rw [mul_assoc, factor_mul_lift]
    _ = (s x * s y) * s z := by rw [← mul_assoc, factor_mul_lift]
    _ = s x * (S.inl (s.factorSet y z) * s (y * z)) := by rw [mul_assoc, factor_mul_lift]
    _ = _ := by
      rw [← mul_assoc, ← (central_inl S (s.factorSet y z) (s x)).eq, mul_assoc,
        ← factor_mul_lift, ← mul_assoc, mul_assoc x y z]

private abbrev LocalCode := ↥(cocycleCodes 3).toFinset

private theorem local_code_exists {E : Type*} [Group E] (S : GroupExtension C2 E S5) :
    ∃ code : LocalCode, ∀ a b : Fin 8,
      ((wordSection S).factorSet (dihedralPerm a) (dihedralPerm b)).toAdd = cocycleBit code.val a b := by
  let u (a b : Fin 8) := ((wordSection S).factorSet (dihedralPerm a) (dihedralPerm b)).toAdd
  have hc (a b d : Fin 8) : u a b + u (parentMul 3 a b) d = u b d + u a (parentMul 3 b d) := by
    simp only [u, dihedralPerm_mul]
    exact congrArg Multiplicative.toAdd
      (central_factor_cocycle (wordSection S) (dihedralPerm a) (dihedralPerm b) (dihedralPerm d))
  have h0l (b : Fin 8) : u 0 b = 0 := by
    simp only [u, dihedralPerm_zero, Section.factorSet_one_left _ (wordSection_one S),
      toAdd_one]
  have h0r (a : Fin 8) : u a 0 = 0 := by
    simp only [u, dihedralPerm_zero, Section.factorSet_one_right _ (wordSection_one S),
      toAdd_one]
  have hg (v : Fin 8 × Fin 8) (hv : v ∈ gaugeEdges 3) : u v.1 v.2 = 0 :=
    congrArg Multiplicative.toAdd (wordSection_factor_one S (quotientWords_append v hv))
  obtain ⟨code, hm, hu⟩ := cocycle_code_complete 3 u hc h0l h0r hg
  exact ⟨⟨code, List.mem_toFinset.mpr hm⟩, hu⟩

/-- At most eight order-240 group classes have an order-two kernel and symmetric
quotient on five letters. -/
theorem gWith_symmetricFive_extensionOfKernelOrder_two_le :
    gWith (ExtensionOfKernelOrder 2 (Perm (Fin 5))) 240 ≤ 8 := by
  classical
  let X := classesWith (ExtensionOfKernelOrder 2 S5) 240
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, Nonempty (GroupExtension C2 E S5) ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, N, hN, ⟨S⟩⟩, hE⟩ := x.property
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨E, ⟨changeKernel (mulEquivOfPrimeCardEq c2_card hN) S⟩, hE⟩
  let E (x : X) := (hrep x).choose
  let S (x : X) : GroupExtension C2 (E x) S5 := (hrep x).choose_spec.1.some
  let code (x : X) : LocalCode := (local_code_exists (S x)).choose
  have hinj : Function.Injective code := by
    intro x y hxy
    have hdata (q r : S5) (hq : q ∈ dihedral) (hr : r ∈ dihedral) :
        (wordSection (S x)).factorSet q r = (wordSection (S y)).factorSet q r := by
      obtain ⟨a, rfl⟩ := hq
      obtain ⟨b, rfl⟩ := hr
      have h :
          ((wordSection (S x)).factorSet (dihedralPerm a) (dihedralPerm b)).toAdd =
            ((wordSection (S y)).factorSet (dihedralPerm a) (dihedralPerm b)).toAdd := by
        rw [(local_code_exists (S x)).choose_spec a b, (local_code_exists (S y)).choose_spec a b]
        exact congrArg (fun c : LocalCode => cocycleBit c.val a b) hxy
      exact congrArg Multiplicative.ofAdd h
    have he := Section.mulEquiv_of_same_central_data_on_subgroup
      (wordSection (S x)) (wordSection (S y)) (wordSection_one (S x)) (wordSection_one (S y))
      (central_inl (S x)) (central_inl (S y)) dihedral c2_pow_index hdata
    apply Subtype.ext
    exact (hrep x).choose_spec.2.symm.trans (((cls_eq_iff _ _).2 he).trans (hrep y).choose_spec.2)
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card LocalCode := Nat.card_le_card_of_injective code hinj
    _ = 8 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      decide +kernel

/-- info: 'Erdos1160.gWith_symmetricFive_extensionOfKernelOrder_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_symmetricFive_extensionOfKernelOrder_two_le

end Erdos1160
