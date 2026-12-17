module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Tactic.Group

/-!
# Finite groups with prescribed kernel and quotient

A section that sends one to one identifies the extension carrier with the product of the
kernel and quotient. Conjugation by section values and the factor set determine the
multiplication on that product. This gives a bound on the number of extension groups.
-/

@[expose] public section

namespace GroupExtension

variable {N E Q E' : Type*} [Group N] [Group E] [Group Q] [Group E']

/-- Choose a set section whose value at the identity is the identity. -/
noncomputable def normalizedSection (S : GroupExtension N E Q) : S.Section := by
  classical
  exact ⟨fun q => if q = 1 then 1 else S.surjInvRightHom q, fun q => by
    by_cases h : q = 1
    · simp [h]
    · simpa only [ite_eq_right h] using S.surjInvRightHom.rightHom_section q⟩

@[simp]
theorem normalizedSection_one (S : GroupExtension N E Q) : S.normalizedSection 1 = 1 := by
  classical
  simp [normalizedSection]

namespace Section

variable {S : GroupExtension N E Q} {S' : GroupExtension N E' Q}

/-- The kernel coordinate of an element after removing its chosen quotient lift. -/
noncomputable def kernelCoordinate (s : S.Section) (e : E) : N :=
  Function.invFun S.inl (e * (s (S.rightHom e))⁻¹)

private theorem inl_kernelCoordinate (s : S.Section) (e : E) :
    S.inl (s.kernelCoordinate e) = e * (s (S.rightHom e))⁻¹ := by
  apply Function.invFun_eq
  rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  simp

/-- A section gives coordinates on the extension carrier as a product of sets. -/
noncomputable def coordinateEquiv (s : S.Section) : N × Q ≃ E where
  toFun x := S.inl x.1 * s x.2
  invFun e := (s.kernelCoordinate e, S.rightHom e)
  left_inv := by
    rintro ⟨n, q⟩
    have hq : S.rightHom (S.inl n * s q) = q := by simp
    apply Prod.ext
    · change s.kernelCoordinate (S.inl n * s q) = n
      apply S.inl_injective
      rw [inl_kernelCoordinate, hq]
      group
    · exact hq
  right_inv e := by
    change S.inl (s.kernelCoordinate e) * s (S.rightHom e) = e
    rw [inl_kernelCoordinate]
    group

/-- The error in multiplying two chosen lifts, expressed in the kernel. -/
noncomputable def factorSet (s : S.Section) (q r : Q) : N :=
  Function.invFun S.inl (s q * s r * (s (q * r))⁻¹)

private theorem inl_factorSet (s : S.Section) (q r : Q) :
    S.inl (s.factorSet q r) = s q * s r * (s (q * r))⁻¹ := by
  apply Function.invFun_eq
  rw [← MonoidHom.mem_range]
  exact s.mul_mul_mul_inv_mem_range_inl q r

/-- Multiplication in the coordinates attached to a section. -/
theorem coordinateEquiv_mul (s : S.Section) (n m : N) (q r : Q) :
    s.coordinateEquiv (n * S.conjAct (s q) m * s.factorSet q r, q * r) =
      s.coordinateEquiv (n, q) * s.coordinateEquiv (m, r) := by
  change S.inl (n * S.conjAct (s q) m * s.factorSet q r) * s (q * r) =
    (S.inl n * s q) * (S.inl m * s r)
  rw [map_mul, map_mul, S.inl_conjAct_comm, inl_factorSet]
  group

@[simp]
theorem factorSet_one_left (s : S.Section) (hs : s 1 = 1) (q : Q) :
    s.factorSet 1 q = 1 := by
  apply S.inl_injective
  rw [inl_factorSet, hs, map_one, one_mul, one_mul, mul_inv_cancel]

@[simp]
theorem factorSet_one_right (s : S.Section) (hs : s 1 = 1) (q : Q) :
    s.factorSet q 1 = 1 := by
  apply S.inl_injective
  rw [inl_factorSet, hs, map_one, mul_one, mul_one, mul_inv_cancel]

/-- Normalized sections with equal data at nonidentity quotient elements give isomorphic
extension groups. -/
theorem mulEquiv_of_same_data (s : S.Section) (t : S'.Section) (hs : s 1 = 1) (ht : t 1 = 1)
    (ha : ∀ q : Q, q ≠ 1 → S.conjAct (s q) = S'.conjAct (t q))
    (hf : ∀ q r : Q, q ≠ 1 → r ≠ 1 → s.factorSet q r = t.factorSet q r) :
    Nonempty (E ≃* E') := by
  have ha' (q : Q) : S.conjAct (s q) = S'.conjAct (t q) := by
    rcases eq_or_ne q 1 with rfl | h
    · rw [hs, ht, map_one, map_one]
    · exact ha q h
  have hf' (q r : Q) : s.factorSet q r = t.factorSet q r := by
    rcases eq_or_ne q 1 with rfl | hq
    · rw [factorSet_one_left s hs, factorSet_one_left t ht]
    rcases eq_or_ne r 1 with rfl | hr
    · rw [factorSet_one_right s hs, factorSet_one_right t ht]
    · exact hf q r hq hr
  refine ⟨{ s.coordinateEquiv.symm.trans t.coordinateEquiv with map_mul' := ?_ }⟩
  intro a b
  obtain ⟨⟨n, q⟩, rfl⟩ := s.coordinateEquiv.surjective a
  obtain ⟨⟨m, r⟩, rfl⟩ := s.coordinateEquiv.surjective b
  change t.coordinateEquiv (s.coordinateEquiv.symm (s.coordinateEquiv (n, q) *
      s.coordinateEquiv (m, r))) =
    t.coordinateEquiv (s.coordinateEquiv.symm (s.coordinateEquiv (n, q))) *
      t.coordinateEquiv (s.coordinateEquiv.symm (s.coordinateEquiv (m, r)))
  rw [← s.coordinateEquiv_mul]
  simp only [Equiv.symm_apply_apply]
  rw [ha', hf', t.coordinateEquiv_mul]

end Section

end GroupExtension

namespace Erdos1160

/-- For fixed finite kernel and quotient, the possible normalized section data bound the
number of isomorphism classes of extension groups. -/
theorem gWith_extension_le (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q] :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      Nat.card (MulAut N) ^ (Nat.card Q - 1) * Nat.card N ^ (Nat.card Q - 1) ^ 2 := by
  classical
  let P (E : FiniteGrp.{0}) := Nonempty (GroupExtension N E Q)
  let X := classesWith P (Nat.card N * Nat.card Q)
  let D := {q : Q // q ≠ 1}
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, P E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hP⟩, hE⟩ := x.property
    exact ⟨E, hP, hE⟩
  let E (x : X) := (hrep x).choose
  let S (x : X) : GroupExtension N (E x) Q := Classical.choice (hrep x).choose_spec.1
  let code (x : X) : (D → MulAut N) × (D → D → N) :=
    (fun q => (S x).conjAct ((S x).normalizedSection q),
      fun q r => (S x).normalizedSection.factorSet q r)
  have hinj : Function.Injective code := by
    intro x y hxy
    have he := GroupExtension.Section.mulEquiv_of_same_data
      (S x).normalizedSection (S y).normalizedSection
      (S x).normalizedSection_one (S y).normalizedSection_one
      (fun q hq => congrFun (congrArg Prod.fst hxy) ⟨q, hq⟩)
      (fun q r hq hr => congrFun (congrFun (congrArg Prod.snd hxy) ⟨q, hq⟩) ⟨r, hr⟩)
    apply Subtype.ext
    exact (hrep x).choose_spec.2.symm.trans
      (((cls_eq_iff _ _).2 he).trans (hrep y).choose_spec.2)
  have hD : Nat.card D = Nat.card Q - 1 := by
    let : Fintype Q := Fintype.ofFinite _
    dsimp [D]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ((D → MulAut N) × (D → D → N)) := Nat.card_le_card_of_injective code hinj
    _ = _ := by rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun, hD, ← pow_mul, pow_two]

end Erdos1160

/-- info: 'Erdos1160.gWith_extension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_le
