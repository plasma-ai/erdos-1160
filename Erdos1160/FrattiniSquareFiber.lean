module

public import Erdos1160.FrattiniIndexTwoExtensionCount
import all Erdos1160.FrattiniIndexTwoExtensionCount
import all Erdos1160.PrimeIndexExtensionCount
import all Erdos1160.FrattiniInvolutionLift
import all Erdos1160.GroupExtensionCount
import all Erdos1160.FrattiniCoordinates

@[expose] public section

namespace Erdos1160

/-- A fixed conjugation action determines its kernel square up to a central
element in the Frattini subgroup. -/
theorem card_frattini_square_fiber_le {L : Type*} [Group L] [Finite L] (f : MulAut L) :
    Nat.card {z : frattini L // MulAut.conj (z : L) = f} ≤
      Nat.card (frattini L ⊓ Subgroup.center L : Subgroup L) := by
  let Z := frattini L ⊓ Subgroup.center L
  let X := {z : frattini L // MulAut.conj (z : L) = f}
  by_cases h : Nonempty X
  · obtain ⟨z⟩ := h
    let translate (y : X) : Z := by
      let k := ((z.val : L)⁻¹ * (y.val : L))
      have hk : MulAut.conj k = 1 := by
        change MulAut.conj ((z.val : L)⁻¹ * (y.val : L)) = 1
        rw [map_mul, map_inv, z.property, y.property, inv_mul_cancel]
      refine ⟨k, (frattini L).mul_mem ((frattini L).inv_mem z.val.property) y.val.property, ?_⟩
      apply Subgroup.mem_center_iff.mpr
      intro x
      have hx := DFunLike.congr_fun hk x
      simp only [MulAut.conj_apply, MulAut.one_apply] at hx
      have hh := congrArg (· * k) hx
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh.symm
    exact Nat.card_le_card_of_injective translate fun x y hxy =>
      Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val hxy)))
  · let : IsEmpty X := not_nonempty_iff.mp h
    change Nat.card X ≤ _
    simp

/-- The conjugation of the factor set at the generator of a cyclic quotient
of order two equals the square of the corresponding conjugation action. -/
theorem frattini_index_two_lift_square_conj {L E : Type} [Group L] [Group E]
    (S : GroupExtension L E (CyclicPrime 2)) (s : S.Section) (hs : s 1 = 1)
    (q : CyclicPrime 2) :
    MulAut.conj (s.factorSet q q) = S.conjAct (s q) ^ 2 := by
  have hqq (u : CyclicPrime 2) : u * u = 1 := by revert u; decide +kernel
  rw [← extension_conjAct_inl S, GroupExtension.Section.inl_factorSet, hqq, hs, inv_one,
    mul_one, ← pow_two, map_pow]

/-- Every counted group uses at least one distinct record per inner automorphism. -/
theorem gWith_frattini_index_two_mul_center_index_le_fixed_square (L : Type) [Group L] [Finite L] (hL : IsPGroup 2 L) :
    gWith (HasFrattiniIndexTwoKernel L) (2 * Nat.card L) * (Subgroup.center L).index ≤
      Nat.card (frattiniQuotientMulAut L).ker * Nat.card (frattini L ⊓ Subgroup.center L : Subgroup L) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut L) :=
    Finite.of_injective (fun a : MulAut L => (a : L → L)) DFunLike.coe_injective
  let X := classesWith (HasFrattiniIndexTwoKernel L) (2 * Nat.card L)
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (S : GroupExtension L E (CyclicPrime 2)),
      (frattini L).map S.inl = frattini E ∧ IsPGroup 2 E ∧ cls E = x.val := by
    obtain ⟨E, ⟨hE, h⟩, hx⟩ := x.property
    obtain ⟨S, hS⟩ := exists_extension hL h
    obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hL
    exact ⟨E, S, hS, IsPGroup.of_card (n := r + 1) (by rw [hE, hr, pow_succ, Nat.mul_comm]), hx⟩
  choose E S hΦ hE hcls using hrep
  let q : CyclicPrime 2 := Multiplicative.ofAdd (1 : ZMod 2)
  have hq : ∀ a : CyclicPrime 2, a ≠ 1 → a = q := by decide +kernel
  have hqq : q * q = 1 := by decide +kernel
  have hne : q ≠ 1 := by decide +kernel
  let I := (MulAut.conj : L →* MulAut L).range
  let k (i : I) := i.property.choose
  have hk (i : I) : MulAut.conj (k i) = i.val := i.property.choose_spec
  let z (x : X) (i : I) := (S x).normalizedSection q * (S x).inl (k i)
  let s (x : X) (i : I) : (S x).Section :=
    { toFun a := if a = 1 then 1 else z x i
      rightInverse_rightHom := by
        intro a
        by_cases ha : a = 1
        · simp [ha]
        · change (S x).rightHom (if a = 1 then 1 else z x i) = a
          rw [ite_eq_right ha, hq a ha]
          change (S x).rightHom ((S x).normalizedSection q * (S x).inl (k i)) = q
          rw [map_mul, (S x).rightHom_inl, mul_one, GroupExtension.Section.rightHom_section] }
  have hs1 (x : X) (i : I) : s x i 1 = 1 := by simp [s]
  have hsq (x : X) (i : I) : s x i q = z x i := by simp [s, hne]
  have hs (x : X) (i : I) : (s x i).factorSet q q ∈ frattini L := by
    apply mem_frattini_of_inl (S x) (hΦ x)
    rw [GroupExtension.Section.inl_factorSet, hqq, hs1, inv_one, mul_one, ← pow_two]
    exact sq_mem_frattini_of_isPGroup_two (hE x) _
  let K := (frattiniQuotientMulAut L).ker
  let code (w : X × I) : K × frattini L :=
    (⟨(S w.1).conjAct (s w.1 w.2 q), action_mem_ker (S w.1) (hΦ w.1) (hE w.1) _⟩,
      ⟨(s w.1 w.2).factorSet q q, hs w.1 w.2⟩)
  have hinj : Function.Injective code := by
    rintro ⟨x, i⟩ ⟨y, j⟩ he
    have hα := congrArg (fun p : K × frattini L => (p.1 : MulAut L)) he
    change (S x).conjAct (s x i q) = (S y).conjAct (s y j q) at hα
    have hi := GroupExtension.Section.mulEquiv_of_same_data (s x i) (s y j) (hs1 x i) (hs1 y j)
      (fun a ha => (hq a ha) ▸ hα)
      (fun a b ha hb => by
        rw [hq a ha, hq b hb]
        exact congrArg (fun p : K × frattini L => (p.2 : L)) he)
    have hxy : x = y := Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).mpr hi).trans (hcls y)))
    subst y
    rw [hsq, hsq] at hα
    change (S x).conjAct ((S x).normalizedSection q * (S x).inl (k i)) =
      (S x).conjAct ((S x).normalizedSection q * (S x).inl (k j)) at hα
    rw [map_mul, map_mul, extension_conjAct_inl, extension_conjAct_inl, hk, hk] at hα
    exact congrArg (Prod.mk x) (Subtype.ext (mul_left_cancel hα) : i = j)
  have hI : Nat.card I = (Subgroup.center L).index := by
    change Nat.card (MulAut.conj : L →* MulAut L).range = _
    rw [← Subgroup.index_ker, ker_conj_eq_center]
  let F (a : K) := {z : frattini L // MulAut.conj (z : L) = (a.val ^ 2)}
  let record (w : X × I) : Σ a : K, F a :=
    ⟨(code w).1, (code w).2, frattini_index_two_lift_square_conj (S w.1) (s w.1 w.2) (hs1 w.1 w.2) q⟩
  have hrecord : Function.Injective record := by
    intro u v he
    apply hinj
    exact congrArg (fun r : Σ a : K, F a => (r.1, r.2.val)) he
  let : Fintype K := Fintype.ofFinite _
  calc
    _ = Nat.card (X × I) := by rw [Nat.card_prod, hI]; rfl
    _ ≤ Nat.card (Σ a : K, F a) := Nat.card_le_card_of_injective record hrecord
    _ = ∑ a : K, Nat.card (F a) := Nat.card_sigma
    _ ≤ ∑ _ : K, Nat.card (frattini L ⊓ Subgroup.center L : Subgroup L) :=
      Finset.sum_le_sum fun a _ => card_frattini_square_fiber_le (a.val ^ 2)
    _ = _ := by
      change _ = Nat.card K * _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card (α := K)]
      rfl

end Erdos1160
