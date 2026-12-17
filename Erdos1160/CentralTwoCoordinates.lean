module

public import Erdos1160.GroupExtensionCount
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Abel

/-!
# Coordinates for a central extension by a group of order two

Words in the quotient give coherent choices of lifts. The lift of a concatenated
word is a product of lifts, so the factor set vanishes on the corresponding
pairs. These zero entries reduce the number of cocycles needed for a finite
classification.
-/

@[expose] public section

namespace Erdos1160

/-- The kernel group for a central extension of relative order two. -/
abbrev CentralTwo := Multiplicative (ZMod 2)

variable {H Q : Type*} [gH : Group H] [Group Q]

/-- A normalized factor set for a central extension with binary coordinates. -/
def IsCentralTwoCocycle (c : Q → Q → ZMod 2) : Prop :=
  (∀ a b d, c a b + c (a * b) d = c b d + c a (b * d)) ∧
  (∀ q, c 1 q = 0) ∧ ∀ q, c q 1 = 0

/-- Multiplication in the coordinates of a central extension by a group of order two. -/
def centralTwoProduct (c : Q → Q → ZMod 2) (x y : Q × ZMod 2) : Q × ZMod 2 :=
  (x.1 * y.1, x.2 + y.2 + c x.1 y.1)

/-- A normalized factor set defines a group on the product of the quotient and the kernel. -/
@[instance_reducible] def centralTwoGroup (c : Q → Q → ZMod 2)
    (h : IsCentralTwoCocycle c) : Group (Q × ZMod 2) :=
  @Group.ofLeftAxioms (Q × ZMod 2) ⟨centralTwoProduct c⟩
    ⟨fun x => (x.1⁻¹, -x.2 - c x.1⁻¹ x.1)⟩ ⟨(1, 0)⟩
    (fun a b d => by
      apply Prod.ext
      · exact mul_assoc a.1 b.1 d.1
      · change a.2 + b.2 + c a.1 b.1 + d.2 + c (a.1 * b.1) d.1 =
          a.2 + (b.2 + d.2 + c b.1 d.1) + c a.1 (b.1 * d.1)
        calc
          _ = a.2 + b.2 + d.2 + (c a.1 b.1 + c (a.1 * b.1) d.1) := by abel
          _ = a.2 + b.2 + d.2 + (c b.1 d.1 + c a.1 (b.1 * d.1)) := by rw [h.1]
          _ = _ := by abel)
    (fun a => by
      apply Prod.ext
      · exact one_mul a.1
      · change 0 + a.2 + c 1 a.1 = a.2
        rw [h.2.1, zero_add, add_zero])
    (fun a => by
      apply Prod.ext
      · exact inv_mul_cancel a.1
      · change -a.2 - c a.1⁻¹ a.1 + a.2 + c a.1⁻¹ a.1 = 0
        rw [sub_eq_add_neg, add_right_comm (-a.2), neg_add_cancel, zero_add, neg_add_cancel])

theorem centralTwoGroup_mul (c : Q → Q → ZMod 2) (h : IsCentralTwoCocycle c) (x y : Q × ZMod 2) :
    @Mul.mul (Q × ZMod 2) (centralTwoGroup c h).toMul x y = centralTwoProduct c x y := rfl

/-- The quotient coordinate is a homomorphism. -/
def centralTwoProjection (c : Q → Q → ZMod 2) (h : IsCentralTwoCocycle c) :
    letI := centralTwoGroup c h
    Q × ZMod 2 →* Q :=
  { toFun := Prod.fst
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

private noncomputable def wordSection (S : GroupExtension CentralTwo H Q)
    (words : Q → List Q) (hw : ∀ q, (words q).prod = q) : S.Section where
  toFun q := ((words q).map S.surjInvRightHom).prod
  rightInverse_rightHom q := by
    change S.rightHom (((words q).map S.surjInvRightHom).prod) = q
    rw [map_list_prod, List.map_map]
    simp only [Function.comp_def, GroupExtension.Section.rightHom_section]
    change ((words q).map id).prod = q
    rw [List.map_id, hw q]

private theorem wordSection_one (S : GroupExtension CentralTwo H Q)
    (words : Q → List Q) (hw : ∀ q, (words q).prod = q) (h : words 1 = []) :
    wordSection S words hw 1 = 1 := by
  change ((words 1).map S.surjInvRightHom).prod = 1
  rw [h, List.map_nil, List.prod_nil]

private theorem wordSection_factorSet_eq_one (S : GroupExtension CentralTwo H Q)
    (words : Q → List Q) (hw : ∀ q, (words q).prod = q) {a b : Q}
    (h : words (a * b) = words a ++ words b) :
    (wordSection S words hw).factorSet a b = 1 := by
  have hm : wordSection S words hw (a * b) =
      wordSection S words hw a * wordSection S words hw b := by
    change ((words (a * b)).map S.surjInvRightHom).prod =
      ((words a).map S.surjInvRightHom).prod * ((words b).map S.surjInvRightHom).prod
    rw [h, List.map_append, List.prod_append]
  change Function.invFun S.inl
    (wordSection S words hw a * wordSection S words hw b *
      (wordSection S words hw (a * b))⁻¹) = 1
  rw [hm, mul_inv_cancel, ← map_one S.inl]
  exact Function.leftInverse_invFun S.inl_injective _

private theorem central_conjAct_eq_one (S : GroupExtension CentralTwo H Q)
    (hc : S.inl.range ≤ Subgroup.center H) (x : H) : S.conjAct x = 1 := by
  apply MulEquiv.ext
  intro n
  apply S.inl_injective
  change S.inl (S.conjAct x n) = S.inl n
  rw [S.inl_conjAct_comm, Subgroup.mem_center_iff.mp (hc ⟨n, rfl⟩) x, mul_inv_cancel_right]

/-- A central extension admits binary coordinates using any consistent table of quotient words.
Concatenation pairs in the word table give zero cocycle values. -/
theorem centralTwo_coordinates_of_words (S : GroupExtension CentralTwo H Q)
    (hc : S.inl.range ≤ Subgroup.center H)
    (words : Q → List Q) (hw : ∀ q, (words q).prod = q) (h1 : words 1 = []) :
    ∃ (c : Q → Q → ZMod 2) (h : IsCentralTwoCocycle c),
      (∀ a b, words (a * b) = words a ++ words b → c a b = 0) ∧
      ∃ e : @MulEquiv (Q × ZMod 2) H (centralTwoGroup c h).toMul gH.toMul,
        ∀ x, S.rightHom (e x) = x.1 := by
  let s := wordSection S words hw
  let c (q r : Q) := (s.factorSet q r).toAdd
  let e : Q × ZMod 2 ≃ H :=
    ((Equiv.prodComm Q (ZMod 2)).trans
      (Multiplicative.ofAdd.prodCongr (Equiv.refl Q))).trans s.coordinateEquiv
  have hmul (x y : Q × ZMod 2) : e (centralTwoProduct c x y) = e x * e y := by
    have h := s.coordinateEquiv_mul (Multiplicative.ofAdd x.2) (Multiplicative.ofAdd y.2) x.1 y.1
    rw [central_conjAct_eq_one S hc, MulAut.one_apply] at h
    exact h
  have hleft (q : Q) : c 1 q = 0 := congrArg Multiplicative.toAdd
    (s.factorSet_one_left (wordSection_one S words hw h1) q)
  have hright (q : Q) : c q 1 = 0 := congrArg Multiplicative.toAdd
    (s.factorSet_one_right (wordSection_one S words hw h1) q)
  have hassoc (a b d : Q) : c a b + c (a * b) d = c b d + c a (b * d) := by
    have hh := congrArg Prod.snd (e.injective (show
      e (centralTwoProduct c (centralTwoProduct c (a, 0) (b, 0)) (d, 0)) =
        e (centralTwoProduct c (a, 0) (centralTwoProduct c (b, 0) (d, 0))) by
      simp only [hmul, mul_assoc]))
    simpa only [centralTwoProduct, zero_add, add_zero] using hh
  let h : IsCentralTwoCocycle c := ⟨hassoc, hleft, hright⟩
  let f : @MulEquiv (Q × ZMod 2) H (centralTwoGroup c h).toMul gH.toMul :=
    @MulEquiv.mk (Q × ZMod 2) H (centralTwoGroup c h).toMul gH.toMul e hmul
  refine ⟨c, h, ?_, f, ?_⟩
  · intro a b hab
    exact congrArg Multiplicative.toAdd (wordSection_factorSet_eq_one S words hw hab)
  · intro x
    change S.rightHom (S.inl (Multiplicative.ofAdd x.2) * s x.1) = x.1
    rw [map_mul, S.rightHom_inl, one_mul, GroupExtension.Section.rightHom_section]

/-- A central order-two subgroup and a quotient isomorphism give a group extension. -/
noncomputable def centralTwoExtensionOfQuotient (Z : Subgroup H) [Z.Normal]
    (hZ : Nat.card Z = 2) (e : H ⧸ Z ≃* Q) : GroupExtension CentralTwo H Q := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hTwo : Nat.card CentralTwo = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let j : CentralTwo ≃* Z := mulEquivOfPrimeCardEq hTwo hZ
  let φ := e.toMonoidHom.comp (QuotientGroup.mk' Z)
  have hφ : φ.ker = Z := by
    ext x
    change e (QuotientGroup.mk' Z x) = 1 ↔ x ∈ Z
    rw [← e.map_one, e.injective.eq_iff, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  refine
    { inl := Z.subtype.comp j.toMonoidHom
      rightHom := φ
      inl_injective := Subtype.coe_injective.comp j.injective
      range_inl_eq_ker_rightHom := ?_
      rightHom_surjective := e.surjective.comp (QuotientGroup.mk'_surjective Z) }
  rw [hφ]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (j y).property
  · intro hx
    obtain ⟨y, hy⟩ := j.surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩


@[simp]
theorem centralTwoExtensionOfQuotient_rightHom (Z : Subgroup H) [Z.Normal]
    (hZ : Nat.card Z = 2) (e : H ⧸ Z ≃* Q) (x : H) :
    (centralTwoExtensionOfQuotient Z hZ e).rightHom x = e (QuotientGroup.mk' Z x) := rfl

theorem centralTwoExtensionOfQuotient_range (Z : Subgroup H) [Z.Normal]
    (hZ : Nat.card Z = 2) (e : H ⧸ Z ≃* Q) :
    (centralTwoExtensionOfQuotient Z hZ e).inl.range = Z := by
  rw [(centralTwoExtensionOfQuotient Z hZ e).range_inl_eq_ker_rightHom]
  ext x
  rw [MonoidHom.mem_ker, centralTwoExtensionOfQuotient_rightHom,
    ← e.map_one, e.injective.eq_iff, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']

end Erdos1160

/-- info: 'Erdos1160.centralTwo_coordinates_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralTwo_coordinates_of_words
