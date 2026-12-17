module

public import Erdos1160.DihedralJointRotationFiber
public import Erdos1160.MixedDihedralRotationCount
public import Erdos1160.FrattiniImageSylowThree
public import Erdos1160.RankTwoGroup
public import Erdos1160.MixedClassTwoFixedSquareLiftBudget
import Erdos1160.BinarySquareZeroCount
import Erdos1160.BinaryTernaryInverterBounds

/-!
# Weighted dihedral fibers from fixed-square lift bounds

For a fixed reflection square, sum the lift counts by the rank of the
binary reflection action. The uniform numerical bound applies before
summing over the rotation representatives.
-/

@[expose] public section

namespace Erdos1160

local instance mixedDihedralFixedSquarePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The finite-group input counts lifts of a given binary involution with
a prescribed reflection square. -/
def FixedSquareBinaryLiftBound {N : Type*} [Group N] (n d : ℕ)
    (q : (N ⧸ exponentTwoLayer (⊤ : Subgroup N)) ≃* Multiplicative (Fin d → ZMod 2)) : Prop :=
  ∀ (A : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)), A.comp A = LinearMap.id →
    ∀ x : N, Nat.card {a : MulAut N //
      (∀ g : N, Multiplicative.toAdd (q (QuotientGroup.mk (a g))) =
        A (Multiplicative.toAdd (q (QuotientGroup.mk g)))) ∧ a ^ 2 = MulAut.conj x} ≤
      2 ^ ((d - Module.finrank (ZMod 2) (A + LinearMap.id).range) * (n - d))

private def exponentTwoQuotientAction (N : Type*) [Group N] :
    MulAut N →* MulAut (N ⧸ exponentTwoLayer (⊤ : Subgroup N)) where
  toFun a := QuotientGroup.congr _ _ a (by
    rw [exponentTwoLayer_map _ _ a.surjective, Subgroup.map_top_of_surjective _ a.surjective])
  map_one' := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
    rfl
  map_mul' a b := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
    rfl

private def exponentTwoQuotientLinearAction {N : Type*} [Group N] {d : ℕ}
    (q : (N ⧸ exponentTwoLayer (⊤ : Subgroup N)) ≃* Multiplicative (Fin d → ZMod 2)) :
    MulAut N →* ((Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)) :=
  (binaryMulAutLinearEquiv _).toMonoidHom.comp
    ((MulAut.congr q).toMonoidHom.comp (exponentTwoQuotientAction N))

private theorem exponentTwoQuotientLinearAction_apply_mk {N : Type*} [Group N] {d : ℕ}
    (q : (N ⧸ exponentTwoLayer (⊤ : Subgroup N)) ≃* Multiplicative (Fin d → ZMod 2))
    (a : MulAut N) (g : N) :
    exponentTwoQuotientLinearAction q a (Multiplicative.toAdd (q (QuotientGroup.mk g))) =
      Multiplicative.toAdd (q (QuotientGroup.mk (a g))) := by
  change Multiplicative.toAdd
    (q (exponentTwoQuotientAction N a (q.symm (q (QuotientGroup.mk g))))) = _
  rw [q.symm_apply_apply]
  rfl

private theorem exponentTwoQuotientLinearAction_conj {N : Type*} [Group N] {d : ℕ}
    (q : (N ⧸ exponentTwoLayer (⊤ : Subgroup N)) ≃* Multiplicative (Fin d → ZMod 2))
    (x : N) : exponentTwoQuotientLinearAction q (MulAut.conj x) = 1 := by
  let π := q.toMonoidHom.comp (QuotientGroup.mk' (exponentTwoLayer (⊤ : Subgroup N)))
  have hπ : Function.Surjective π := q.surjective.comp (QuotientGroup.mk'_surjective _)
  apply LinearEquiv.ext
  intro v
  obtain ⟨g, hg⟩ := hπ (Multiplicative.ofAdd v)
  have hv : Multiplicative.toAdd (q (QuotientGroup.mk g)) = v :=
    congrArg Multiplicative.toAdd hg
  rw [← hv, exponentTwoQuotientLinearAction_apply_mk]
  change Multiplicative.toAdd (π (x * g * x⁻¹)) = Multiplicative.toAdd (π g)
  simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_comm_assoc]

/-- At a prescribed square, summing by binary reflection rank bounds the
number of reflection automorphisms. -/
theorem card_fixed_square_mulAut_le_of_binary_lift_bound {N : Type*} [Group N] [Finite N]
    {n d : ℕ} (hd : d ≤ n)
    (q : (N ⧸ exponentTwoLayer (⊤ : Subgroup N)) ≃* Multiplicative (Fin d → ZMod 2))
    (hLift : FixedSquareBinaryLiftBound n d q) (x : N) :
    Nat.card {a : MulAut N // a ^ 2 = MulAut.conj x} ≤
      4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) := by
  classical
  let V := Fin d → ZMod 2
  let φ := exponentTwoQuotientLinearAction q
  let X := {a : MulAut N // a ^ 2 = MulAut.conj x}
  let rank (A : V ≃ₗ[ZMod 2] V) := Module.finrank (ZMod 2) (A.toLinearMap + LinearMap.id).range
  let T (r : Fin (d + 1)) := {A : V ≃ₗ[ZMod 2] V // Function.Involutive A ∧ rank A = r.val}
  let L (r : Fin (d + 1)) (A : T r) := {a : MulAut N //
    (∀ g : N, Multiplicative.toAdd (q (QuotientGroup.mk (a g))) =
      A.val (Multiplicative.toAdd (q (QuotientGroup.mk g)))) ∧ a ^ 2 = MulAut.conj x}
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite (V ≃ₗ[ZMod 2] V) :=
    Finite.of_injective (fun A : V ≃ₗ[ZMod 2] V => (A : V → V)) DFunLike.coe_injective
  have hV : Module.finrank (ZMod 2) V = d := by
    dsimp [V]
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrank (A : V ≃ₗ[ZMod 2] V) : rank A ≤ d :=
    (Submodule.finrank_le (A.toLinearMap + LinearMap.id).range).trans_eq hV
  have hinv (a : X) : Function.Involutive (φ a.val) := by
    have h : (φ a.val) ^ 2 = 1 := by
      rw [← map_pow, a.property, exponentTwoQuotientLinearAction_conj]
    intro v
    exact congrArg (fun A : V ≃ₗ[ZMod 2] V => A v) h
  let Y := Σ (r : Fin (d + 1)) (A : T r), L r A
  let code (a : X) : Y :=
    ⟨⟨rank (φ a.val), Nat.lt_succ_of_le (hrank _)⟩, ⟨φ a.val, hinv a, rfl⟩,
      ⟨a.val, fun g => (exponentTwoQuotientLinearAction_apply_mk q a.val g).symm, a.property⟩⟩
  have hcode : Function.Injective code := fun _ _ h =>
    Subtype.ext (congrArg (fun v : Y => v.2.2.val) h)
  have hT (r : Fin (d + 1)) : Nat.card (T r) ≤ 4 * 2 ^ (2 * r.val * (d - r.val)) := by
    simpa only [T, rank, hV, Nat.mul_assoc] using
      (card_binary_involutive_linear_equiv_rank_le (V := V) r.val)
  have hL (r : Fin (d + 1)) (A : T r) :
      Nat.card (L r A) ≤ 2 ^ ((d - r.val) * (n - d)) := by
    have hi : A.val.toLinearMap.comp A.val.toLinearMap = LinearMap.id :=
      LinearMap.ext (A.property.1 ·)
    have h := hLift A.val.toLinearMap hi x
    change Nat.card (L r A) ≤ 2 ^ ((d - rank A.val) * (n - d)) at h
    rwa [A.property.2] at h
  have hbound (r : Fin (d + 1)) :
      Nat.card (Σ A : T r, L r A) ≤ 4 * 2 ^ ((n + d) ^ 2 / 8) := by
    let : Fintype (T r) := Fintype.ofFinite _
    calc
      _ = ∑ A : T r, Nat.card (L r A) := Nat.card_sigma
      _ ≤ ∑ _ : T r, 2 ^ ((d - r.val) * (n - d)) :=
        Finset.sum_le_sum fun A _ => hL r A
      _ = Nat.card (T r) * 2 ^ ((d - r.val) * (n - d)) := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      _ ≤ (4 * 2 ^ (2 * r.val * (d - r.val))) * 2 ^ ((d - r.val) * (n - d)) :=
        Nat.mul_le_mul_right _ (hT r)
      _ = 4 * 2 ^ (2 * r.val * (d - r.val) + (d - r.val) * (n - d)) := by
        rw [mul_assoc, ← pow_add]
      _ ≤ _ := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (mixed_class_two_fixed_square_lift_rank_exponent_le hd
          (Nat.le_of_lt_succ r.isLt)))
  calc
    Nat.card X ≤ Nat.card Y := Nat.card_le_card_of_injective code hcode
    _ = ∑ r : Fin (d + 1), Nat.card (Σ A : T r, L r A) := Nat.card_sigma
    _ ≤ ∑ _ : Fin (d + 1), 4 * 2 ^ ((n + d) ^ 2 / 8) :=
      Finset.sum_le_sum fun r _ => hbound r
    _ = _ := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      ac_rfl

/-- A fixed rotation contributes at most the uniform fixed-square
reflection bound times the kernel order. -/
theorem gWith_dihedralLifts_fixed_rotation_weighted_le (N : Type) [Group N] [Finite N]
    {n d : ℕ} (hN : Nat.card N = 2 ^ n) (hd : d ≤ n)
    (q : (N ⧸ exponentTwoLayer (⊤ : Subgroup N)) ≃* Multiplicative (Fin d → ZMod 2))
    (hLift : FixedSquareBinaryLiftBound n d q) (σ : MulAut N) :
    gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3),
      ∃ l : S.DihedralLifts, S.conjAct l.rotation = σ) (Nat.card N * 6) ≤
      4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n := by
  let F := {x : N // σ x = x}
  let : Fintype F := Fintype.ofFinite _
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let B := 4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8)
  have hF : Nat.card F ≤ 2 ^ n := hN ▸ Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  calc
    _ ≤ ∑ x : F, Nat.card {g : MulAut N // g ^ 2 = MulAut.conj x.val ∧ True} :=
      gWith_dihedralLifts_fixed_rotation_le_of_joint_predicate_sum_le N σ (fun _ _ => True)
        (fun _ _ _ _ => trivial)
    _ ≤ ∑ _ : F, B := Finset.sum_le_sum fun x _ =>
      (Nat.card_le_card_of_injective (fun a : {g : MulAut N // g ^ 2 = MulAut.conj x.val ∧ True} =>
        (⟨a.val, a.property.1⟩ : {g : MulAut N // g ^ 2 = MulAut.conj x.val}))
        (fun _ _ h => Subtype.ext
          (congrArg (fun b : {g : MulAut N // g ^ 2 = MulAut.conj x.val} => b.val) h))).trans
        (card_fixed_square_mulAut_le_of_binary_lift_bound hd q hLift x.val)
    _ = B * Nat.card F := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left B hF

/-- The rotation-representative count combines with the weighted fixed-square
bound over a kernel of fixed order and generator rank. -/
theorem gWith_nontrivial_dihedral_rotation_fixed_square_lift_rank_le
    (N : Type) [Group N] [Finite N] {n : ℕ} (hN : Nat.card N = 2 ^ n)
    (q : (N ⧸ exponentTwoLayer (⊤ : Subgroup N)) ≃*
      Multiplicative (Fin (Group.rank N) → ZMod 2))
    (hLift : FixedSquareBinaryLiftBound n (Group.rank N) q) :
    let d := Group.rank N
    let s := (Higman.glCard d).factorization 3
    gWith (HasNontrivialDihedralRotation N) (Nat.card N * 6) ≤
      ((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let d := Group.rank N
  let s := (Higman.glCard d).factorization 3
  have hdiv := (exponentTwoLayer (⊤ : Subgroup N)).index_dvd_card
  rw [index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hN), hN] at hdiv
  have hd : d ≤ n := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hP : Nat.card P ≤ 3 ^ s :=
    Nat.le_of_dvd (by positivity)
      (card_sylow_three_frattini_image_dvd_gl_three_part (IsPGroup.of_card hN) P)
  have hrep : (Nat.card P - 1) / 2 ≤ (3 ^ s - 1) / 2 := by omega
  apply (gWith_nontrivial_dihedral_rotation_le_of_fiber_bound N hN P
    (fun σ _ => gWith_dihedralLifts_fixed_rotation_weighted_le N hN hd q hLift σ)).trans
  exact Nat.mul_le_mul_right _ hrep

end Erdos1160

/-- info: 'Erdos1160.gWith_dihedralLifts_fixed_rotation_weighted_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_dihedralLifts_fixed_rotation_weighted_le

/-- info: 'Erdos1160.gWith_nontrivial_dihedral_rotation_fixed_square_lift_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nontrivial_dihedral_rotation_fixed_square_lift_rank_le
