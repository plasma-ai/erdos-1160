module

public import Erdos1160.BinaryTernaryInverterSplit
public import Erdos1160.NormalTwoInvariantQuadraticCount
public import Erdos1160.MixedDihedralRotationCount
public import Erdos1160.HigmanClassTwo
public import Erdos1160.MixedOddThreeCoreRank

import all Erdos1160.NormalTwoInvariantQuadraticCount
import all Erdos1160.FrattiniRotationRepresentatives
import all Erdos1160.HigmanExtension
import Erdos1160.BinaryTernaryRotationConjugacy
import Erdos1160.FrattiniCoordinates
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Dihedral extensions with a marked quadratic rotation

The invariant quadratic kernel determines the binary core and the marked
rotation up to a change of coordinates and reversal of the rotation.
-/

@[expose] public section

open GroupExtension

namespace Erdos1160.Higman

private theorem congr_or_inv_of_frattini_eq {N : Type} [Group N] [Finite N]
    (hN : IsPGroup 2 N) {a b : MulAut N} (ha : orderOf a = 3) (hb : orderOf b = 3)
    (h : frattiniQuotientMulAut N a = frattiniQuotientMulAut N b) :
    ∃ e : MulAut N, MulAut.conj e a = b ∨ MulAut.conj e a = b⁻¹ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N))
    DFunLike.coe_injective
  let f := frattiniQuotientMulAut N
  have hker : ¬ 3 ∣ Nat.card f.ker := by
    obtain ⟨j, hj⟩ := (isPGroup_ker_frattiniQuotientMulAut N hN).exists_card_eq
    change Nat.card f.ker = 2 ^ j at hj
    rw [hj]
    exact fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  obtain ⟨e, he⟩ := conjugate_prime_subgroups_of_map_eq f hker
    (Subgroup.zpowers a) (Subgroup.zpowers b)
    ((Nat.card_zpowers a).trans ha) ((Nat.card_zpowers b).trans hb) (by
      rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers, h])
  have hm : MulAut.conj e a ∈ Subgroup.zpowers b := by
    rw [← he, MonoidHom.map_zpowers]
    exact Subgroup.mem_zpowers _
  have hne : MulAut.conj e a ≠ 1 := by
    intro h
    have ha' : a = 1 := (MulAut.conj e).injective (h.trans (map_one _).symm)
    simp [ha', orderOf_one] at ha
  exact ⟨e, eq_or_eq_inv_of_order_three_of_mem_zpowers hb hne hm⟩

/-- The first coordinate of a spanning quadratic chart identifies its Frattini quotient. -/
theorem exists_higman_frattini_first_coordinates {d k : ℕ} {b : Idx d → Fin k → ZMod 2} (hb : Spans b) :
    ∃ e : (HG b ⧸ frattini (HG b)) ≃* Multiplicative (Fin d → ZMod 2),
      ∀ x : HG b, e (QuotientGroup.mk x) = Multiplicative.ofAdd x.v := by
  let P := HG b
  let : Finite P := Finite.of_equiv _ (equivProd b).symm
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 P := IsPGroup.of_card (card_HG b)
  let π : P →* Multiplicative (Fin d → ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd x.v
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hπ : frattini P = π.ker := by
    apply le_antisymm
    · rw [← exponentTwoLayer_top_eq_frattini hP]
      exact exponentTwoLayer_top_le_ker π (fun _ _ => mul_comm _ _) (fun x => by
        rw [pow_two]
        change Multiplicative.ofAdd (x.v + x.v) = Multiplicative.ofAdd 0
        congr 1
        funext i
        exact CharTwo.add_self_eq_zero _)
    · intro x hx
      have hv : x.v = 0 := MonoidHom.mem_ker.mp hx
      have hx' := (mem_square_closure_HG_iff hb x).mpr hv
      apply (Subgroup.closure_le _).mpr _ hx'
      rintro _ ⟨y, rfl⟩
      rw [← exponentTwoLayer_top_eq_frattini hP]
      exact square_mem_exponentTwoLayer (Subgroup.mem_top y)
  let p := QuotientGroup.lift (frattini P) π hπ.le
  have hinj : Function.Injective p := (QuotientGroup.injective_lift_iff (frattini P) π hπ.le).mpr hπ
  have hsurj : Function.Surjective p := by
    intro v
    exact ⟨QuotientGroup.mk (⟨v.toAdd, 0⟩ : P), rfl⟩
  exact ⟨MulEquiv.ofBijective p ⟨hinj, hsurj⟩, fun _ => rfl⟩

private theorem frattini_eq_of_same_first_action {d k : ℕ} {b : Idx d → Fin k → ZMod 2}
    (hb : Spans b) {a a' : MulAut (HG b)} (A : AddAut (Fin d → ZMod 2))
    (ha : ∀ x : HG b, (a x).v = A x.v) (ha' : ∀ x : HG b, (a' x).v = A x.v) :
    frattiniQuotientMulAut (HG b) a = frattiniQuotientMulAut (HG b) a' := by
  obtain ⟨e, he⟩ := exists_higman_frattini_first_coordinates hb
  apply MulEquiv.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini (HG b)) q
  apply e.injective
  change e (frattiniQuotientMulAut (HG b) a (QuotientGroup.mk x)) =
    e (frattiniQuotientMulAut (HG b) a' (QuotientGroup.mk x))
  rw [frattiniQuotientMulAut_apply_mk, frattiniQuotientMulAut_apply_mk, he, he, ha, ha']

/-- The mixed extension has a spanning quadratic model with the prescribed action
on the binary Frattini quotient. -/
def HasNormalizedQuadraticDihedralModel {d : ℕ} (A : AddAut (Fin d → ZMod 2))
    (k : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ b : Idx d → Fin k → ZMod 2, Spans b ∧
    ∃ S : GroupExtension (HG b) E (DihedralGroup 3), ∃ l : S.DihedralLifts,
      orderOf (S.conjAct l.rotation) = 3 ∧ ∀ x : HG b, (S.conjAct l.rotation x).v = A x.v

/-- Count normalized dihedral extensions by their invariant quadratic kernels,
with one fixed-rotation fibre for each realized kernel. -/
theorem gWith_normalized_quadratic_dihedral_le_invariant_kernels {d k : ℕ}
    (A : AddAut (Fin d → ZMod 2)) (B : ℕ)
    (hB : ∀ (b : Idx d → Fin k → ZMod 2), Spans b → ∀ a : MulAut (HG b),
      orderOf a = 3 → (∀ x : HG b, (a x).v = A x.v) →
      gWith (fun E => ∃ S : GroupExtension (HG b) E (DihedralGroup 3),
        ∃ l : S.DihedralLifts, S.conjAct l.rotation = a) (Nat.card (HG b) * 6) ≤ B) :
    gWith (HasNormalizedQuadraticDihedralModel A k) (2 ^ (d + k) * 6) ≤
      Nat.card (InvariantQuadraticKernel d k A) * B := by
  classical
  let X := classesWith (HasNormalizedQuadraticDihedralModel A k) (2 ^ (d + k) * 6)
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, Nat.card E = 2 ^ (d + k) * 6 ∧
      HasNormalizedQuadraticDihedralModel A k E ∧ cls E = x.val := by
    obtain ⟨E, ⟨hcard, hE⟩, hcls⟩ := x.property
    exact ⟨E, hcard, hE, hcls⟩
  choose E hcard hE hcls using hrep
  choose b hb S l ha hA using hE
  let a (x : X) := (S x).conjAct (l x).rotation
  let code (x : X) : InvariantQuadraticKernel d k A :=
    ⟨(coefficientLinearMap (b x)).ker,
      coefficient_ker_invariant_of_action (hb x) A (a x) (hA x),
      ⟨(coefficientLinearMap (b x)).quotKerEquivOfSurjective
        ((coefficientLinearMap_surjective_iff (b x)).mpr (hb x))⟩⟩
  let I := Set.range code
  let rep (i : I) : X := i.property.choose
  have hrepcode (x : X) : code (rep ⟨code x, x, rfl⟩) = code x :=
    (⟨code x, x, rfl⟩ : I).property.choose_spec
  let Q (i : I) (G : FiniteGrp.{0}) := ∃ T : GroupExtension (HG (b (rep i))) G (DihedralGroup 3),
    ∃ u : T.DihedralLifts, T.conjAct u.rotation = a (rep i)
  let Y (i : I) := classesWith (Q i) (2 ^ (d + k) * 6)
  have hcover (x : X) : ∃ i : I, x.val ∈ Y i := by
    let i : I := ⟨code x, x, rfl⟩
    let y := rep i
    have hker : (coefficientLinearMap (b x)).ker = (coefficientLinearMap (b y)).ker :=
      congrArg Subtype.val (hrepcode x).symm
    obtain ⟨e, he⟩ := exists_higman_mulEquiv_preserving_first_of_coefficient_ker_eq (hb x) (hb y) hker
    let a' := MulAut.congr e (a x)
    have ha' : orderOf a' = 3 := ((MulAut.congr e).orderOf_eq _).trans (ha x)
    have hA' (v : HG (b y)) : (a' v).v = A v.v := by
      have hv := he (e.symm v)
      rw [MulEquiv.apply_symm_apply] at hv
      change (e (a x (e.symm v))).v = _
      rw [he, hA, ← hv]
    let : Finite (HG (b y)) := Finite.of_equiv _ (equivProd (b y)).symm
    have hp : IsPGroup 2 (HG (b y)) := IsPGroup.of_card (card_HG (b y))
    obtain ⟨f, hf⟩ := congr_or_inv_of_frattini_eq hp ha' (ha y)
      (frattini_eq_of_same_first_action (hb y) A hA' (hA y))
    let w := e.trans f
    let T := changeKernel w.symm (S x)
    let u := DihedralLifts.withKernel (l x) w.symm
    have hact : T.conjAct u.rotation = MulAut.conj f a' := by
      change (changeKernel w.symm (S x)).conjAct (l x).rotation = _
      rw [changeKernel_conjAct, MulEquiv.symm_symm]
      apply MulEquiv.ext
      intro v
      change w (a x (w.symm v)) = f (a' (f.symm v))
      rfl
    refine ⟨i, E x, ⟨hcard x, ?_⟩, hcls x⟩
    rcases hf with hf | hf
    · exact ⟨T, u, hact.trans hf⟩
    · refine ⟨DihedralLifts.reverseRotationExtension T, DihedralLifts.reverseRotation T u, ?_⟩
      rw [DihedralLifts.reverseRotation_conjAct, hact, hf, inv_inv]
  let encode (x : X) : Σ i : I, Y i := ⟨(hcover x).choose, x.val, (hcover x).choose_spec⟩
  have hencode : Function.Injective encode := fun _ _ h =>
    Subtype.ext (congrArg (fun p : Σ i : I, Y i => p.2.val) h)
  let : Finite (InvariantQuadraticKernel d k A) := Finite.of_injective
    (fun K : InvariantQuadraticKernel d k A => (K.val : Set (Idx d → ZMod 2)))
    (SetLike.coe_injective.comp Subtype.val_injective)
  let : Fintype I := Fintype.ofFinite I
  let (i : I) : Finite (Y i) := classesWith_finite _ _
  have hY (i : I) : Nat.card (Y i) ≤ B := by
    change gWith (Q i) (2 ^ (d + k) * 6) ≤ B
    simpa only [Q, card_HG] using
      hB (b (rep i)) (hb (rep i)) (a (rep i)) (ha (rep i)) (hA (rep i))
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Σ i : I, Y i) := Nat.card_le_card_of_injective encode hencode
    _ = ∑ i : I, Nat.card (Y i) := Nat.card_sigma
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ => hY i
    _ = Nat.card I * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card, Nat.cast_id]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- A cover of the order-three actions on the binary Frattini quotient
supplies normalized dihedral models for central elementary square cores. -/
theorem exists_normalized_quadratic_dihedral_model_of_action_cover
    {I : Type} {N : FiniteGrp.{0}} {n : ℕ} (hN : Nat.card N = 2 ^ n)
    (hS : HasCentralElementarySquares N) {E : FiniteGrp.{0}}
    (hE : HasNontrivialDihedralRotation N E) (A : I → AddAut (Fin (Group.rank N) → ZMod 2))
    (hcover : ∀ u : MulAut (Multiplicative (Fin (Group.rank N) → ZMod 2)), orderOf u = 3 →
      ∃ i : I, ∃ c : MulAut (Multiplicative (Fin (Group.rank N) → ZMod 2)),
        ∀ x, c (u x) = Multiplicative.ofAdd (A i (Multiplicative.toAdd (c x)))) :
    ∃ i : I, HasNormalizedQuadraticDihedralModel (A i) (n - Group.rank N) E := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let d := Group.rank N
  let hp : IsPGroup 2 N := IsPGroup.of_card hN
  obtain ⟨S, l, hne⟩ := hE
  let σ := S.conjAct l.rotation
  have hσ : orderOf σ = 3 := orderOf_eq_prime (by
    change S.conjAct l.rotation ^ 3 = 1
    rw [← map_pow, l.rotation_cube, map_one]) hne
  let f := frattiniQuotientMulAut N
  have hσne : f σ ≠ 1 := by
    intro h
    obtain ⟨j, hj⟩ := (isPGroup_ker_frattiniQuotientMulAut N hp).exists_card_eq
    let x : f.ker := ⟨σ, MonoidHom.mem_ker.mpr h⟩
    have hx : orderOf x = 3 := (Subgroup.orderOf_coe x).symm.trans hσ
    have hd := orderOf_dvd_natCard x
    rw [hx, show Nat.card f.ker = 2 ^ j from hj] at hd
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let u := MulAut.congr v (f σ)
  have hu3 : u ^ 3 = 1 := by
    change MulAut.congr v (f σ) ^ 3 = 1
    rw [← map_pow, ← map_pow, ← hσ, pow_orderOf_eq_one, map_one, map_one]
  have hu : orderOf u = 3 := orderOf_eq_prime hu3 fun h =>
    hσne ((MulAut.congr v).injective (h.trans (map_one _).symm))
  obtain ⟨i, c, hc⟩ := hcover u hu
  let F := Subgroup.closure (Set.range fun x : N => x ^ 2)
  let : F.Normal := Subgroup.normal_of_le_center hS.1
  obtain ⟨_, k, q, ι, _, hι, hker, hF⟩ := exists_higman_coordinates_of_squares_mem F hS.2
    (fun x => Subgroup.subset_closure ⟨x, rfl⟩)
  have hF' : F = frattini N := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x, rfl⟩
      rw [← exponentTwoLayer_top_eq_frattini hp]
      exact square_mem_exponentTwoLayer (Subgroup.mem_top x)
    · rw [← hF, hker, ← exponentTwoLayer_top_eq_frattini hp]
      exact exponentTwoLayer_top_le_ker q (fun _ _ => mul_comm _ _) (fun x => binary_squares_eq_one (q x))
  let π := (v.trans c).toMonoidHom.comp (QuotientGroup.mk' (frattini N))
  have hπ : π.ker = frattini N := by
    ext x
    rw [MonoidHom.mem_ker]
    change (v.trans c) (QuotientGroup.mk x) = 1 ↔ _
    rw [← (v.trans c).map_one, (v.trans c).injective.eq_iff, QuotientGroup.eq_one_iff]
  have hπc (x : N) : π (σ x) = Multiplicative.ofAdd (A i (Multiplicative.toAdd (π x))) := by
    have h := hc (v (QuotientGroup.mk x))
    change c (v (f σ (v.symm (v (QuotientGroup.mk x))))) = _ at h
    rw [MulEquiv.symm_apply_apply, frattiniQuotientMulAut_apply_mk] at h
    exact h
  obtain ⟨b, w, hw, h0⟩ := exists_higman_coordinates_of_central_extension_with_projection π ι
    ((v.trans c).surjective.comp (QuotientGroup.mk'_surjective _)) hι
    (hF.trans (hF'.trans hπ.symm)) (hπ.trans hF'.symm ▸ hS.1)
  have hcard := (card_HG b).symm.trans ((Nat.card_congr w.toEquiv).trans hN)
  have hn : d + k = n := Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) hcard
  have hk : n - d = k := by omega
  have hb : Spans b := spans_of_square_closure (fun t => by
    apply (mulEquiv_mem_square_closure_iff w ⟨0, t⟩).mp
    change w ⟨0, t⟩ ∈ F
    rw [h0, ← hF]
    exact ⟨Multiplicative.ofAdd t, rfl⟩)
  let T := changeKernel w S
  let l' := DihedralLifts.withKernel l w
  have hact : T.conjAct l'.rotation = MulAut.congr w.symm σ := by
    change (changeKernel w S).conjAct l.rotation = _
    exact changeKernel_conjAct w S l.rotation
  change ∃ i : I, HasNormalizedQuadraticDihedralModel (A i) (n - d) E
  rw [hk]
  refine ⟨i, b, hb, T, l', ?_, ?_⟩
  · rw [hact]
    exact ((MulAut.congr w.symm).orderOf_eq _).trans hσ
  · intro x
    apply Multiplicative.ofAdd.injective
    rw [hact, ← hw ((MulAut.congr w.symm σ) x)]
    change π (w (w.symm (σ (w x)))) = _
    simp only [MulEquiv.apply_symm_apply, hπc, hw, toAdd_ofAdd]

/-- Both Sylow subgroups are nonnormal, and a Sylow two-core has central
elementary squares and the specified rank. -/
def HasMixedOddThreeCentralSquareCore (n d : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalSylowTwo G ∧ ¬ HasNormalPrime 3 G ∧
    ∃ P : Sylow 2 G, Nat.card (P : Subgroup G).normalCore = 2 ^ n ∧
      Group.rank (P : Subgroup G).normalCore = d ∧ HasCentralElementarySquares (P : Subgroup G).normalCore

/-- Sum the marked counts for central-square mixed groups over a cover of
the order-three actions on the binary quotient. -/
theorem gWith_mixed_odd_three_central_square_core_le_marked_sum {I : Type} [Fintype I]
    {n d : ℕ} (hd : d ≤ n) (A : I → AddAut (Fin d → ZMod 2)) (B : I → ℕ)
    (hcover : ∀ u : MulAut (Multiplicative (Fin d → ZMod 2)), orderOf u = 3 →
      ∃ i : I, ∃ c : MulAut (Multiplicative (Fin d → ZMod 2)),
        ∀ x, c (u x) = Multiplicative.ofAdd (A i (Multiplicative.toAdd (c x))))
    (hB : ∀ i (b : Idx d → Fin (n - d) → ZMod 2), Spans b → ∀ a : MulAut (HG b),
      orderOf a = 3 → (∀ x : HG b, (a x).v = A i x.v) →
      gWith (fun E => ∃ S : GroupExtension (HG b) E (DihedralGroup 3),
        ∃ l : S.DihedralLifts, S.conjAct l.rotation = a) (Nat.card (HG b) * 6) ≤ B i) :
    gWith (HasMixedOddThreeCentralSquareCore n d) (2 ^ n * 6) ≤
      ∑ i, Nat.card (InvariantQuadraticKernel d (n - d) (A i)) * B i := by
  let Q (i : I) := HasNormalizedQuadraticDihedralModel (A i) (n - d)
  have hQ (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ n * 6)
      (h : HasMixedOddThreeCentralSquareCore n d E) : ∃ i : I, Q i E := by
    obtain ⟨htwo, hthree, P, hcard, hrank, hcentral⟩ := h
    let N := FiniteGrp.of (P : Subgroup E).normalCore
    have hrot : HasNontrivialDihedralRotation N E :=
      has_nontrivial_dihedral_rotation_of_both_nonnormal_on_core hE htwo hthree P
    change Group.rank N = d at hrank
    subst d
    exact exists_normalized_quadratic_dihedral_model_of_action_cover hcard hcentral hrot A hcover
  apply (gWith_le_sum_of_order_cover Q hQ).trans
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = gWith (Q i) (2 ^ (d + (n - d)) * 6) := by rw [Nat.add_sub_of_le hd]
    _ ≤ _ := gWith_normalized_quadratic_dihedral_le_invariant_kernels (A i) (B i) (hB i)

/-- There is at most one marked rotation for each positive half of the
moving dimension of the binary Frattini quotient. -/
theorem exists_quadratic_dihedral_rotation_cover (d : ℕ) :
    ∃ (I : Set (Fin (d / 2 + 1))) (A : I → (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)),
      (∀ i : I, 0 < i.val.val ∧ A i ^ 3 = 1 ∧
        Module.finrank (ZMod 2) (ternaryMoving (A i)) = 2 * i.val.val) ∧
      ∀ u : MulAut (Multiplicative (Fin d → ZMod 2)), orderOf u = 3 →
        ∃ i : I, ∃ c : MulAut (Multiplicative (Fin d → ZMod 2)),
          ∀ x, c (u x) = Multiplicative.ofAdd (A i (Multiplicative.toAdd (c x))) := by
  let V := Fin d → ZMod 2
  let L := V ≃ₗ[ZMod 2] V
  let I : Set (Fin (d / 2 + 1)) := {i | 0 < i.val ∧ ∃ u : L, u ^ 3 = 1 ∧
    Module.finrank (ZMod 2) (ternaryMoving u) = 2 * i.val}
  let A (i : I) : L := i.property.2.choose
  have hA (i : I) : A i ^ 3 = 1 ∧
      Module.finrank (ZMod 2) (ternaryMoving (A i)) = 2 * i.val.val := i.property.2.choose_spec
  let T := binaryMulAutLinearEquiv V
  refine ⟨I, A, fun i => ⟨i.property.1, hA i⟩, fun u hu => ?_⟩
  have hu3 : (T u) ^ 3 = 1 := by rw [← map_pow, ← hu, pow_orderOf_eq_one, map_one]
  have hune : T u ≠ 1 := by
    intro he
    have hu1 : u = 1 := T.injective (he.trans (map_one _).symm)
    simp [hu1, orderOf_one] at hu
  obtain ⟨k, hk, hmove⟩ := moving_finrank_eq_two_mul (T u) hu3 hune
  have hm := Submodule.finrank_le (ternaryMoving (T u))
  rw [hmove, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hm
  let i : I := ⟨⟨k, by omega⟩, hk, T u, hu3, hmove⟩
  obtain ⟨c, hc⟩ := exists_intertwiner_of_ternary_finrank_moving_eq hu3 (hA i).1
    (hmove.trans (hA i).2.symm)
  exact ⟨i, T.symm c, fun x => congrArg Multiplicative.ofAdd (hc (Multiplicative.toAdd x))⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_mixed_odd_three_central_square_core_le_marked_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_mixed_odd_three_central_square_core_le_marked_sum
