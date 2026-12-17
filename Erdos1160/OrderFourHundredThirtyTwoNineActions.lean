module

public import Erdos1160.SplitActionCount
import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.Order144NormalNine
import all Erdos1160.OrderFortyEightNormalTwo
import all Erdos1160.OrderOneHundredEightNormalBound
import Erdos1160.PointwiseSix
import all Erdos1160.TernarySylowTwoMatrices

/-!
# Actions on the elementary subgroup of order nine at order 432

For a complement of order 48, we conjugate its Sylow two action into a
fixed subgroup of order 16. A generator of a Sylow three subgroup can
then take any of the nine cube-one automorphism values.
-/

@[expose] public section

open CategoryTheory
open scoped MatrixGroups Pointwise

namespace Erdos1160

private abbrev Plane := FiniteGrp.of (Multiplicative (ZMod 3 × ZMod 3))
private abbrev GL₂ := GL (Fin 2) (ZMod 3)

private noncomputable def planeAutEquivGL : MulAut Plane ≃* GL₂ := by
  let V := Fin 2 → ZMod 3
  let W := ZMod 3 × ZMod 3
  let eV : Multiplicative W ≃* Multiplicative V :=
    (LinearEquiv.finTwoArrow (ZMod 3) (ZMod 3)).symm.toAddEquiv.toMultiplicative
  let eL : MulAut (Multiplicative V) ≃* (V ≃ₗ[ZMod 3] V) :=
    { toFun := fun f =>
        let a := AddEquiv.toMultiplicative.symm f
        { a with map_smul' := (a.toAddMonoidHom.toZModLinearMap 3).map_smul }
      invFun := fun f => f.toAddEquiv.toMultiplicative
      left_inv := fun f => MulEquiv.ext fun _ => rfl
      right_inv := fun f => LinearEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => LinearEquiv.ext fun _ => rfl }
  let eM : GL₂ ≃* (V ≃ₗ[ZMod 3] V) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  exact (MulAut.congr eV).trans (eL.trans eM.symm)

private def entryProduct (x y : Entries) : Entries :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
    x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private def cubeOneEntries (x : Entries) : Prop :=
  entryProduct (entryProduct x x) x = (1, 0, 0, 1)

private instance (x : Entries) : Decidable (cubeOneEntries x) := by
  unfold cubeOneEntries
  infer_instance

private theorem card_cube_one_entries : Nat.card {x : Entries // cubeOneEntries x} = 9 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem card_cube_one_ternary_gl_le : Nat.card {x : GL₂ // x ^ 3 = 1} ≤ 9 := by
  let entries (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) : Entries := (A 0 0, A 0 1, A 1 0, A 1 1)
  have hentries (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) : entriesMatrix (entries A) = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  let f (x : {x : GL₂ // x ^ 3 = 1}) : {a : Entries // cubeOneEntries a} := ⟨entries x.val.val, by
    change entriesMul (entriesMul (entries _) (entries _)) (entries _) = entriesOne
    apply entriesMatrix_injective
    rw [entriesMatrix_mul, entriesMatrix_mul, hentries, entriesMatrix_one]
    have h := congrArg (fun X : GL₂ => X.val) x.property
    simpa only [show (3 : ℕ) = 2 + 1 by rfl, pow_succ _ 2, pow_two,
      Units.val_mul, Units.val_one] using h⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Units.ext
    have he := congrArg (fun z : {a : Entries // cubeOneEntries a} => entriesMatrix z.val) h
    simpa only [f, hentries] using he
  exact (Nat.card_le_card_of_injective f hf).trans_eq card_cube_one_entries

private theorem card_cube_one_plane_le : Nat.card {a : MulAut Plane // a ^ 3 = 1} ≤ 9 := by
  let f (x : {a : MulAut Plane // a ^ 3 = 1}) : {x : GL₂ // x ^ 3 = 1} :=
    ⟨planeAutEquivGL x, by rw [← map_pow, x.property, map_one]⟩
  exact (Nat.card_le_card_of_injective f (fun _ _ h =>
    Subtype.ext (planeAutEquivGL.injective (congrArg Subtype.val h)))).trans card_cube_one_ternary_gl_le

private theorem exists_plane_sylow_two :
    ∃ S : Sylow 2 (MulAut Plane), Nat.card S = 16 ∧ Nat.card {s : S // s ^ 2 = 1} = 6 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨T, hT, hs⟩ := exists_sylow_two_ternary_two
  let U := (T : Subgroup GL₂).comap planeAutEquivGL.toMonoidHom
  have hMap : U.map planeAutEquivGL.toMonoidHom = T :=
    Subgroup.map_comap_eq_self_of_surjective planeAutEquivGL.surjective _
  let e : U ≃* T := (Subgroup.equivMapOfInjective U planeAutEquivGL.toMonoidHom
    planeAutEquivGL.injective).trans (MulEquiv.subgroupCongr hMap)
  have hU : Nat.card U = 16 := (Nat.card_congr e.toEquiv).trans hT
  have hp : IsPGroup 2 U := IsPGroup.of_card (n := 4) hU
  have hIndex : U.index = 3 := by
    have h := U.card_mul_index
    rw [hU, Nat.card_congr planeAutEquivGL.toEquiv] at h
    have hGL : Nat.card GL₂ = 48 :=
      (Matrix.card_GL_field (𝔽 := ZMod 3) 2).trans (by decide +kernel)
    omega
  have hSquares : Nat.card {u : U // u ^ 2 = 1} = Nat.card {t : T // t ^ 2 = 1} :=
    Nat.le_antisymm (card_square_one_le_of_injective e.toMonoidHom e.injective)
      (card_square_one_le_of_injective e.symm.toMonoidHom e.symm.injective)
  exact ⟨hp.toSylow (by rw [hIndex]; decide), hU, hSquares.trans hs⟩

private theorem action_restriction_card_le {P : Type} [Group P] [Finite P] [Fact (Nat.Prime 2)]
    (hP : Nat.card P = 16) (S : Sylow 2 (MulAut Plane))
    (hS : Nat.card S = 16) (hs : Nat.card {s : S // s ^ 2 = 1} = 6) :
    Nat.card (P →* S) ≤ 4096 := by
  have hr := rank_le_of_card_two_pow P (show Nat.card P = 2 ^ 4 from hP)
  by_cases hl : Group.rank P ≤ 3
  · exact card_monoidHom_le_card_pow_rank.trans (by
      rw [hS]
      exact Nat.pow_le_pow_right (by decide : 0 < 16) hl)
  have hrank : Group.rank P = 4 := by omega
  obtain ⟨e⟩ := (cls_eq_iff (FiniteGrp.of P) (FiniteGrp.of (Multiplicative (Fin 4 → ZMod 2)))).mp
    (cls_eq_binaryFour_of_rank (IsPGroup.of_card (n := 4) hP) hP hrank)
  let e' : P ≃* Multiplicative (Fin 4 → ZMod 2) := e
  have hsq (x : P) : x ^ 2 = 1 := by
    apply e'.injective
    rw [map_pow, map_one, pow_two]
    apply Multiplicative.toAdd.injective
    funext i
    change (e' x).toAdd i + (e' x).toAdd i = 0
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide +revert +kernel, zero_mul]
  have hbound : Nat.card {s : S // s ^ 2 = 1} ^ Group.rank P ≤ 4096 := by
    rw [hs, hrank]
    decide
  exact (card_square_one_action_hom_le hsq).trans hbound

private theorem fixed_complement_plane_splits_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 48) : gWith (HasSplitPresentation Plane Q) 432 ≤ 36864 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨S, hS, hs⟩ := exists_plane_sylow_two
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  have hP : Nat.card P = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 3) hQ (by decide)).1
  have hR : Nat.card R = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 16) (by simpa using hQ) (by decide)).1
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := R) 3 (by rw [hR])
  have horder : orderOf (z : Q) = 3 := (Subgroup.orderOf_coe z).trans hz
  have hzp : Subgroup.zpowers (z : Q) = (R : Subgroup Q) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, horder, hR]
  have hgen : Subgroup.closure ((P : Set Q) ∪ {(z : Q)}) = ⊤ := by
    rw [Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, hzp]
    change Subgroup.closure ((P : Subgroup Q) : Set Q) ⊔ (R : Subgroup Q) = ⊤
    rw [Subgroup.closure_eq]
    apply Subgroup.eq_top_of_card_eq
    apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _)
    rw [hQ]
    exact Nat.lcm_dvd (hP ▸ Subgroup.card_dvd_of_le le_sup_left)
      (hR ▸ Subgroup.card_dvd_of_le le_sup_right)
  let : Finite (MulAut Plane) :=
    Finite.of_injective (fun f : MulAut Plane => (f : Plane → Plane)) DFunLike.coe_injective
  let : Finite (Q →* MulAut Plane) :=
    Finite.of_injective (fun f : Q →* MulAut Plane => (f : Q → MulAut Plane)) DFunLike.coe_injective
  let : Finite (P →* S) :=
    Finite.of_injective (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  let A := {φ : Q →* MulAut Plane // ∀ x : P, φ x ∈ (S : Subgroup (MulAut Plane))}
  have hzpow : (z : Q) ^ 3 = 1 :=
    (congrArg (fun n : ℕ => (z : Q) ^ n) horder.symm).trans (pow_orderOf_eq_one _)
  let encode (φ : A) : (P →* S) × {a : MulAut Plane // a ^ 3 = 1} :=
    (((φ.val.comp (P : Subgroup Q).subtype).codRestrict _ φ.property),
      ⟨φ.val z, by rw [← map_pow, hzpow, map_one]⟩)
  have hi : Function.Injective encode := by
    intro φ ψ h
    apply Subtype.ext
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro x hx
    rcases hx with hx | hx
    · exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.fst h) (⟨x, hx⟩ : P))
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact congrArg (fun c => (c.2 : MulAut Plane)) h
  apply gWith_split_le_of_representatives Plane Q 432 36864
  refine ⟨A, inferInstance, Subtype.val, ?_, ?_⟩
  · calc
      _ ≤ Nat.card ((P →* S) × {a : MulAut Plane // a ^ 3 = 1}) :=
        Nat.card_le_card_of_injective encode hi
      _ = _ := Nat.card_prod _ _
      _ ≤ 36864 := Nat.mul_le_mul (action_restriction_card_le hP S hS hs) card_cube_one_plane_le
  · intro φ
    let θ := φ.comp (P : Subgroup Q).subtype
    have hθ : IsPGroup 2 θ.range := P.isPGroup'.of_surjective θ.rangeRestrict θ.rangeRestrict_surjective
    obtain ⟨T, hT⟩ := hθ.exists_le_sylow
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (MulAut Plane) T S
    have hmap := congrArg (fun U : Sylow 2 (MulAut Plane) => (U : Subgroup (MulAut Plane))) ha
    rw [Sylow.coe_subgroup_smul] at hmap
    let χ := (MulAut.conj a).toMonoidHom.comp φ
    have hχ (x : P) : χ x ∈ (S : Subgroup (MulAut Plane)) := by
      rw [← hmap]
      exact Subgroup.mem_map.mpr ⟨θ x, hT ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨χ, hχ⟩, ⟨SemidirectProduct.congr' (φ₁ := φ) a (MulEquiv.refl Q)⟩⟩

/-- At most 2322432 groups of order 432 split over an elementary abelian
kernel of order nine, up to isomorphism. -/
theorem order_four_hundred_thirty_two_plane_splits_le :
    gWith (fun G => ∃ Q : FiniteGrp.{0}, Nat.card Q = 48 ∧
      HasSplitPresentation (FiniteGrp.of (Multiplicative (ZMod 3 × ZMod 3))) Q G) 432 ≤ 2322432 := by
  refine (gWith_by_kernel_le (fun Q G => HasSplitPresentation Plane Q G) 48 432 36864 ?_
    fixed_complement_plane_splits_le).trans (Nat.mul_le_mul_right _ g_forty_eight_le_sixty_three)
  rintro Q Q' G e ⟨φ, ⟨f⟩⟩
  exact ⟨_, ⟨f.trans (SemidirectProduct.congr' (MulEquiv.refl Plane) e.symm)⟩⟩

end Erdos1160

/--
info: 'Erdos1160.order_four_hundred_thirty_two_plane_splits_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_four_hundred_thirty_two_plane_splits_le
