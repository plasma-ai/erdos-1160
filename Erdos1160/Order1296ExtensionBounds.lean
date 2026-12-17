module

public import Erdos1160.AbelianExtensionSylowCount
public import Erdos1160.OddExtensionFibers

import all Erdos1160.OrderFourHundredThirtyTwoNineActions
import all Erdos1160.OrderFourHundredThirtyTwoSharp
import all Erdos1160.OrderSixteenTernarySylowActions
import Erdos1160.PrimeMatrixActionCount
import Erdos1160.SylowActionCount
import Erdos1160.TernaryGLThreeCubeOne

/-!
# Fixed-quotient extension counts at order 1296
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem card_coordinate_group (p r : ℕ) :
    Nat.card (ElementaryAbelianCoordinates p r) = p ^ r := by
  change Nat.card (Fin r → ZMod p) = _
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]

private theorem card_coordinate_automorphisms (p r : ℕ) [Fact p.Prime] :
    Nat.card (MulAut (ElementaryAbelianCoordinates p r)) =
      ∏ j : Fin r, (p ^ r - p ^ j.val) := by
  rw [Nat.card_congr (primeCoordinateMulAutEquivGL p r).toEquiv,
    Matrix.card_GL_field (𝔽 := ZMod p), ZMod.card]

private theorem order1296_extension_le_of_normalized_action_bound
    {p q r B : ℕ} [Fact p.Prime] [Fact q.Prime] (Q : FiniteGrp.{0})
    (R : Sylow q Q) (T : Sylow q (MulAut (ElementaryAbelianCoordinates p r)))
    (hB : Nat.card {φ : Q →* MulAut (ElementaryAbelianCoordinates p r) //
        ∀ x : R, φ x ∈ T} ≤ B) :
    gWith (fun E => Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E Q))
      (p ^ r * Nat.card Q) ≤ B * (p ^ r) ^ ((Nat.card Q).factorization p + 1).choose 2 := by
  let N := ElementaryAbelianCoordinates p r
  let : Finite (MulAut N) := Finite.of_injective
    (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let P : Sylow p Q := default
  let A : Set (Q →* MulAut N) := {φ | ∀ x : R, φ x ∈ T}
  have hN := card_coordinate_group p r
  have hcop : (Nat.card N).Coprime P.index := by
    rw [hN]
    exact ((Fact.out : p.Prime).coprime_pow_of_not_dvd P.not_dvd_index).symm
  have h := gWith_abelian_extension_le_of_action_cover N Q P.toSubgroup
    P.card_eq_multiplicity hcop A (fun _ E =>
      exists_conj_normalized_sylow_action R T E.quotientAction)
  rw [hN] at h
  exact h.trans (Nat.mul_le_mul_right _ hB)

private theorem order1296_extension_le_of_sylow_normalization
    (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] (Q : FiniteGrp.{0}) :
    let a := Nat.card Q
    let b := ∏ j : Fin r, (p ^ r - p ^ j.val)
    gWith (fun E => Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E Q))
      (p ^ r * a) ≤
        (q ^ b.factorization q) ^ a.factorization q *
          b ^ (∑ s ∈ a.primeFactors.erase q, a.factorization s) *
          (p ^ r) ^ (a.factorization p + 1).choose 2 := by
  dsimp only
  let N := ElementaryAbelianCoordinates p r
  let : Finite (MulAut N) := Finite.of_injective
    (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let R : Sylow q Q := default
  let T : Sylow q (MulAut N) := default
  have hB := card_sylow_normalized_actions_le R T
  rw [T.card_eq_multiplicity, card_coordinate_automorphisms p r] at hB
  exact order1296_extension_le_of_normalized_action_bound Q R T hB

private theorem card_normalized_actions_of_sylow_pair
    {Q A : Type} [Group Q] [Finite Q] [Group A] [Finite A] {p q : ℕ}
    (P : Sylow p Q) (R : Sylow q Q) (T : Sylow p A)
    (hgen : P.toSubgroup ⊔ R.toSubgroup = ⊤) :
    Nat.card {φ : Q →* A // ∀ x : P, φ x ∈ T} ≤
      Nat.card (P →* T) * Nat.card (R →* A) := by
  let : Finite (P →* T) := Finite.of_injective
    (fun f : P →* T => (f : P → T)) DFunLike.coe_injective
  let : Finite (R →* A) := Finite.of_injective
    (fun f : R →* A => (f : R → A)) DFunLike.coe_injective
  let X := {φ : Q →* A // ∀ x : P, φ x ∈ T}
  let code (φ : X) : (P →* T) × (R →* A) :=
    ((φ.val.comp P.toSubgroup.subtype).codRestrict T.toSubgroup φ.property,
      φ.val.comp R.toSubgroup.subtype)
  have hinj : Function.Injective code := by
    intro φ ψ he
    have hP : P.toSubgroup ≤ φ.val.eqLocus ψ.val := by
      intro x hx
      exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.fst he) (⟨x, hx⟩ : P))
    have hR : R.toSubgroup ≤ φ.val.eqLocus ψ.val := by
      intro x hx
      exact DFunLike.congr_fun (congrArg Prod.snd he) (⟨x, hx⟩ : R)
    exact Subtype.ext (MonoidHom.ext fun x =>
      sup_le hP hR (hgen.symm ▸ Subgroup.mem_top x))
  exact (Nat.card_le_card_of_injective code hinj).trans_eq (Nat.card_prod _ _)

private theorem card_hom_le_cube_one_pow_rank {P A : Type}
    [Group P] [Finite P] [Group A] [Finite A]
    (h : (Nat.card P).gcd (Nat.card A) ∣ 3) :
    Nat.card (P →* A) ≤ Nat.card {x : A // x ^ 3 = 1} ^ Group.rank P := by
  classical
  obtain ⟨S, hS, hgen⟩ := Group.rank_spec P
  let code (φ : P →* A) (x : S) : {a : A // a ^ 3 = 1} := ⟨φ x, by
    have hx := (orderOf_map_dvd φ (x : P)).trans (orderOf_dvd_natCard (x : P))
    exact orderOf_dvd_iff_pow_eq_one.mp ((Nat.dvd_gcd hx (orderOf_dvd_natCard (φ x))).trans h)⟩
  have hinj : Function.Injective code := by
    intro φ ψ he
    exact MonoidHom.eq_of_eqOn_dense hgen fun x hx =>
      congrArg Subtype.val (congrFun he ⟨x, hx⟩)
  have hcard : Nat.card S = Group.rank P := by simpa [Nat.card_eq_fintype_card] using hS
  exact (Nat.card_le_card_of_injective code hinj).trans_eq (by rw [Nat.card_fun, hcard])

private theorem card_cube_one_mulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    Nat.card {a : A // a ^ 3 = 1} = Nat.card {b : B // b ^ 3 = 1} := by
  apply Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_)
  change x ^ 3 = 1 ↔ e x ^ 3 = 1
  rw [← map_pow, ← map_one (f := e), e.injective.eq_iff]

private theorem order1296_extension_ternary_two_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 144) :
    gWith (fun E => Nonempty (GroupExtension (ElementaryAbelianCoordinates 3 2) E Q)) 1296 ≤ 29288304 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := ElementaryAbelianCoordinates 3 2
  let K := FiniteGrp.of (Multiplicative (ZMod 3 × ZMod 3))
  let D := MulAut N
  let : Finite D := Finite.of_injective (fun f : D => (f : N → N)) DFunLike.coe_injective
  let e : K ≃* N := (LinearEquiv.finTwoArrow (ZMod 3) (ZMod 3)).symm.toAddEquiv.toMultiplicative
  let eD := MulAut.congr e
  obtain ⟨U, ⟨eU⟩⟩ := exists_sylow_two_equiv_ternaryTwoSubgroup
  let T : Sylow 2 D := U.mapSurjective (f := eD.toMonoidHom) eD.surjective
  let eUT : U ≃* T := U.toSubgroup.equivMapOfInjective eD.toMonoidHom eD.injective
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  have hP : Nat.card P = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 9) hQ (by decide)).1
  have hR : Nat.card R = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 2) (k := 16) hQ (by decide)).1
  have hgen : P.toSubgroup ⊔ R.toSubgroup = ⊤ :=
    (Subgroup.isComplement'_of_coprime (by rw [hP, hR, hQ]) (by rw [hP, hR]; decide)).sup_eq_top
  have hPact := card_order_sixteen_ternary_plane_actions_le hP (eUT.symm.trans eU)
  have hD : Nat.card D = 48 := (card_coordinate_automorphisms 3 2).trans (by decide +kernel)
  have hCube : Nat.card {x : D // x ^ 3 = 1} ≤ 9 :=
    (card_cube_one_mulEquiv (primeCoordinateMulAutEquivGL 3 2)).trans_le card_cube_one_ternary_gl_le
  have hRact : Nat.card (R →* D) ≤ 81 :=
    (card_hom_le_cube_one_pow_rank (P := R) (A := D) (by rw [hR, hD]; decide)).trans
      ((Nat.pow_le_pow_left hCube _).trans
        (Nat.pow_le_pow_right (by decide) (rank_le_of_card_prime_pow R Nat.prime_three (a := 2) hR)))
  have hB := (card_normalized_actions_of_sylow_pair P R T hgen).trans (Nat.mul_le_mul hPact hRact)
  have h := order1296_extension_le_of_normalized_action_bound Q P T hB
  rw [hQ] at h
  exact h.trans (by decide +kernel)

private theorem order1296_extension_ternary_three_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 48) :
    gWith (fun E => Nonempty (GroupExtension (ElementaryAbelianCoordinates 3 3) E Q)) 1296 ≤ 20639121408 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := ElementaryAbelianCoordinates 3 3
  let D := MulAut N
  let : Finite D := Finite.of_injective (fun f : D => (f : N → N)) DFunLike.coe_injective
  let T : Sylow 2 D := default
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  have hP : Nat.card P = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 3) hQ (by decide)).1
  have hR : Nat.card R = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 16) hQ (by decide)).1
  have hgen : P.toSubgroup ⊔ R.toSubgroup = ⊤ :=
    (Subgroup.isComplement'_of_coprime (by rw [hP, hR, hQ]) (by rw [hP, hR]; decide)).sup_eq_top
  have hD : Nat.card D = 11232 := (card_coordinate_automorphisms 3 3).trans (by decide +kernel)
  have hT : Nat.card T = 32 := by rw [T.card_eq_multiplicity, hD]; decide +kernel
  have hPact : Nat.card (P →* T) ≤ 32 ^ 4 := by
    apply (card_monoidHom_le_pow_rank (P := P) (Q := T)).trans
    rw [hT]
    exact Nat.pow_le_pow_right (by decide) (rank_le_of_card_two_pow P (a := 4) hP)
  have hCube : Nat.card {x : D // x ^ 3 = 1} ≤ 729 :=
    (card_cube_one_mulEquiv (primeCoordinateMulAutEquivGL 3 3)).trans_le card_cube_one_ternary_gl_three_le
  have hRact : Nat.card (R →* D) ≤ 729 :=
    (card_hom_le_cube_one_pow_rank (P := R) (A := D) (by rw [hR, hD]; decide)).trans
      ((Nat.pow_le_pow_left hCube _).trans
        ((Nat.pow_le_pow_right (by decide) (rank_le_of_card_prime_pow R Nat.prime_three (a := 1) hR)).trans_eq
          (pow_one _)))
  have hB := (card_normalized_actions_of_sylow_pair P R T hgen).trans (Nat.mul_le_mul hPact hRact)
  have h := order1296_extension_le_of_normalized_action_bound Q P T hB
  rw [hQ] at h
  exact h.trans (by decide +kernel)

end Erdos1160
