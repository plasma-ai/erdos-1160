module

public import Erdos1160.Classes
import Erdos1160.NormalPrime
import Erdos1160.OrderEightPrimeActions
import Erdos1160.OrderTwelve
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Transfer

/-!
# Groups of order one hundred thirty-two

The Sylow eleven subgroup is normal or self-normalizing. In the second case,
transfer gives a normal subgroup of order twelve. Its automorphism group has
at most one factor of eleven in its order, so two actions cover the split extensions.
-/

@[expose] public section

namespace Erdos1160

private abbrev Eleven := Multiplicative (ZMod 11)

private theorem card_eleven : Nat.card Eleven = 11 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem order_one_hundred_thirty_two_models (G : FiniteGrp.{0})
    (hG : Nat.card G = 132) :
    HasNormalPrime 11 G ∨ ∃ N : FiniteGrp.{0}, Nat.card N = 12 ∧
      ∃ φ : Eleven →* MulAut N, Nonempty (G ≃* N ⋊[φ] Eleven) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := Classical.choice inferInstance
  have hP : Nat.card P = 11 ∧ P.index = 12 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 12) hG (by decide)
  have hcount := P.card_dvd_index
  rw [hP.2] at hcount
  have hle := Nat.le_of_dvd (by decide : 0 < 12) hcount
  have hmod := card_sylow_modEq_one 11 G
  change Nat.card (Sylow 11 G) % 11 = 1 % 11 at hmod
  have hcases : Nat.card (Sylow 11 G) = 1 ∨ Nat.card (Sylow 11 G) = 12 := by omega
  rcases hcases with h | h
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, hP.1⟩
  · let H := Subgroup.normalizer (P : Set G)
    have hidx : H.index = 12 := P.card_eq_index_normalizer.symm.trans h
    have hH := H.card_mul_index
    rw [hidx, hG] at hH
    have hEq : (P : Subgroup G) = H :=
      Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (by rw [hP.1]; omega)
    let : IsCyclic P := isCyclic_of_prime_card hP.1
    have hcentral : H ≤ Subgroup.centralizer (P : Set G) := by
      rw [← hEq]
      exact Subgroup.le_centralizer (H := (P : Subgroup G))
    let K := (MonoidHom.transferSylow P hcentral).ker
    have hcomp : K.IsComplement' (P : Subgroup G) :=
      MonoidHom.ker_transferSylow_isComplement' P hcentral
    have hK : Nat.card K = 12 := hcomp.index_eq_card.symm.trans hP.2
    let eP := mulEquivOfPrimeCardEq hP.1 card_eleven
    let e := (SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
      (SemidirectProduct.congr' (MulEquiv.refl K) eP)
    exact Or.inr ⟨FiniteGrp.of K, hK, _, ⟨e⟩⟩

private theorem eleven_sq_not_dvd_card_mulAut_order_twelve {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 12) : ¬ 11 ^ 2 ∣ Nat.card (MulAut N) := by
  classical
  have hi : Function.Injective (MulAut.toPerm (M := N)) := by
    intro f g h
    exact MulEquiv.ext (fun x => Equiv.congr_fun h x)
  have hd := Subgroup.card_dvd_of_injective (MulAut.toPerm N) hi
  rw [Nat.card_perm, hN] at hd
  intro h
  exact (by decide : ¬ 11 ^ 2 ∣ Nat.factorial 12) (h.trans hd)

/-- There are at most ninety-eight groups of order one hundred thirty-two up to isomorphism. -/
theorem g_one_hundred_thirty_two_le : g 132 ≤ 98 := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 12}
  let : Fintype X := (classes_finite 12).fintype
  let N (x : X) : FiniteGrp.{0} := x.property.choose
  have hN (x : X) : Nat.card (N x) = 12 := x.property.choose_spec.1
  have hcls (x : X) : cls (N x) = x.val := x.property.choose_spec.2
  have hactions (x : X) := exists_prime_action_representatives card_eleven
    (eleven_sq_not_dvd_card_mulAut_order_twelve (hN x))
  let ψ (x : X) := (hactions x).choose
  let (K : Type) [Group K] [Finite K] (φ : Eleven →* MulAut K) :
      Finite (K ⋊[φ] Eleven) :=
    Finite.of_equiv (K × Eleven) SemidirectProduct.equivProd.symm
  let F (s : X × Bool) := cls (FiniteGrp.of (N s.1 ⋊[(if s.2 then ψ s.1 else 1)] Eleven))
  let A := classesWith (HasNormalPrime 11) 132
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 132} ⊆ A ∪ Set.range F := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_one_hundred_thirty_two_models G hG with h | ⟨K, hK, φ, ⟨e⟩⟩
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · let x : X := ⟨cls K, K, hK, rfl⟩
      obtain ⟨u⟩ := (cls_eq_iff K (N x)).mp (hcls x).symm
      let v := SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl Eleven)
      let φ' : Eleven →* MulAut (N x) :=
        (MulAut.congr u).toMonoidHom.comp (φ.comp (MulEquiv.refl Eleven).symm)
      obtain ⟨b, ⟨w⟩⟩ := (hactions x).choose_spec φ'
      exact Or.inr ⟨⟨x, b⟩, (cls_eq_iff _ _).2 ⟨((e.trans v).trans w).symm⟩⟩
  have hA : A.ncard ≤ 84 :=
    (normal_prime_classes_le 11 12 (by decide)).trans (Nat.mul_le_mul_left 12 g_twelve_le_seven)
  have hB : (Set.range F).ncard ≤ 14 := by
    calc
      _ ≤ Nat.card (X × Bool) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
      _ = g 12 * 2 := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_coe_set_eq]
        rfl
      _ ≤ 14 := Nat.mul_le_mul_right 2 g_twelve_le_seven
  have hfin : (A ∪ Set.range F).Finite :=
    (classesWith_finite _ 132).union (Set.finite_range F)
  exact (Set.ncard_le_ncard hsub hfin).trans ((Set.ncard_union_le A _).trans (Nat.add_le_add hA hB))

/-- info: 'Erdos1160.g_one_hundred_thirty_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_thirty_two_le

end Erdos1160
