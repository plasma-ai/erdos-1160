module

public import Erdos1160.Classes
import all Erdos1160.OddFifteenActionCover
import Erdos1160.HigmanLinearAutOrder
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Elementary abelian Sylow two subgroups at order 240

A normal elementary abelian Sylow two subgroup has a cyclic complement
of order fifteen. Conjugate the order-three generator's action into
a fixed Sylow three subgroup of the automorphism group, then conjugate
the order-five action inside the centralizer of the first action.
-/

@[expose] public section

namespace Erdos1160

private abbrev ElementarySixteen := Multiplicative (Fin 4 → ZMod 2)

private abbrev CyclicFifteen := Multiplicative (ZMod 15)

private theorem card_cyclic_fifteen : Nat.card CyclicFifteen = 15 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem card_elementary_sixteen : Nat.card ElementarySixteen = 16 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  decide

private theorem card_mulAut_elementary_sixteen : Nat.card (MulAut ElementarySixteen) = 20160 := by
  rw [Nat.card_congr AddEquiv.toMultiplicative.symm, Higman.card_addAut_eq_glCard]
  decide +kernel

private theorem elementary_sixteen_fifteen_action_cover :
    ∃ A : (CyclicFifteen →* MulAut ElementarySixteen) → Prop,
      Nat.card {f // A f} ≤ 45 ∧
      ∀ f, ∃ a : MulAut ElementarySixteen, A ((MulAut.conj a).toMonoidHom.comp f) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let M := MulAut ElementarySixteen
  let : Finite M := Finite.of_injective (fun a : M => (a : ElementarySixteen → ElementarySixteen))
    DFunLike.coe_injective
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := CyclicFifteen) 3
    (by rw [card_cyclic_fifteen]; decide)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := CyclicFifteen) 5
    (by rw [card_cyclic_fifteen]; decide)
  have hgen : Subgroup.closure ({x, y} : Set CyclicFifteen) = ⊤ := by
    let L := Subgroup.closure ({x, y} : Set CyclicFifteen)
    have hxL : Subgroup.zpowers x ≤ L :=
      Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    have hyL : Subgroup.zpowers y ≤ L :=
      Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    have hd := Nat.lcm_dvd (Subgroup.card_dvd_of_le hxL) (Subgroup.card_dvd_of_le hyL)
    rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy] at hd
    apply Subgroup.eq_top_of_le_card L
    rw [card_cyclic_fifteen]
    exact Nat.le_of_dvd (Nat.card_pos (α := L)) (show 15 ∣ Nat.card L from hd)
  have hx₃ : x ^ 3 = 1 := hx ▸ pow_orderOf_eq_one x
  have hy₅ : y ^ 5 = 1 := hy ▸ pow_orderOf_eq_one y
  let R : Sylow 3 M := Classical.choice Sylow.nonempty
  let C (r : R) := Subgroup.centralizer ({(r : M)} : Set M)
  let T (r : R) : Sylow 5 (C r) := Classical.choice Sylow.nonempty
  let A (f : CyclicFifteen →* M) : Prop :=
    ∃ (r : R) (t : T r), f x = (r : M) ∧ f y = ((t : C r) : M)
  refine ⟨A, ?_, ?_⟩
  · let X := {f // A f}
    let code (f : X) : Σ r : R, T r := ⟨f.property.choose, f.property.choose_spec.choose⟩
    have hcode : Function.Injective code := by
      intro f g h
      apply Subtype.ext
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro z hz
      rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
      · simpa only [code, ← f.property.choose_spec.choose_spec.1,
          ← g.property.choose_spec.choose_spec.1] using
          congrArg (fun u : Σ r : R, T r => (u.1 : M)) h
      · simpa only [code, ← f.property.choose_spec.choose_spec.2,
          ← g.property.choose_spec.choose_spec.2] using
          congrArg (fun u : Σ r : R, T r => ((u.2 : C u.1) : M)) h
    have hR : Nat.card R = 9 := by
      rw [R.card_eq_multiplicity, card_mulAut_elementary_sixteen]
      decide +kernel
    have hT (r : R) : Nat.card (T r) ≤ 5 := by
      obtain ⟨S, hS⟩ := ((T r).isPGroup'.map (C r).subtype).exists_le_sylow
      have he : Nat.card ((T r : Subgroup (C r)).map (C r).subtype) = Nat.card (T r) :=
        Nat.card_congr ((T r : Subgroup (C r)).equivMapOfInjective (C r).subtype
          Subtype.val_injective).toEquiv.symm
      have hS₅ : Nat.card S = 5 := by
        rw [S.card_eq_multiplicity, card_mulAut_elementary_sixteen]
        decide +kernel
      exact he ▸ (Subgroup.card_le_of_le hS).trans_eq hS₅
    let : Fintype R := Fintype.ofFinite R
    calc
      Nat.card X ≤ Nat.card (Σ r : R, T r) := Nat.card_le_card_of_injective code hcode
      _ = ∑ r : R, Nat.card (T r) := Nat.card_sigma
      _ ≤ ∑ _r : R, 5 := Finset.sum_le_sum fun r _ => hT r
      _ = 45 := by simp [← Nat.card_eq_fintype_card, hR]
  · intro f
    obtain ⟨a, ha⟩ := exists_conj_mem_sylow_of_pow_eq_one R
      (x := f x) (by rw [← map_pow, hx₃, map_one])
    let f₀ := (MulAut.conj a).toMonoidHom.comp f
    let r : R := ⟨f₀ x, ha⟩
    have hcomm : f₀ x * f₀ y = f₀ y * f₀ x := by
      rw [← map_mul, ← map_mul, mul_comm' x y]
    let z : C r := ⟨f₀ y, Subgroup.mem_centralizer_singleton_iff.mpr hcomm.symm⟩
    have hz : z ^ 5 = 1 := Subtype.ext (by change (f₀ y) ^ 5 = 1; rw [← map_pow, hy₅, map_one])
    obtain ⟨c, hc⟩ := exists_conj_mem_sylow_of_pow_eq_one (T r) hz
    let t : T r := ⟨MulAut.conj c z, hc⟩
    refine ⟨(c : M) * a, r, t, ?_, ?_⟩
    · have hc' : (c : M) * f₀ x = f₀ x * (c : M) :=
        Subgroup.mem_centralizer_singleton_iff.mp c.property
      change MulAut.conj ((c : M) * a) (f x) = f₀ x
      rw [map_mul, MulAut.mul_apply]
      change (c : M) * f₀ x * (c : M)⁻¹ = f₀ x
      rw [hc', mul_assoc, mul_inv_cancel, mul_one]
    · change MulAut.conj ((c : M) * a) (f y) = (c : M) * f₀ y * (c : M)⁻¹
      rw [map_mul, MulAut.mul_apply]
      rfl

/-- At most 45 groups of order 240 have a normal elementary abelian subgroup of order sixteen. -/
theorem gWith_normal_elementary_sixteen_two_hundred_forty_le :
    gWith (fun G : FiniteGrp.{0} =>
      ∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* Multiplicative (Fin 4 → ZMod 2))) 240 ≤ 45 := by
  classical
  obtain ⟨A, hA, hcover⟩ := elementary_sixteen_fifteen_action_cover
  let : Finite (MulAut ElementarySixteen) := Finite.of_injective
    (fun a : MulAut ElementarySixteen => (a : ElementarySixteen → ElementarySixteen)) DFunLike.coe_injective
  let : Finite (CyclicFifteen →* MulAut ElementarySixteen) := Finite.of_injective
    (fun f : CyclicFifteen →* MulAut ElementarySixteen => (f : CyclicFifteen → MulAut ElementarySixteen))
    DFunLike.coe_injective
  let X := {f // A f}
  let (φ : CyclicFifteen →* MulAut ElementarySixteen) : Finite (ElementarySixteen ⋊[φ] CyclicFifteen) :=
    Finite.of_equiv (ElementarySixteen × CyclicFifteen) SemidirectProduct.equivProd.symm
  let model (f : X) := cls (FiniteGrp.of (ElementarySixteen ⋊[f.val] CyclicFifteen))
  have hsub : classesWith (fun G : FiniteGrp.{0} =>
      ∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* ElementarySixteen)) 240 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, N, hnor, ⟨u⟩⟩, rfl⟩
    let : N.Normal := hnor
    have hN : Nat.card N = 16 := (Nat.card_congr u.toEquiv).trans card_elementary_sixteen
    have hidx : N.index = 15 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : Nat.Coprime (Nat.card N) N.index := by rw [hN, hidx]; decide
    obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hKcard : Nat.card K = 15 := hK.symm.index_eq_card.symm.trans hidx
    let : IsCyclic K := isCyclic_of_card_fifteen hKcard
    let v : K ≃* CyclicFifteen := mulEquivOfCyclicCardEq (hKcard.trans card_cyclic_fifteen.symm)
    let e := (SemidirectProduct.mulEquivSubgroup hK).symm.trans (SemidirectProduct.congr' u v)
    obtain ⟨a, ha⟩ := hcover _
    let e' := e.trans (SemidirectProduct.congr' a (MulEquiv.refl CyclicFifteen))
    exact ⟨⟨_, ha⟩, ((cls_eq_iff G _).mpr ⟨e'⟩).symm⟩
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hsub (Set.finite_range model)
    _ ≤ Nat.card X := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ 45 := hA

/--
info: 'Erdos1160.gWith_normal_elementary_sixteen_two_hundred_forty_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_normal_elementary_sixteen_two_hundred_forty_le

end Erdos1160
