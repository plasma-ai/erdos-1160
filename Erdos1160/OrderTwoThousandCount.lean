module

public import Erdos1160.OrderTwoThousandCoreQuotient
public import Erdos1160.OrderTwoThousandNormalCount

import Erdos1160.OrderSixteenFiveInvariant
import all Erdos1160.OrderTwicePrimeSquare
import all Erdos1160.QuinaryFrattini
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Groups of order two thousand

The faithful Sylow-five quotient has order eighty. The action of its
normal subgroup of order sixteen on the core of order twenty-five is
trivial. Its pullback therefore has a unique Sylow two subgroup.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Subgroup
open scoped IsMulCommutative

private theorem order_sixteen_action_on_twenty_five_trivial {Q : Type*} {C : Type} [Group Q] [Finite Q]
    [Group C] [Finite C] {T R : Subgroup Q} [T.Normal]
    (hT : Nat.card T = 16) (hR : Nat.card R = 5) (hC : Nat.card C = 25)
    (hf : ∀ r ∈ R, (∀ t ∈ T, Commute r t) → r = 1) (f : Q →* MulAut C) :
    ∀ t ∈ T, f t = 1 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rcases injective_or_trivial_of_sixteen_five_action hT hR hf f with hi | h
  · exfalso
    rcases order_prime_square_models Nat.prime_five (FiniteGrp.of C) hC with hc | hc
    · obtain ⟨e⟩ := hc
      let : IsCyclic C := e.isCyclic.mpr inferInstance
      have h := card_dvd_of_injective (f.comp T.subtype) hi
      rw [hT, IsCyclic.card_mulAut, hC] at h
      exact (by decide : ¬ 16 ∣ Nat.totient 25) h
    · obtain ⟨e⟩ := hc
      let V := Fin 2 → ZMod 5
      let eV : (ZMod 5 × ZMod 5) ≃+ V := (LinearEquiv.finTwoArrow (ZMod 5) (ZMod 5)).toAddEquiv.symm
      let eC : C ≃* Multiplicative V := e.trans eV.toMultiplicative
      let m := (Matrix.GeneralLinearGroup.toLin (n := Fin 2) (R := ZMod 5)).trans
        (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 5) V)
      let v := m.symm.toMonoidHom.comp ((fiveMulAutToLinearEquiv 2).comp (MulAut.congr eC).toMonoidHom)
      have hv : Function.Injective v := m.symm.injective.comp
        ((fiveMulAutToLinearEquiv_injective 2).comp (MulAut.congr eC).injective)
      let det : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) →* (ZMod 5)ˣ :=
        Matrix.GeneralLinearGroup.det
      let δ := det.comp (v.comp f)
      have hδ : ∀ t ∈ T, δ t = 1 := by
        rcases injective_or_trivial_of_sixteen_five_action hT hR hf δ with hj | ht
        · have hd := card_dvd_of_injective (δ.comp T.subtype) hj
          rw [hT, Nat.card_units, Nat.card_zmod] at hd
          exact ((by decide : ¬ 16 ∣ 5 - 1) hd).elim
        · exact ht
      let u : T →* det.ker :=
        { toFun := fun t => ⟨v (f t), MonoidHom.mem_ker.mpr (hδ t t.2)⟩
          map_one' := Subtype.ext (by
            change v (f 1) = 1
            rw [map_one, map_one])
          map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul, map_mul]) }
      have hu : Function.Injective u := fun a b h => hi (hv (congrArg Subtype.val h))
      have hcard : Nat.card det.ker = 120 := by
        change Nat.card (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ZMod 5)).ker = 120
        rw [Nat.card_congr Matrix.SpecialLinearGroup.toGLKerEquiv.symm.toEquiv,
          Matrix.card_SL_field (𝔽 := ZMod 5), ZMod.card, Fin.prod_univ_two]
        decide
      have hd := card_dvd_of_injective u hu
      rw [hT, hcard] at hd
      exact (by decide : ¬ 16 ∣ 120) hd
  · exact h

/-- When the Sylow-five count is sixteen, a group of order 2000 has a
normal Sylow-two subgroup. -/
theorem order_two_thousand_normal_two_of_nonnormal_five {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 2000) (hcount : Nat.card (Sylow 5 G) = 16) :
    ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 16 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 5 G := Classical.choice inferInstance
  let C := (P : Subgroup G).normalCore
  let Q := G ⧸ C
  let q := QuotientGroup.mk' C
  let hq : Function.Surjective q := QuotientGroup.mk'_surjective C
  let R := P.mapSurjective hq
  obtain ⟨T, hTn, hcomp, hT, hR, hC, hf⟩ := order_two_thousand_nonnormal_five_core_quotient P hG hcount
  let : T.Normal := hTn
  let : IsMulCommutative C := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hC
  let c : G →* MulAut C := MulAut.conjNormal
  have hc : C ≤ c.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change g * (x : G) * g⁻¹ = x
    have he : g * (x : G) = (x : G) * g := congrArg Subtype.val (mul_comm (⟨g, hg⟩ : C) x)
    rw [he, mul_inv_cancel_right]
  let f : Q →* MulAut C := QuotientGroup.lift C c hc
  have htriv : ∀ t ∈ T, f t = 1 := order_sixteen_action_on_twenty_five_trivial hT hR hC hf f
  let L := T.comap q
  have hLcent (g : G) (hg : g ∈ L) (x : G) (hx : x ∈ C) : Commute g x := by
    have he := congrArg (fun a : MulAut C => ((a ⟨x, hx⟩ : C) : G)) (htriv (q g) hg)
    change g * x * g⁻¹ = x at he
    exact mul_inv_eq_iff_eq_mul.mp he
  have hQ : Nat.card Q = 80 := by
    rw [← hcomp.card_mul_card, hT, hR]
  obtain ⟨S, hTS⟩ := (IsPGroup.of_card (p := 2) (n := 4) hT).exists_le_sylow
  have hS := (sylow_card_index_of_card_eq_prime_pow_mul (a := 4) (k := 5) S hQ (by decide)).1
  have hTe : T = (S : Subgroup Q) := eq_of_le_of_card_ge hTS (hS.trans hT.symm).le
  have hSn : (S : Subgroup Q).Normal := hTe ▸ hTn
  let : Unique (Sylow 2 Q) := Sylow.unique_of_normal S hSn
  let U : Sylow 2 G := Classical.choice inferInstance
  have hU := (sylow_card_index_of_card_eq_prime_pow_mul (a := 4) (k := 125) U hG (by decide)).1
  have hUmap : (U : Subgroup G).map q = T := by
    change ((U.mapSurjective hq : Sylow 2 Q) : Subgroup Q) = T
    rw [Subsingleton.elim (U.mapSurjective hq) S, ← hTe]
  have hUL : (U : Subgroup G) ≤ L := map_le_iff_le_comap.mp hUmap.le
  have hker : q.ker = C := QuotientGroup.ker_mk' C
  have hLC : (U : Subgroup G) ⊔ C = L := by
    have h := comap_map_eq_self (f := q) (H := (U : Subgroup G) ⊔ C)
      (hker.symm ▸ (le_sup_right : C ≤ (U : Subgroup G) ⊔ C))
    have hmapC : C.map q = ⊥ := by
      apply le_bot_iff.mp
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ q.ker := by rw [hker]; exact hx
      exact mem_bot.mpr (MonoidHom.mem_ker.mp hx')
    rw [Subgroup.map_sup, hUmap, hmapC, sup_bot_eq] at h
    exact h.symm
  have hCU : C ≤ normalizer (U : Set G) := by
    apply (centralizer_le_normalizer (U : Set G)).trans'
    intro x hx
    exact mem_centralizer_iff.mpr fun u hu => (hLcent u (hUL hu) x hx).eq
  have hLnU : L ≤ normalizer (U : Set G) := hLC ▸ sup_le le_normalizer hCU
  let W : Sylow 2 L := U.subtype hUL
  have hWn : (W : Subgroup L).Normal := (normal_subgroupOf_iff_le_normalizer hUL).mpr hLnU
  let : (W : Subgroup L).Characteristic := Sylow.characteristic_of_normal W hWn
  have hUn : (U : Subgroup G).Normal := by
    have he : (W : Subgroup L).map L.subtype = (U : Subgroup G) := map_subgroupOf_eq_of_le hUL
    exact he ▸ (inferInstance : ((W : Subgroup L).map L.subtype).Normal)
  exact ⟨U, hUn, hU⟩

/-- There are at most 18,790,490,670 isomorphism classes of order 2000. -/
theorem g_two_thousand_le : g 2000 ≤ 18790490670 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A := classesWith (HasNormalSubgroupWith (fun _ => True) 125) 2000
  let B := classesWith (HasNormalSubgroupWith (fun _ => True) 16) 2000
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 2000} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    let P : Sylow 5 G := Classical.choice inferInstance
    rcases card_sylow_five_of_card_two_thousand P hG with hcnt | hcnt
    · have hP := (sylow_card_index_of_card_eq_prime_pow_mul (a := 3) (k := 16) P hG (by decide)).1
      let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp hcnt.le
      exact Or.inl ⟨G, ⟨hG, P, Sylow.normal_of_subsingleton P, trivial, hP⟩, rfl⟩
    · obtain ⟨U, hUn, hU⟩ := order_two_thousand_normal_two_of_nonnormal_five hG hcnt
      exact Or.inr ⟨G, ⟨hG, U, hUn, trivial, hU⟩, rfl⟩
  calc
    g 2000 ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 18790490670 := Nat.add_le_add gWith_order_two_thousand_normal_five_le
      gWith_order_two_thousand_normal_two_le

end Erdos1160

/-- info: 'Erdos1160.g_two_thousand_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_thousand_le
