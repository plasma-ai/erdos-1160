module

public import Erdos1160.Order1344SmallQuotientActions
public import Erdos1160.OrderEightPrimeActions
import Erdos1160.OrderOneHundredSixtyEightGeneration
import all Erdos1160.OrderOneHundredSixtyEightNormalizer
import all Erdos1160.OrderEight
import Erdos1160.OrderEightAutomorphismCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Normalized actions on a kernel of order eight

After conjugating the image of the Sylow seven subgroup, the normalizer
relation restricts the second generator image to a centralizer coset.
-/

@[expose] public section

open Subgroup Equiv

namespace Erdos1160

private theorem card_aut_elementary_eight :
    Nat.card (MulAut (Multiplicative (Fin 3 → ZMod 2))) = 168 := by
  let V := Fin 3 → ZMod 2
  let e : AddAut V ≃ (V ≃ₗ[ZMod 2] V) :=
    { toFun := fun f => { f with map_smul' := (f.toAddMonoidHom.toZModLinearMap 2).map_smul }
      invFun := LinearEquiv.toAddEquiv
      left_inv := fun f => AddEquiv.ext fun _ => rfl
      right_inv := fun f => LinearEquiv.ext fun _ => rfl }
  let m : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) ≃* (V ≃ₗ[ZMod 2] V) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  calc
    _ = Nat.card (AddAut V) := Nat.card_congr AddEquiv.toMultiplicative.symm
    _ = Nat.card (V ≃ₗ[ZMod 2] V) := Nat.card_congr e
    _ = Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) := Nat.card_congr m.symm.toEquiv
    _ = 168 := by
      rw [Matrix.card_GL_field (𝔽 := ZMod 2), ZMod.card, Fin.prod_univ_succ]
      decide +kernel

private theorem card_aut_abelian_eight_le {N : Type} [CommGroup N] [Finite N]
    (hN : Nat.card N = 8) : Nat.card (MulAut N) ≤ 168 := by
  rcases order_eight_abelian_models N hN with he | he | he
  · obtain ⟨e⟩ := he
    rw [Nat.card_congr (MulAut.congr e).toEquiv, card_mulAut_cyclic_eight]
    decide
  · obtain ⟨e⟩ := he
    rw [Nat.card_congr (MulAut.congr e).toEquiv, card_mulAut_cyclic_four_times_two]
    decide
  · obtain ⟨e⟩ := he
    rw [Nat.card_congr (MulAut.congr e).toEquiv, card_aut_elementary_eight]

private theorem card_centralizer_aut_seven_le {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 8) (a : MulAut N) (ha : orderOf a = 7) :
    Nat.card (centralizer ({a} : Set (MulAut N))) ≤ 7 := by
  let e : N ≃ Fin 8 := (Finite.equivFin N).trans (finCongr hN)
  let f : MulAut N →* Perm (Fin 8) := e.permCongrHom.toMonoidHom.comp (MulAut.toPerm N)
  have hf : Function.Injective f :=
    e.permCongrHom.injective.comp (fun a b h => MulEquiv.ext fun z =>
      congrArg (fun u : Perm N => u z) h)
  have ho : orderOf (f a) = 7 := (orderOf_injective f hf a).trans ha
  let C := centralizer ({a} : Set (MulAut N))
  let D := centralizer ({f a} : Set (Perm (Fin 8)))
  let j : C → D := fun x => ⟨f x, by
    apply mem_centralizer_singleton_iff.mpr
    exact ((map_mul f _ _).symm.trans (congrArg f
      (mem_centralizer_singleton_iff.mp x.property))).trans (map_mul f _ _)⟩
  have hj : Function.Injective j := fun x y h =>
    Subtype.ext (hf (congrArg Subtype.val h))
  exact (Nat.card_le_card_of_injective j hj).trans_eq
    (card_centralizer_order_seven_perm_eight (f a) ho)

private theorem card_conjugation_fiber_le {A : Type*} [Group A] [Finite A] (a b : A) :
    Nat.card {v : A // v * a * v⁻¹ = b} ≤ Nat.card (centralizer ({a} : Set A)) := by
  classical
  by_cases h : Nonempty {v : A // v * a * v⁻¹ = b}
  · obtain ⟨w⟩ := h
    let j (v : {v : A // v * a * v⁻¹ = b}) : centralizer ({a} : Set A) :=
      ⟨(w : A)⁻¹ * v, by
        apply mem_centralizer_singleton_iff.mpr
        calc
          _ = (w : A)⁻¹ * ((v : A) * a * (v : A)⁻¹) * v := by group
          _ = (w : A)⁻¹ * ((w : A) * a * (w : A)⁻¹) * v := by rw [v.property, w.property]
          _ = _ := by group⟩
    exact Nat.card_le_card_of_injective j fun v u h =>
      Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  · let : IsEmpty {v : A // v * a * v⁻¹ = b} := not_nonempty_iff.mp h
    simp

private theorem order168_action_generators {Q : Type*} [Group Q] [Finite Q]
    [Fact (Nat.Prime 7)] (hQ : Nat.card Q = 168) (hc : Nat.card (Sylow 7 Q) = 8)
    (P : Sylow 7 Q) :
    ∃ x y z : Q, zpowers x = (P : Subgroup Q) ∧ orderOf x = 7 ∧
      closure (({x, y, z} : Set Q)) = ⊤ ∧ ∃ r : ℤ, y * x * y⁻¹ = x ^ r := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := normalizer (P : Set Q)
  have hP : Nat.card P = 7 := by
    simpa only [pow_one] using (sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (k := 24) hQ (by decide)).1
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) 7
    (show 7 ∣ Nat.card P by rw [hP])
  have hx' : orderOf (x : Q) = 7 := (Subgroup.orderOf_coe x).trans hx
  have hxP : zpowers (x : Q) = (P : Subgroup Q) :=
    eq_of_le_of_card_ge (zpowers_le.mpr x.property) (by rw [Nat.card_zpowers, hx', hP])
  have hN : Nat.card N = 21 := by
    have h := N.card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hQ] at h
    omega
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := N) 3
    (show 3 ∣ Nat.card N by rw [hN]; decide)
  have hy' : orderOf (y : Q) = 3 := (Subgroup.orderOf_coe y).trans hy
  have hPN : (P : Subgroup Q) ≤ N := le_normalizer
  have hgenN : closure ({(x : Q), (y : Q)} : Set Q) = N := by
    let H := closure ({(x : Q), (y : Q)} : Set Q)
    have hHN : H ≤ N := by
      apply (Subgroup.closure_le N).mpr
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hPN x.property
      · exact y.property
    have hxH : zpowers (x : Q) ≤ H := zpowers_le.mpr (subset_closure (by simp))
    have hyH : zpowers (y : Q) ≤ H := zpowers_le.mpr (subset_closure (by simp))
    have hxdiv := card_dvd_of_le hxH
    have hydiv := card_dvd_of_le hyH
    rw [Nat.card_zpowers, hx'] at hxdiv
    rw [Nat.card_zpowers, hy'] at hydiv
    have hdiv : 21 ∣ Nat.card H := by
      simpa only [Nat.reduceMul] using
        (show Nat.Coprime 7 3 by decide).mul_dvd_of_dvd_of_dvd hxdiv hydiv
    exact eq_of_le_of_card_ge hHN (hN.symm ▸ Nat.le_of_dvd Nat.card_pos hdiv)
  have hNne : N ≠ ⊤ := by
    intro he
    rw [he, Subgroup.card_top, hQ] at hN
    contradiction
  obtain ⟨z, hz⟩ : ∃ z : Q, z ∉ N := by
    apply not_forall.mp
    exact fun h => hNne ((Subgroup.eq_top_iff' N).mpr h)
  have hgen := closure_union_normalizer_sylow_seven_eq_top hQ P hc z hz
  have hset : ({(x : Q), (y : Q), z} : Set Q) =
      ({(x : Q), (y : Q)} : Set Q) ∪ {z} := by
    ext t
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hconj : (y : Q) * x * (y : Q)⁻¹ ∈ (P : Subgroup Q) :=
    (mem_set_normalizer_iff.mp y.property (x : Q)).mp x.property
  have hr : ∃ r : ℤ, (x : Q) ^ r = (y : Q) * x * (y : Q)⁻¹ := by
    change (y : Q) * x * (y : Q)⁻¹ ∈ zpowers (x : Q)
    rwa [hxP]
  obtain ⟨r, hr⟩ := hr
  refine ⟨x, y, z, hxP, hx', ?_, r, hr.symm⟩
  rw [hset, closure_union, hgenN]
  rw [← Subgroup.closure_eq N, ← Subgroup.closure_union]
  exact hgen

/-- The quotient actions of order-168 groups with eight Sylow-seven subgroups
on an abelian group of order eight admit 8400 normalized representatives. -/
theorem exists_order1344_eight_kernel_action_cover {Q N : Type} [Group Q] [Finite Q]
    [CommGroup N] [Finite N] [Fact (Nat.Prime 7)]
    (hQ : Nat.card Q = 168) (hc : Nat.card (Sylow 7 Q) = 8) (hN : Nat.card N = 8) :
    ∃ A : Set (Q →* MulAut N), Nat.card A ≤ 8400 ∧
      ∀ f : Q →* MulAut N, ∃ e : MulAut N, (MulAut.conj e).toMonoidHom.comp f ∈ A := by
  classical
  let T := MulAut N
  let : Finite T := Finite.of_injective (fun e : T => (e : N → N)) DFunLike.coe_injective
  let : Finite (Q →* T) := Finite.of_injective
    (fun f : Q →* T => (f : Q → T)) DFunLike.coe_injective
  let P : Sylow 7 Q := default
  let S : Sylow 7 T := default
  have hS : Nat.card S ≤ 7 := by
    obtain ⟨d, hd⟩ := S.isPGroup'.exists_card_eq
    have hdiv := S.toSubgroup.card_subgroup_dvd_card
    rw [hd] at hdiv ⊢
    have hn : d ≤ 1 := by
      by_contra! hd'
      exact forty_nine_not_dvd_card_mulAut_order_eight hN
        ((pow_dvd_pow 7 hd').trans hdiv)
    exact Nat.pow_le_pow_right (by decide) hn
  have hT : Nat.card T ≤ 168 := card_aut_abelian_eight_le hN
  obtain ⟨x, y, z, hxP, hx, hgen, r, hr⟩ := order168_action_generators hQ hc P
  let B : Set (Q →* T) := {f | (P : Subgroup Q) ≤ f.ker}
  let C : Set (Q →* T) := {f | f x ∈ (S : Subgroup T) ∧ f x ≠ 1}
  have hB : Nat.card B ≤ Nat.card T :=
    card_hom_kill_seven_one_hundred_sixty_eight_le P hQ hc
  let U := {a : S // (a : T) ≠ 1}
  let Uact (a : U) := {v : T // v * (a.val : T) * v⁻¹ = (a.val : T) ^ r}
  let Code := (Σ a : U, Uact a) × T
  let encode (f : C) : Code :=
    ⟨⟨⟨⟨f.val x, f.property.1⟩, f.property.2⟩,
      ⟨f.val y, by simpa only [map_mul, map_inv, map_zpow] using congrArg f.val hr⟩⟩, f.val z⟩
  have hinj : Function.Injective encode := by
    intro f g he
    apply Subtype.ext
    let hproj (v : Code) : T × T × T := (v.1.1.val.val, v.1.2.val, v.2)
    have hh := congrArg hproj he
    have hxfg := congrArg Prod.fst hh
    have hyfg := congrArg (fun v : T × T × T => v.2.1) hh
    have hzfg := congrArg (fun v : T × T × T => v.2.2) hh
    change f.val x = g.val x at hxfg
    change f.val y = g.val y at hyfg
    change f.val z = g.val z at hzfg
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact hxfg
    · exact hyfg
    · exact hzfg
  let : Fintype U := Fintype.ofFinite _
  let (a : U) : Fintype (Uact a) := Fintype.ofFinite _
  have hU : Nat.card U ≤ 7 := (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hS
  have hUa (a : U) : Nat.card (Uact a) ≤ 7 := by
    have hd := orderOf_dvd_natCard a.val
    obtain ⟨d, hdS⟩ := S.isPGroup'.exists_card_eq
    have hd1 : d ≤ 1 := by
      by_contra! hh
      exact forty_nine_not_dvd_card_mulAut_order_eight hN
        ((pow_dvd_pow 7 hh).trans (hdS ▸ S.toSubgroup.card_subgroup_dvd_card))
    have hcS : Nat.card S ∣ 7 := hdS.symm ▸ pow_dvd_pow 7 hd1
    have h7 : orderOf (a.val : T) = 7 := by
      apply (Subgroup.orderOf_coe a.val).trans
      exact ((Nat.dvd_prime Nat.prime_seven).mp (hd.trans hcS)).resolve_left
        (fun h => a.property (congrArg Subtype.val (orderOf_eq_one_iff.mp h)))
    exact (card_conjugation_fiber_le (a.val : T) ((a.val : T) ^ r)).trans
      (card_centralizer_aut_seven_le hN _ h7)
  have hC : Nat.card C ≤ 7 * 7 * Nat.card T := by
    calc
      _ ≤ Nat.card Code := Nat.card_le_card_of_injective encode hinj
      _ = (∑ a : U, Nat.card (Uact a)) * Nat.card T := by rw [Nat.card_prod, Nat.card_sigma]
      _ ≤ (∑ _ : U, 7) * Nat.card T :=
        Nat.mul_le_mul_right _ (Finset.sum_le_sum fun a _ => hUa a)
      _ = Nat.card U * 7 * Nat.card T := by
        rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card (α := U)]
        rfl
      _ ≤ 7 * 7 * Nat.card T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hU)
  refine ⟨B ∪ C, ?_, ?_⟩
  · calc
      Nat.card (B ∪ C : Set (Q →* T)) ≤ Nat.card B + Nat.card C := by
        simpa only [Nat.card_coe_set_eq] using Set.ncard_union_le B C
      _ ≤ 168 + 7 * 7 * 168 :=
        Nat.add_le_add (hB.trans hT) (hC.trans (Nat.mul_le_mul_left _ hT))
      _ = 8400 := by decide
  · intro f
    by_cases hf : f x = 1
    · refine ⟨1, Or.inl ?_⟩
      change (P : Subgroup Q) ≤ ((MulAut.conj 1).toMonoidHom.comp f).ker
      rw [← hxP, zpowers_le, MonoidHom.mem_ker, MonoidHom.comp_apply, hf, map_one]
    · obtain ⟨R, hR⟩ := (P.isPGroup'.map f).exists_le_sylow
      obtain ⟨e, he⟩ := MulAction.exists_smul_eq T R S
      have hxR : f x ∈ (R : Subgroup T) :=
        hR (mem_map_of_mem f (hxP ▸ mem_zpowers x))
      have hxe : MulAut.conj e (f x) ∈ (S : Subgroup T) := by
        rw [← he, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
        exact mem_map_of_mem _ hxR
      refine ⟨e, Or.inr ⟨hxe, ?_⟩⟩
      exact fun h => hf ((MulAut.conj e).injective (h.trans (MulAut.conj e).map_one.symm))

end Erdos1160

/-- info: 'Erdos1160.exists_order1344_eight_kernel_action_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order1344_eight_kernel_action_cover
