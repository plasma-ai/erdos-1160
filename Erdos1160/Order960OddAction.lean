module

public import Erdos1160.SemidirectRelatorCount
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.NormalPrime

import Erdos1160.OrderFiveOrbitCentralizer
import Erdos1160.OrderFourHundredEightyNormalTwo
import Erdos1160.SemidirectHallNormalizer
import Erdos1160.NormalizerSylowTwo
import all Erdos1160.OddFifteenActionCover
import Mathlib.Tactic.Group

/-!
# Finite relator counts for the order-960 solvable core quotients

When a lift of the normal order-five subgroup acts trivially on the
binary kernel, the lifted subgroup is normal. Otherwise the images
of the complement generators lie in fibres of conjugation of one
order-five automorphism.
-/

@[expose] public section

open CategoryTheory Finset GroupExtension SemidirectProduct Subgroup

namespace Erdos1160

local instance order960OddActionPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem normal_inl_zpowers_of_order_five {H T : Type} [Group H] [Finite H] [Group T]
    [IsCyclic H] (φ : T →* MulAut H) (y : H) :
    (zpowers (inl y : H ⋊[φ] T)).Normal := by
  let : CommGroup H := { (inferInstance : Group H) with mul_comm := IsCyclic.isMulCommutative.is_comm.comm }
  rw [← MonoidHom.map_zpowers]
  constructor
  rintro _ ⟨x, hx, rfl⟩ q
  have hφ : (zpowers y).map (φ q.right).toMonoidHom = zpowers y := by
    apply (IsCyclic.subgroup_eq_iff_card_eq).mpr
    exact (Nat.card_congr ((zpowers y).equivMapOfInjective
      (φ q.right).toMonoidHom (φ q.right).injective).toEquiv).symm
  refine ⟨φ q.right x, hφ ▸ Subgroup.mem_map_of_mem _ hx, ?_⟩
  apply SemidirectProduct.ext
  · simp only [left_inl, mul_left, mul_right, right_inl, mul_one, inv_left]
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    rw [mul_comm q.left, mul_assoc, mul_inv_cancel, mul_one]
  · simp

/-- A lift of the order-five part has nontrivial action on the binary
kernel whenever the whole group has no normal subgroup of order five. -/
theorem odd_lift_order_five_action_ne_one {N H T : Type} [Group N] [Finite N]
    [Group H] [Finite H] [Group T] [IsCyclic H] {E : FiniteGrp.{0}} {n : ℕ}
    (hN : Nat.card N = 2 ^ n) (φ : T →* MulAut H)
    (S : GroupExtension N E (H ⋊[φ] T)) (α : H →* E)
    (hα : ∀ h, S.rightHom (α h) = inl h)
    (y : H) (hy : orderOf y = 5) (hn : ¬ HasNormalPrime 5 E) :
    S.conjAct (α y) ≠ 1 := by
  intro htrivial
  let r := α y
  have hrπ : S.rightHom r = inl y := hα y
  have hinj : Function.Injective α := fun x v h =>
    inl_injective (by simpa only [hα] using congrArg S.rightHom h)
  have hr : orderOf r = 5 := (orderOf_injective α hinj y).trans hy
  have hRnorm : (zpowers (S.rightHom r)).Normal := by
    rw [hrπ]
    exact normal_inl_zpowers_of_order_five φ y
  have hcomm (u : N) : Commute r (S.inl u) := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← S.inl_conjAct_comm, htrivial, MulAut.one_apply]
  have hstable (g : E) : g * r * g⁻¹ ∈ zpowers r := by
    let z := g * r * g⁻¹
    have hz : S.rightHom z ∈ zpowers (S.rightHom r) := by
      dsimp only [z]
      rw [map_mul, map_mul, map_inv]
      exact hRnorm.conj_mem _ (mem_zpowers _) _
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp hz
    have hker : z * (r ^ i)⁻¹ ∈ S.rightHom.ker := by
      change S.rightHom (z * (r ^ i)⁻¹) = 1
      rw [map_mul, map_inv, map_zpow, hi, mul_inv_cancel]
    obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hker)
    have he : S.inl u * r ^ i = z := by rw [hu, inv_mul_cancel_right]
    have hzp : z ^ 5 = 1 := by
      change (MulAut.conj g r) ^ 5 = 1
      rw [← map_pow, show r ^ 5 = 1 from hr ▸ pow_orderOf_eq_one r, map_one]
    have hrp : (r ^ i) ^ 5 = 1 := by
      simpa only [hr] using zpow_pow_orderOf (x := r) (i := i)
    have hup : u ^ 5 = 1 := by
      rw [← he, ((hcomm u).symm.zpow_right i).mul_pow, hrp, mul_one, ← map_pow, ← map_one S.inl] at hzp
      exact S.inl_injective hzp
    have horder : orderOf u = 1 := by
      have hcop : (2 ^ n).Coprime 5 := (by decide : Nat.Coprime 2 5).pow_left n
      exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸
        Nat.dvd_gcd (hN ▸ orderOf_dvd_natCard u) (orderOf_dvd_iff_pow_eq_one.mpr hup))
    have hu1 : u = 1 := orderOf_eq_one_iff.mp horder
    rw [hu1, map_one, one_mul] at he
    change z ∈ zpowers r
    rw [← he]
    exact (zpowers r).zpow_mem (mem_zpowers _) _
  have hnorm : (zpowers r).Normal := by
    constructor
    intro a ha g
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
    rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply]
    exact (zpowers r).zpow_mem (hstable g) _
  exact hn ⟨zpowers r, hnorm, (Nat.card_zpowers r).trans hr⟩

private theorem card_conjugation_fibre_le_centralizer {M : Type} [Group M] [Finite M]
    (a b : M) :
    Nat.card {x : M // MulAut.conj x a = b} ≤ Nat.card (centralizer ({a} : Set M)) := by
  let X := {x : M // MulAut.conj x a = b}
  by_cases h : Nonempty X
  · obtain ⟨x₀⟩ := h
    let f (x : X) : centralizer ({a} : Set M) := ⟨x₀.val⁻¹ * x.val, by
      apply mem_centralizer_singleton_iff.mpr
      apply mul_inv_eq_iff_eq_mul.mp
      change MulAut.conj (x₀.val⁻¹ * x.val) a = a
      rw [map_mul, MulAut.mul_apply]
      calc
        _ = MulAut.conj x₀.val⁻¹ (MulAut.conj x₀.val a) :=
          congrArg (MulAut.conj x₀.val⁻¹) (x.property.trans x₀.property.symm)
        _ = _ := by rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]⟩
    exact Nat.card_le_card_of_injective f fun x y h =>
      Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  · let : IsEmpty X := not_nonempty_iff.mp h
    change Nat.card X ≤ _
    simp

/-- The lift actions for a fixed small core are counted by the normalized
odd action and a transporter for each generator of the binary complement. -/
theorem gWith_order960_small_core_fixed_kernel_le
    {N H T I : Type} [Group N] [Finite N] [Group H] [Finite H]
    [Group T] [Finite T] [Finite I] {n b : ℕ} (hN : Nat.card N = 2 ^ n) (hn : n ≤ 5)
    (hH : Nat.card H = 15) (hT : Nat.card T = 2 ^ b)
    (φ : T →* MulAut H) (z : I → T) (hz : Subgroup.closure (Set.range z) = ⊤) :
    gWith (fun E => ¬ HasNormalPrime 5 E ∧ Nonempty (GroupExtension N E (H ⋊[φ] T)))
      (Nat.card N * Nat.card (H ⋊[φ] T)) ≤
      45 * ((2 ^ n) ^ (n - 4 + 1)) ^ Nat.card I * (2 ^ n) ^ (b + 1).choose 2 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic H := isCyclic_of_card_fifteen hH
  let M := MulAut N
  let : Finite M := Finite.of_injective (fun a : M => (a : N → N)) DFunLike.coe_injective
  let : Finite (H →* M) := Finite.of_injective (fun a : H →* M => (a : H → M))
    DFunLike.coe_injective
  let hTpg := IsPGroup.of_card (p := 2) hT
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 (by rw [hH]; decide)
  obtain ⟨A, hA, hcover⟩ := exists_fifteen_action_cover_of_small_binary_kernel hN hn hH
  let F := {f : H →* M // A f ∧ f y ≠ 1}
  let C (f : H →* M) (i : I) := {a : M // MulAut.conj a (f y) = f (φ (z i) y)}
  let B := (2 ^ n) ^ (n - 4 + 1)
  let SAction (e : (H →* M) × (I → M)) : Prop :=
    A e.1 ∧ e.1 y ≠ 1 ∧ ∀ i, MulAut.conj (e.2 i) (e.1 y) = e.1 (φ (z i) y)
  have hC (f : F) (i : I) : Nat.card (C f.val i) ≤ B := by
    have hNpg := IsPGroup.of_card (p := 2) hN
    have ho : orderOf (f.val y) = 5 := orderOf_eq_prime
      (by rw [← map_pow, show y ^ 5 = 1 from hy ▸ pow_orderOf_eq_one y, map_one]) f.property.2
    have hC := card_centralizer_order_five_mulAut_le_power_rank hNpg (f.val y) ho
    have hr := rank_le_of_card_two_pow N hN
    rw [hN] at hC
    exact (card_conjugation_fibre_le_centralizer _ _).trans
      (hC.trans (Nat.pow_le_pow_right (by positivity) (by omega)))
  have hActions : Nat.card {e // SAction e} ≤ 45 * B ^ Nat.card I := by
    let code (e : {e // SAction e}) : Σ f : F, ∀ i, C f.val i :=
      ⟨⟨e.val.1, e.property.1, e.property.2.1⟩, fun i => ⟨e.val.2 i, e.property.2.2 i⟩⟩
    have hcode : Function.Injective code := by
      intro f g h
      apply Subtype.ext
      let forget (e : Σ f : F, ∀ i, C f.val i) : (H →* M) × (I → M) :=
        (e.1.val, fun i => (e.2 i).val)
      exact congrArg forget h
    let : Fintype I := Fintype.ofFinite I
    let : Fintype F := Fintype.ofFinite F
    have hprod (f : F) : Nat.card (∀ i, C f.val i) ≤ B ^ Nat.card I := by
      rw [Nat.card_pi]
      calc
        _ ≤ ∏ _i : I, B := Finset.prod_le_prod fun i _ => hC f i
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card]
    have hF : Nat.card F ≤ 45 := by
      let f (x : F) : {f // A f} := ⟨x.val, x.property.1⟩
      exact (Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun y : {f // A f} => y.val) h))).trans hA
    calc
      _ ≤ Nat.card (Σ f : F, ∀ i, C f.val i) := Nat.card_le_card_of_injective code hcode
      _ = ∑ f : F, Nat.card (∀ i, C f.val i) := Nat.card_sigma
      _ ≤ ∑ _f : F, B ^ Nat.card I := sum_le_sum fun f _ => hprod f
      _ ≤ _ := by
        rw [sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card]
        exact Nat.mul_le_mul_right _ hF
  have hbound := gWith_semidirect_extension_le_of_restricted_action_relator_cover φ z hz hT
    (fun E => ¬ HasNormalPrime 5 E) SAction hActions (by
      intro E S hE
      obtain ⟨D, _, _, _⟩ :=
        S.exists_semidirectSection_with_complementLift_in_two_subgroup_of_nine_or_fifteen
          (Or.inr rfl) hN hH hTpg
      let α := D.normalLift
      let l (i : I) := D.complementLift (z i)
      obtain ⟨e, he⟩ := hcover (S.conjAct.comp α)
      let S' := changeKernel e.symm S
      have hf : S'.conjAct.comp α = (MulAut.conj e).toMonoidHom.comp (S.conjAct.comp α) := by
        apply MonoidHom.ext
        intro w
        change (changeKernel e⁻¹ S).conjAct (α w) = _
        rw [conjAct_changeKernel_eq, inv_inv]
        rfl
      refine ⟨S', α, l, D.normalLift_rightHom, fun i => D.complementLift_rightHom (z i),
        fun i => D.commute (z i), hf.symm ▸ he,
        odd_lift_order_five_action_ne_one hN φ S' α D.normalLift_rightHom y hy hE, ?_⟩
      intro i
      change MulAut.conj (S'.conjAct (l i)) (S'.conjAct (α y)) =
        S'.conjAct (α (φ (z i) y))
      rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, D.commute (z i) y, mul_inv_cancel_right])
  rw [hN] at hbound ⊢
  exact hbound

end Erdos1160

/-- info: 'Erdos1160.odd_lift_order_five_action_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_lift_order_five_action_ne_one

/-- info: 'Erdos1160.gWith_order960_small_core_fixed_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order960_small_core_fixed_kernel_le
