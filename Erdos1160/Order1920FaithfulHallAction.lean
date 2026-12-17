module

public import Erdos1160.NormalPrime
public import Erdos1160.SemidirectExtensionSection
import Erdos1160.OrderFifteenCyclic
import all Erdos1160.OrderThreeHundredTwentyCentralizer

/-!
# Faithful Hall actions in the order-1920 core cases

An action kernel in the lifted order-fifteen subgroup would give a
normal subgroup of order three or five. For a faithful action on a
small binary kernel, an element of order five bounds the common
fixed subgroup.
-/

@[expose] public section

open MulAction SemidirectProduct Subgroup

namespace Erdos1160

private theorem normal_prime_of_dvd_center_order1920 {E : FiniteGrp.{0}}
    (hE : Nat.card E = 1920) (W : Subgroup E) [W.Normal]
    {p : ℕ} [Fact p.Prime] (hp : (1920 : ℕ).factorization p = 1)
    (hz : p ∣ Nat.card (center W)) : HasNormalPrime p E := by
  let P : Sylow p (center W) := default
  have hPp := P.dvd_card_of_dvd_card hz
  have hPdiv : Nat.card P ∣ 1920 := hE ▸
    (P : Subgroup (center W)).card_subgroup_dvd_card.trans
      ((center W).card_subgroup_dvd_card.trans W.card_subgroup_dvd_card)
  obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
  have hkLe : k ≤ 1 := by
    have h := ((Fact.out : p.Prime).pow_dvd_iff_le_factorization (by decide : 1920 ≠ 0)).mp
      (hk ▸ hPdiv)
    rwa [hp] at h
  have hkNe : k ≠ 0 := by
    intro h
    have hone : Nat.card P = 1 := by rw [hk, h, pow_zero]
    exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp (hone ▸ hPp))
  have hPcard : Nat.card P = p := by rw [hk, show k = 1 by omega, pow_one]
  let : (P : Subgroup (center W)).Characteristic := P.characteristic_of_normal inferInstance
  let L₀ := (P : Subgroup (center W)).map (center W).subtype
  let : L₀.Characteristic := inferInstance
  let L := L₀.map W.subtype
  have hL : Nat.card L = Nat.card P :=
    (Subgroup.card_map_of_injective W.subtype_injective).trans
      (Subgroup.card_map_of_injective (center W).subtype_injective)
  exact ⟨L, inferInstance, hL.trans hPcard⟩

/-- The lifted subgroup of order fifteen acts faithfully on the kernel
when the ambient group has no normal subgroup of order three or five. -/
theorem order1920_hall_action_injective {N H T : Type} [Group N] [Group H] [Finite H] [Group T]
    {E : FiniteGrp.{0}} {φ : T →* MulAut H}
    (hE : Nat.card E = 1920) (hH : Nat.card H = 15)
    (hthree : ¬ HasNormalPrime 3 E) (hfive : ¬ HasNormalPrime 5 E)
    (S : GroupExtension N E (H ⋊[φ] T)) (D : S.SemidirectSection) :
    Function.Injective (S.conjAct.comp D.normalLift) := by
  let U : Subgroup (H ⋊[φ] T) := (SemidirectProduct.inl : H →* H ⋊[φ] T).range
  let : U.Normal := by
    change (SemidirectProduct.inl (φ := φ)).range.Normal
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  let W := U.comap S.rightHom
  let : W.Normal := Subgroup.normal_comap S.rightHom
  let α : H →* W := D.normalLift.codRestrict W fun h =>
    ⟨h, (D.normalLift_rightHom h).symm⟩
  have hα : Function.Injective α := by
    intro a b h
    apply SemidirectProduct.inl_injective (φ := φ)
    rw [← D.normalLift_rightHom a, ← D.normalLift_rightHom b]
    exact congrArg (fun (w : W) => S.rightHom (w : E)) h
  let f := S.conjAct.comp D.normalLift
  by_contra hf
  have hker : f.ker ≠ ⊥ := fun h => hf ((MonoidHom.ker_eq_bot_iff f).mp h)
  have hkerOne : Nat.card f.ker ≠ 1 := fun h => hker (f.ker.eq_bot_of_card_eq h)
  obtain ⟨p, hp, hpker⟩ := Nat.exists_prime_and_dvd hkerOne
  let : Fact p.Prime := ⟨hp⟩
  have hpFifteen : p ∣ 15 := hpker.trans (hH ▸ f.ker.card_subgroup_dvd_card)
  have hpCases : p = 3 ∨ p = 5 :=
    (hp.dvd_mul.mp (show p ∣ 3 * 5 from hpFifteen)).imp
      (fun h => ((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hp.ne_one)
      (fun h => ((Nat.dvd_prime Nat.prime_five).mp h).resolve_left hp.ne_one)
  let C := f.ker.map α
  have hAb := isMulCommutative_of_card_fifteen hH
  have hCW : C ≤ center W := by
    rintro _ ⟨h, hh, rfl⟩
    apply mem_center_iff.mpr
    intro x
    have hx : S.rightHom (x : E) ∈ U := x.property
    obtain ⟨a, ha⟩ := hx
    have hxker : (x : E) * (D.normalLift a)⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        D.normalLift_rightHom, ha, mul_inv_cancel]
    obtain ⟨n, hn⟩ := hxker
    have hx' : (x : E) = S.inl n * D.normalLift a := by
      rw [hn, inv_mul_cancel_right]
    have hAct : S.conjAct (D.normalLift h) = 1 := MonoidHom.mem_ker.mp hh
    have hncomm : Commute (D.normalLift h) (S.inl n) := by
      apply mul_inv_eq_iff_eq_mul.mp
      have hc := S.inl_conjAct_comm (e := D.normalLift h) (n := n)
      rw [hAct, MulAut.one_apply] at hc
      exact hc.symm
    have hha : Commute h a := hAb.is_comm.comm h a
    have hacomm : Commute (D.normalLift h) (D.normalLift a) := hha.map D.normalLift
    apply Subtype.ext
    change (x : E) * D.normalLift h = D.normalLift h * (x : E)
    rw [hx']
    exact (hncomm.mul_right hacomm).eq.symm
  have hCcard : Nat.card C = Nat.card f.ker := Subgroup.card_map_of_injective hα
  have hcenter : p ∣ Nat.card (center W) :=
    (hCcard.symm ▸ hpker).trans (Subgroup.card_dvd_of_le hCW)
  rcases hpCases with rfl | rfl
  · exact hthree (normal_prime_of_dvd_center_order1920 hE W (by decide +kernel) hcenter)
  · exact hfive (normal_prime_of_dvd_center_order1920 hE W (by decide +kernel) hcenter)

/-- A faithful order-fifteen action on a binary group of order sixteen,
thirty-two or sixty-four fixes at most one sixteenth of its elements. -/
theorem order1920_hall_fixed_card_bound {N H : Type*} [Group N] [Finite N] [Group H] [Finite H]
    {n : ℕ} (hN : Nat.card N = 2 ^ n) (hn₄ : 4 ≤ n) (hn₆ : n ≤ 6)
    (hH : Nat.card H = 15) (f : H →* MulAut N) (hf : Function.Injective f) :
    16 * Nat.card {x : N // ∀ h : H, f h x = x} ≤ 2 ^ n := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 (by rw [hH]; decide)
  let α := f a
  have hα : orderOf α = 5 := (orderOf_injective f hf a).trans ha
  let A := zpowers α
  let F := orderFiveFixedSubgroup α
  have hA : IsPGroup 5 A := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, hα, pow_one])
  have hproper : F ≠ ⊤ := by
    intro hF
    have he : α = 1 := by
      apply MulEquiv.ext
      intro x
      apply (mem_orderFiveFixedSubgroup_iff α x).mp
      change x ∈ F
      rw [hF]
      exact mem_top x
    simp [he] at hα
  have hFlt : Nat.card F < Nat.card N := by
    have hle := F.card_le_of_le (K := ⊤) le_top
    rw [card_top] at hle
    exact lt_of_le_of_ne hle (fun h => hproper (F.eq_top_of_card_eq h))
  have hm := hA.card_modEq_card_fixedPoints N
  change Nat.card N % 5 = Nat.card F % 5 at hm
  have hFdiv : Nat.card F ∣ 2 ^ n := hN ▸ F.card_subgroup_dvd_card
  have hNle : Nat.card N ≤ 64 := by
    rw [hN]
    exact Nat.pow_le_pow_right (by decide) hn₆
  have harith : ∀ k : Fin 7, 4 ≤ k.val → ∀ r : Fin 65, r.val ∣ 2 ^ k.val →
      r.val < 2 ^ k.val → 2 ^ k.val % 5 = r.val % 5 → 16 * r.val ≤ 2 ^ k.val := by
    decide +kernel
  have hFbound := harith ⟨n, Nat.lt_succ_of_le hn₆⟩ hn₄
    ⟨Nat.card F, (hFlt.trans_le hNle).trans (by decide : 64 < 65)⟩
    hFdiv (hN ▸ hFlt) (hN ▸ hm)
  let ι (x : {x : N // ∀ h : H, f h x = x}) : F :=
    ⟨x, (mem_orderFiveFixedSubgroup_iff α x).mpr (x.property a)⟩
  have hι : Function.Injective ι := fun _ _ h =>
    Subtype.ext (congrArg (fun z : F => (z : N)) h)
  exact (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective ι hι)).trans hFbound

/-- info: 'Erdos1160.order1920_hall_action_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order1920_hall_action_injective

/-- info: 'Erdos1160.order1920_hall_fixed_card_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order1920_hall_fixed_card_bound

end Erdos1160
