module

public import Erdos1160.BinaryFrattiniOddActions
public import Erdos1160.DihedralBinaryKernelCount
import Mathlib.Tactic.IntervalCases

/-!
# Common fixed points of order-nine actions on binary groups
-/

@[expose] public section

namespace Erdos1160

private theorem faithful_odd_nine_quotient_by_fixed {H V : Type} [Group H] [Finite H]
    [CommGroup V] (hH : Nat.card H = 9) (hv : ∀ x : V, x ^ 2 = 1)
    (a : H →* MulAut V) (ha : Function.Injective a) :
    ∃ F : Subgroup V, (∀ v, v ∈ F ↔ ∀ h, a h v = v) ∧
      ∃ b : H →* MulAut (V ⧸ F), Function.Injective b := by
  let F : Subgroup V :=
    { carrier := {x | ∀ h, a h x = x}
      one_mem' := by simp
      mul_mem' := fun hx hy h => by rw [map_mul, hx h, hy h]
      inv_mem' := fun hx h => by rw [map_inv, hx h] }
  have hmap (h : H) : F.map (a h).toMonoidHom = F := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change (∀ u, a u y = y) at hy
      change a h y ∈ F
      rw [hy h]
      exact hy
    · intro hx
      exact ⟨x, hx, hx h⟩
  let π := QuotientGroup.mk' F
  let b : H →* MulAut (V ⧸ F) :=
    { toFun h := QuotientGroup.congr F F (a h) (hmap h)
      map_one' := by
        ext q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective F q
        change π (a 1 x) = π x
        rw [map_one]
        rfl
      map_mul' := fun h j => by
        ext q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective F q
        change π (a (h * j) x) = π (a h (a j x))
        rw [map_mul, MulAut.mul_apply] }
  refine ⟨F, fun _ => Iff.rfl, b, ?_⟩
  rw [← MonoidHom.ker_eq_bot_iff]
  apply bot_unique
  intro h hh
  rw [Subgroup.mem_bot]
  apply ha
  rw [map_one]
  have hb := MonoidHom.mem_ker.mp hh
  let e := a h
  have hsq : e ^ 2 = 1 := by
    ext x
    let y := e x / x
    have hy : y ∈ F := QuotientGroup.eq_iff_div_mem.mp <|
      show π (e x) = π x from congrArg (fun u : MulAut (V ⧸ F) => u (π x)) hb
    have hf : e y = y := hy h
    have hx : e x = y * x := (div_mul_cancel (e x) x).symm
    change (e ^ 2) x = x
    rw [pow_two, MulAut.mul_apply]
    calc
      e (e x) = e (y * x) := congrArg e hx
      _ = y * e x := by rw [map_mul, hf]
      _ = y * (y * x) := congrArg (y * ·) hx
      _ = x := by rw [← mul_assoc, ← pow_two, hv, one_mul]
  have h9 : e ^ 9 = 1 := orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_map_dvd a h).trans (hH ▸ orderOf_dvd_natCard h))
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide)
    (orderOf_dvd_iff_pow_eq_one.mpr hsq) (orderOf_dvd_iff_pow_eq_one.mpr h9))

/-- A faithful action of order nine on a finite 2-group has a common fixed
subgroup of index at least sixteen. -/
theorem sixteen_mul_card_common_fixed_le {N H : Type} [Group N] [Finite N]
    [Group H] [Finite H] (hN : IsPGroup 2 N) (hH : Nat.card H = 9)
    (f : H →* MulAut N) (hf : Function.Injective f) :
    16 * Nat.card {x : N // ∀ h : H, f h x = x} ≤ Nat.card N := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut N) := Finite.of_injective
    (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  have hHP : IsPGroup 3 H := IsPGroup.of_card (n := 2) hH
  obtain ⟨S, hS⟩ := (hHP.of_surjective f.rangeRestrict f.rangeRestrict_surjective).exists_le_sylow
  let fS : H →* S := f.codRestrict S fun h => hS ⟨h, rfl⟩
  have hfS : Function.Injective fS := fun _ _ he => hf (congrArg Subtype.val he)
  obtain ⟨e⟩ := frattini_binary_coordinates hN
  let V := Multiplicative (Fin (Group.rank N) → ZMod 2)
  let a : H →* MulAut V :=
    (MulAut.congr e).toMonoidHom.comp ((frattiniQuotientMulAut N).comp f)
  have ha : Function.Injective a :=
    (MulAut.congr e).injective.comp
      ((frattiniQuotientMulAut_injective_on_sylow_three hN S).comp hfS)
  have hsq (x : V) : x ^ 2 = 1 := by
    rw [pow_two]
    apply Multiplicative.toAdd.injective
    funext i
    change x.toAdd i + x.toAdd i = 0
    exact CharTwo.add_self_eq_zero _
  obtain ⟨F, hF, b, hb⟩ := faithful_odd_nine_quotient_by_fixed hH hsq a ha
  let q : N →* V := e.toMonoidHom.comp (QuotientGroup.mk' (frattini N))
  have hq : Function.Surjective q := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hV := hN.of_surjective q hq
  have hQ := hV.of_surjective (QuotientGroup.mk' F) (QuotientGroup.mk'_surjective F)
  have h9 : 9 ∣ Nat.card (MulAut (V ⧸ F)) := hH ▸ Subgroup.card_dvd_of_injective b hb
  have hlin := odd_prime_pow_dvd_glCard_of_dvd_mulAut hQ Nat.prime_three (by decide)
    (t := 2) (show 3 ^ 2 ∣ Nat.card (MulAut (V ⧸ F)) from h9)
  obtain ⟨k, hk⟩ := hQ.exists_card_eq
  have hrank := rank_le_of_card_two_pow (V ⧸ F) hk
  have hr : 4 ≤ Group.rank (V ⧸ F) := by
    by_contra! h
    generalize he : Group.rank (V ⧸ F) = d at h hlin
    interval_cases d <;> exact (by decide +kernel : ¬ 3 ^ 2 ∣ Higman.glCard _) hlin
  have hi : 16 ≤ F.index := by
    rw [F.index_eq_card, hk]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (hr.trans hrank)
  let K := F.comap q
  have hKidx : K.index = F.index := F.index_comap_of_surjective hq
  let inject (x : {x : N // ∀ h : H, f h x = x}) : K :=
    ⟨x.val, (hF (q x.val)).mpr fun h => by
      change e (frattiniQuotientMulAut N (f h)
        (e.symm (e (QuotientGroup.mk x.val)))) = e (QuotientGroup.mk x.val)
      rw [e.symm_apply_apply, frattiniQuotientMulAut_apply_mk, x.property h]⟩
  have hc := Nat.card_le_card_of_injective inject (fun _ _ he => Subtype.ext (congrArg (fun z : K => (z : N)) he))
  calc
    _ ≤ F.index * Nat.card K := Nat.mul_le_mul hi hc
    _ = Nat.card N := by rw [← hKidx]; exact K.index_mul_card

end Erdos1160
