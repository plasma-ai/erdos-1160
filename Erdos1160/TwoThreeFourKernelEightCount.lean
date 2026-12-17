module

public import Erdos1160.TwoThreeFourLiftRealization
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Triangle quotient extensions with kernel of order eight

An order-three lift can be chosen by taking a power of any lift.
The two remaining relator values lie in fibers of the inner
automorphism map. Each fiber has at most as many elements as the center.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

namespace TwoThreeFourLiftData

variable {N E Q : Type} [Group N] [Group E] [Group Q]

/-- Relations on the lift actions and their kernel values. -/
structure InnerAdmissible (d : TwoThreeFourLiftData N) : Prop where
  square_inner : d.action false ^ 2 = MulAut.conj d.square
  action_cube : d.action true ^ 3 = 1
  fourth_inner : (d.action false * d.action true) ^ 4 = MulAut.conj d.fourth

/-- The lift equations force the specified inner automorphisms. -/
theorem Realized.innerAdmissible {S : GroupExtension N E Q} {a b : Q}
    {d : TwoThreeFourLiftData N} (hr : d.Realized S a b) : d.InnerAdmissible := by
  obtain ⟨lift, _, _, hconj, hsq, hcube, hfour⟩ := hr
  have ha (t : Bool) : d.action t = S.conjAct (lift t) := by
    apply MulEquiv.ext
    intro n
    apply S.inl_injective
    rw [S.inl_conjAct_comm, hconj t, mul_inv_cancel_right]
  have hi (n : N) : S.conjAct (S.inl n) = MulAut.conj n := by
    apply MulEquiv.ext
    intro m
    apply S.inl_injective
    rw [S.inl_conjAct_comm, MulAut.conj_apply, map_mul, map_mul, map_inv]
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, ← map_pow, hsq, hi]
  · rw [ha, ← map_pow, hcube, map_one]
  · rw [ha, ha, ← map_mul, ← map_pow, hfour, hi]

/-- For a kernel of order eight, the second lift may be chosen with cube one. -/
theorem exists_realized_of_card_eight [Finite N] (S : GroupExtension N E Q) (hN : Nat.card N = 8)
    {a b : Q} (ha : a ^ 2 = 1) (hb : b ^ 3 = 1) (hab : (a * b) ^ 4 = 1) :
    ∃ d : TwoThreeFourLiftData N, d.Realized S a b := by
  have hinl (v : E) (hv : S.rightHom v = 1) : ∃ n : N, S.inl n = v := by
    rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom]
    exact MonoidHom.mem_ker.mpr hv
  obtain ⟨x, hx⟩ := S.rightHom_surjective a
  obtain ⟨z, hz⟩ := S.rightHom_surjective b
  obtain ⟨k, hk⟩ := hinl (z ^ 3) (by rw [map_pow, hz, hb])
  let y := z ^ 16
  have hy : S.rightHom y = b := by
    rw [show y = z ^ (3 * 5 + 1) from rfl, map_pow, hz, pow_succ, pow_mul, hb, one_pow, one_mul]
  have hzpow : z ^ (3 * 8) = 1 := by
    have hpow := pow_card_eq_one' (x := k)
    rw [hN] at hpow
    rw [pow_mul, ← hk, ← map_pow, hpow, map_one]
  have hyp : y ^ 3 = 1 := by
    change (z ^ 16) ^ 3 = 1
    rw [← pow_mul, show 16 * 3 = (3 * 8) * 2 by decide, pow_mul, hzpow, one_pow]
  obtain ⟨u, hu⟩ := hinl (x ^ 2) (by rw [map_pow, hx, ha])
  obtain ⟨v, hv⟩ := hinl ((x * y) ^ 4) (by rw [map_pow, map_mul, hx, hy, hab])
  let lift : Bool → E := fun t => if t then y else x
  let d : TwoThreeFourLiftData N := ⟨fun t => S.conjAct (lift t), u, v⟩
  refine ⟨d, lift, hx, hy, ?_, hu.symm, hyp, hv.symm⟩
  intro t n
  change lift t * S.inl n = S.inl (S.conjAct (lift t) n) * lift t
  rw [S.inl_conjAct_comm, inv_mul_cancel_right]

end TwoThreeFourLiftData

private theorem ker_conj_eq_center {N : Type*} [Group N] :
    (MulAut.conj : N →* MulAut N).ker = Subgroup.center N := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro hx y
    have hy := DFunLike.congr_fun hx y
    change x * y * x⁻¹ = y at hy
    exact (mul_inv_eq_iff_eq_mul.mp hy).symm
  · intro hx
    apply MulEquiv.ext
    intro y
    change x * y * x⁻¹ = y
    rw [← hx y, mul_inv_cancel_right]

private theorem card_conj_fiber_le {N : Type*} [Group N] [Finite N] (u : MulAut N) :
    Nat.card {x : N // MulAut.conj x = u} ≤ Nat.card (Subgroup.center N) := by
  by_cases h : Nonempty {x : N // MulAut.conj x = u}
  · obtain ⟨⟨x, rfl⟩⟩ := h
    change Nat.card ((MulAut.conj : N →* MulAut N) ⁻¹' {MulAut.conj x} : Set N) ≤ _
    rw [Nat.card_congr (MonoidHom.fiberEquivKer MulAut.conj x), ker_conj_eq_center]
  · let : IsEmpty {x : N // MulAut.conj x = u} := not_nonempty_iff.mp h
    exact Nat.card_le_card_of_injective (fun x => isEmptyElim x) fun x => isEmptyElim x

/-- A list of representatives for the two lift actions bounds the extension
count by its size times the square of the center order. -/
theorem gWith_two_three_four_kernel_eight_le {N Q I : Type} [Group N] [Finite N] [Group Q] [Finite I]
    (hN : Nat.card N = 8) {a b : Q} (ha : a ^ 2 = 1) (hb : b ^ 3 = 1)
    (hab : (a * b) ^ 4 = 1) (hgen : Subgroup.closure ({a, b} : Set Q) = ⊤)
    (action : I → Bool → MulAut N)
    (hcover : ∀ d : TwoThreeFourLiftData N, d.InnerAdmissible →
      ∃ i, ∃ e : MulAut N, ∀ t n, e (d.action t n) = action i t (e n)) :
    gWith (fun G => Nonempty (GroupExtension N G Q)) 192 ≤
      Nat.card I * Nat.card (Subgroup.center N) ^ 2 := by
  classical
  let R (i : I) := {u : N // MulAut.conj u = action i false ^ 2} ×
    {v : N // MulAut.conj v = (action i false * action i true) ^ 4}
  let J := Σ i : I, R i
  let d (j : J) : TwoThreeFourLiftData N := ⟨action j.1, j.2.1.val, j.2.2.val⟩
  let model (j : J) : FiniteGrp.{0} :=
    have : Finite (TwoThreeFourLiftGroup (d j)) := (twoThreeFourLiftGroup_finite_card_le (d j)).1
    FiniteGrp.of (TwoThreeFourLiftGroup (d j))
  have hsub : classesWith (fun G => Nonempty (GroupExtension N G Q)) 192 ⊆
      Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG, ⟨S⟩⟩, rfl⟩
    obtain ⟨data, hr⟩ := TwoThreeFourLiftData.exists_realized_of_card_eight S hN ha hb hab
    obtain ⟨i, e, he⟩ := hcover data hr.innerAdmissible
    let d' : TwoThreeFourLiftData N := ⟨action i, e data.square, e data.fourth⟩
    have hr' : d'.Realized (changeKernel e.symm S) a b :=
      hr.changeKernel e he rfl rfl
    have hd := hr'.innerAdmissible
    let j : J := ⟨i, ⟨d'.square, hd.square_inner.symm⟩, ⟨d'.fourth, hd.fourth_inner.symm⟩⟩
    have hrj : (d j).Realized (changeKernel e.symm S) a b := hr'
    obtain ⟨f, hf⟩ := hrj.surjects hgen
    let : Finite (TwoThreeFourLiftGroup (d j)) := (twoThreeFourLiftGroup_finite_card_le (d j)).1
    have hle := (twoThreeFourLiftGroup_finite_card_le (d j)).2
    have hge := Nat.card_le_card_of_surjective f hf
    have hcard : Nat.card (TwoThreeFourLiftGroup (d j)) = Nat.card G := by
      rw [hN] at hle
      omega
    exact ⟨j, (cls_eq_iff (model j) G).2 ⟨MulEquiv.ofBijective f
      ((Nat.bijective_iff_surjective_and_card f).2 ⟨hf, hcard⟩)⟩⟩
  let : Fintype I := Fintype.ofFinite _
  have hR (i : I) : Nat.card (R i) ≤ Nat.card (Subgroup.center N) ^ 2 := by
    dsimp only [R]
    rw [Nat.card_prod, show Nat.card (Subgroup.center N) ^ 2 = _ from pow_two _]
    exact Nat.mul_le_mul (card_conj_fiber_le _) (card_conj_fiber_le _)
  calc
    gWith (fun G => Nonempty (GroupExtension N G Q)) 192 ≤ (Set.range (cls ∘ model)).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ Nat.card J := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ i : I, Nat.card (R i) := Nat.card_sigma
    _ ≤ ∑ _i : I, Nat.card (Subgroup.center N) ^ 2 := Finset.sum_le_sum fun i _ => hR i
    _ = Nat.card I * Nat.card (Subgroup.center N) ^ 2 := by
      simp [← Nat.card_eq_fintype_card]

/-- info: 'Erdos1160.gWith_two_three_four_kernel_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_two_three_four_kernel_eight_le

end Erdos1160
