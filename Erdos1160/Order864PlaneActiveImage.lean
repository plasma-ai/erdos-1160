module

public import Erdos1160.TernaryPlaneImageGroups
import Mathlib.Algebra.GroupWithZero.Action.End

/-!
# Active ternary actions on the plane at order 864

The fixed subgroup of a nontrivially acting normal ternary subgroup
would give an invariant line. The remaining images are the determinant
kernel and the full ternary linear group.
-/

@[expose] public section

namespace Erdos1160

private theorem exists_invariant_three_of_nontrivial_normal_three_action
    {K Q : Type*} [Group K] [Finite K] [Group Q] [Finite Q]
    (hK : Nat.card K = 9) (a : Q →* MulAut K) (P : Subgroup Q) (hP : IsPGroup 3 P)
    (hPn : P.Normal) (hactive : ¬ P ≤ a.ker) :
    ∃ L : Subgroup K, Nat.card L = 3 ∧ ∀ (q : Q) (x : K), x ∈ L → a q x ∈ L := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : MulDistribMulAction P K := MulDistribMulAction.compHom K (a.comp P.subtype)
  let L := FixedPoints.subgroup P K
  have hLmem (x : K) : x ∈ L ↔ ∀ p : P, a p x = x := Iff.rfl
  have hLdiv : Nat.card L ∣ 9 := hK ▸ L.card_subgroup_dvd_card
  have hLmod := hP.card_modEq_card_fixedPoints K
  change Nat.card K % 3 = Nat.card L % 3 at hLmod
  rw [hK] at hLmod
  have hLcases : Nat.card L = 3 ∨ Nat.card L = 9 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 9) hLdiv
    interval_cases h : Nat.card L
    all_goals norm_num [h] at *
  rcases hLcases with hL | hL
  · refine ⟨L, hL, fun q x hx => (hLmem _).mpr fun p => ?_⟩
    let p' : P := ⟨q⁻¹ * (p : Q) * q, by
      simpa only [inv_inv] using hPn.conj_mem _ p.property q⁻¹⟩
    have hp : (p : Q) * q = q * p' := by
      change (p : Q) * q = q * (q⁻¹ * (p : Q) * q)
      simp only [← mul_assoc, mul_inv_cancel, one_mul]
    change (a p * a q) x = a q x
    rw [← map_mul, hp, map_mul, MulAut.mul_apply, (hLmem x).mp hx p']
  · have htop : L = ⊤ := L.eq_top_of_card_eq (hL.trans hK.symm)
    exfalso
    apply hactive
    intro p hp
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro x
    have hx : x ∈ L := htop.symm ▸ Subgroup.mem_top x
    exact (hLmem x).mp hx ⟨p, hp⟩

/-- An irreducible plane action of an order-96 group with nontrivial Sylow
three action has determinant-one or full image, with kernel order four or two. -/
theorem order864_plane_active_image {K Q : Type*} [Group K] [Finite K]
    [Group Q] [Finite Q] [Fact (Nat.Prime 3)]
    (e : MulAut K ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (hK : Nat.card K = 9) (a : Q →* MulAut K) (hQ : Nat.card Q = 96)
    (R : Sylow 3 Q) (hactive : ¬ R.toSubgroup ≤ a.ker)
    (hirreducible : ∀ L : Subgroup K, Nat.card L = 3 →
      ¬ ∀ (q : Q) (x : K), x ∈ L → a q x ∈ L) :
    let f := e.toMonoidHom.comp a
    ¬ R.toSubgroup.Normal ∧
      ((f.range = Matrix.GeneralLinearGroup.det.ker ∧ Nat.card a.ker = 4) ∨
      (f.range = ⊤ ∧ Nat.card a.ker = 2)) := by
  let f := e.toMonoidHom.comp a
  let H := f.range
  let P := R.mapSurjective f.rangeRestrict_surjective
  let b : H →* MulAut K := e.symm.toMonoidHom.comp H.subtype
  have hb (q : Q) : b (f.rangeRestrict q) = a q := e.symm_apply_apply (a q)
  have hPactive : ¬ P.toSubgroup ≤ b.ker := by
    intro h
    apply hactive
    intro q hq
    have hqP : f.rangeRestrict q ∈ P.toSubgroup :=
      Subgroup.mem_map_of_mem f.rangeRestrict hq
    exact MonoidHom.mem_ker.mpr ((hb q).symm.trans (MonoidHom.mem_ker.mp (h hqP)))
  have hPnormal : ¬ P.toSubgroup.Normal := by
    intro h
    obtain ⟨L, hLcard, hL⟩ := exists_invariant_three_of_nontrivial_normal_three_action hK b
      P.toSubgroup P.isPGroup' h hPactive
    exact hirreducible L hLcard fun q x hx => by
      simpa only [hb] using hL (f.rangeRestrict q) x hx
  have hRnormal : ¬ R.toSubgroup.Normal := fun h =>
    hPnormal (h.map f.rangeRestrict f.rangeRestrict_surjective)
  have hthree : 3 ∣ Nat.card H := by
    obtain ⟨n, hn⟩ := P.isPGroup'.exists_card_eq
    have hn₀ : n ≠ 0 := by
      intro hn₀
      have hPbot : P.toSubgroup = ⊥ := Subgroup.card_eq_one.mp (by simpa [hn₀] using hn)
      exact hPactive (hPbot.symm ▸ bot_le)
    have hPcard : 3 ∣ Nat.card P := by rw [hn]; exact dvd_pow_self 3 hn₀
    exact hPcard.trans P.toSubgroup.card_subgroup_dvd_card
  have hd : Nat.card H ∣ 2 ^ 5 * 3 := by
    rw [show (2 : ℕ) ^ 5 * 3 = 96 by decide, ← hQ]
    exact Subgroup.card_range_dvd f
  obtain ⟨d, k, hd, hk, he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨u, _, hd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hk₃ : k = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hk with hk₁ | hk₃
    · rw [he, hd, hk₁, mul_one] at hthree
      exact ((by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hthree)).elim
    · exact hk₃
  have hH : Nat.card H = 2 ^ u * 3 := by rw [he, hd, hk₃]
  have hker : f.ker = a.ker := by
    ext x
    change e (a x) = 1 ↔ a x = 1
    rw [← map_one e, e.injective.eq_iff]
  have hcard := Subgroup.card_ker_mul_card_range f
  rw [hker, hQ] at hcard
  refine ⟨hRnormal, ?_⟩
  rcases ternary_plane_image_of_nonnormal_sylow_three H hH P hPnormal with
    ⟨hu, hImage⟩ | ⟨hu, hImage⟩
  · have hsize : Nat.card f.range = 24 := by
      change Nat.card H = 24
      rw [hH, hu]
      decide
    rw [hsize] at hcard
    exact Or.inl ⟨hImage, by omega⟩
  · have hsize : Nat.card f.range = 48 := by
      change Nat.card H = 48
      rw [hH, hu]
      decide
    rw [hsize] at hcard
    exact Or.inr ⟨hImage, by omega⟩

end Erdos1160

/-- info: 'Erdos1160.order864_plane_active_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order864_plane_active_image
