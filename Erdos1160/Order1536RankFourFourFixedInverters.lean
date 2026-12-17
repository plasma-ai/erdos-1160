module

public import Erdos1160.FrattiniLangOrbitCount
public import Erdos1160.DihedralExactFixedRotationCount
public import Erdos1160.FrattiniImageSylowThree

import all Erdos1160.Order256SixteenFixedInverters

/-!
# Rank-four dihedral rotations fixing four elements of an order-256 kernel

A reflection acts on the fixed and moving parts of the Frattini quotient.
When all quotient vectors move, choosing Lang seeds reduces the lift count
to sixteen. When one plane is fixed, the fixed seeds have unique offsets.
-/

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

private theorem closure_rotation_orbits_of_eq_frattini_marks {N I : Type*} [Group N]
    [Finite N] (a : MulAut N) (u v : I → N) (r : ℕ)
    (he : ∀ i, QuotientGroup.mk' (frattini N) (u i) = QuotientGroup.mk' (frattini N) (v i))
    (hgen : closure (Set.range (fun i : Fin r × I => (a ^ (i.1 : ℕ)) (v i.2))) = ⊤) :
    closure (Set.range (fun i : Fin r × I => (a ^ (i.1 : ℕ)) (u i.2))) = ⊤ := by
  let p := QuotientGroup.mk' (frattini N)
  let w (j : Fin r × I) := (a ^ (j.1 : ℕ)) (u j.2)
  let z (j : Fin r × I) := (a ^ (j.1 : ℕ)) (v j.2)
  change closure (Set.range w) = ⊤
  have hwz : p ∘ w = p ∘ z := by
    funext j
    change QuotientGroup.mk ((a ^ (j.1 : ℕ)) (u j.2)) =
      QuotientGroup.mk ((a ^ (j.1 : ℕ)) (v j.2))
    rw [← frattiniQuotientMulAut_apply_mk, ← frattiniQuotientMulAut_apply_mk]
    exact congrArg (frattiniQuotientMulAut N (a ^ (j.1 : ℕ))) (he j.2)
  have hm : (closure (Set.range w)).map p = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp, hwz, Set.range_comp, ← MonoidHom.map_closure,
      show closure (Set.range z) = ⊤ from hgen,
      map_top_of_surjective p (QuotientGroup.mk'_surjective _)]
  apply frattini_nongenerating
  rw [sup_comm, ← QuotientGroup.comap_map_mk', hm, comap_top]

/-- If a rank-four kernel of order 256 has exactly four rotation-fixed
elements, at most 480 reflection actions invert the given rotation. -/
theorem card_order256_rank_four_four_fixed_inverters_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (hR : Group.rank N = 4)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} = 4) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} ≤ 480 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let u := f a
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) := Finite.of_injective
    (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hu : u ^ 3 = 1 := by
    have hpow : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
    change f a ^ 3 = 1
    rw [← map_pow, hpow, map_one]
  have hune : u ≠ 1 := frattini_order_three_ne_one hp a ha
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let A := MulAut.congr e u
  let α := binaryMulAutLinearEquiv V A
  have hα : α ^ 3 = 1 := by
    change (binaryMulAutLinearEquiv V (MulAut.congr e u)) ^ 3 = 1
    rw [← map_pow, ← map_pow, hu, map_one, map_one]
  have hαne : α ≠ 1 := by
    intro h
    apply hune
    have hA : A = 1 := (binaryMulAutLinearEquiv V).injective
      (h.trans (map_one (binaryMulAutLinearEquiv V)).symm)
    exact (MulAut.congr e).injective (hA.trans (map_one (MulAut.congr e)).symm)
  have hdim : Module.finrank (ZMod 2) V = 4 := by
    simp [V, Module.finrank_fintype_fun_eq_card, hR]
  have hΦ : Nat.card (frattini N) = 16 := by
    have h := (frattini N).card_eq_card_quotient_mul_card_subgroup
    rw [hN, card_frattini_quotient_two_pow_rank hp, hR] at h
    omega
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let s := Nat.card {x : frattini N // a (x : N) = (x : N)}
  have hfc := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) at hfc
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hfcpow, hF] at hprod
  change 4 = s * 2 ^ d at hprod
  have hsplit := ternaryFixed_finrank_add_moving α hα
  rw [hdim] at hsplit
  change d + Module.finrank (ZMod 2) (ternaryMoving α) = 4 at hsplit
  have hmov := ternary_moving_finrank_eq_two_or_four α hα hαne (by omega)
  have hInv :
      Nat.card {b : MulAut Q // b ^ 2 = 1 ∧ b * u = u⁻¹ * b} = Nat.card (BinaryInverters α) := by
    rw [← card_binary_mulAut_inverters_eq A]
    apply Nat.card_congr ((MulAut.congr e).toEquiv.subtypeEquiv ?_)
    intro b
    change (b ^ 2 = 1 ∧ b * u = u⁻¹ * b) ↔
      (MulAut.congr e b ^ 2 = 1 ∧ MulAut.congr e b * MulAut.congr e u =
        (MulAut.congr e u)⁻¹ * MulAut.congr e b)
    simp only [← map_pow, ← map_one (MulAut.congr e), ← map_inv, ← map_mul,
      (MulAut.congr e).injective.eq_iff]
  have hb := card_inverters_le_of_hom f a
  rw [hInv] at hb
  apply hb.trans
  rcases hmov with hm | hm
  · have hd : d = 2 := by omega
    have hs : s = 1 := by rw [hd] at hprod; omega
    obtain ⟨g, w, hg, hgen⟩ :=
      exists_binary_ternary_frattini_generators hp a ha e (Or.inl rfl : 1 = 1 ∨ 1 = 2) hm
    have hl := card_frattini_kernel_centralizer_le_of_orbit_generators a 3 g w hg hgen
    rw [Nat.card_fin, Nat.card_fin, hΦ] at hl
    change _ ≤ s ^ d * 16 ^ 1 at hl
    rw [hs, hd] at hl
    have hi := card_binary_inverters_le_fixed_mul_moving α hα
    change _ ≤ fixedInvolutionCap d *
      Nat.card (BinaryInverters (ternaryMovingRotation α hα)) at hi
    have hi' := card_binary_inverters_le_three (ternaryMovingRotation_cube α hα)
      (ternaryMovingRotation_free α hα) hm
    rw [hd, fixedInvolutionCap, ite_eq_right (by decide : (2 : ℕ) ≠ 4)] at hi
    exact (Nat.mul_le_mul (hi.trans (Nat.mul_le_mul_left _ hi')) hl).trans (by decide +kernel)
  · have hd : d = 0 := by omega
    have hs : s = 4 := by rw [hd, pow_zero, mul_one] at hprod; exact hprod.symm
    have hQfix : Nat.card {x : Q // u x = x} = 1 := by rw [hfcpow, hd, pow_zero]
    let : Subsingleton {x : Q // u x = x} := Finite.card_le_one_iff_subsingleton.mp hQfix.le
    have hfree (z : Q) (hz : u z = z) : z = 1 :=
      congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : {x : Q // u x = x}) ⟨1, map_one u⟩)
    obtain ⟨g, w, _, hgen⟩ :=
      exists_binary_ternary_frattini_generators hp a ha e (Or.inr rfl : 2 = 1 ∨ 2 = 2) hm
    let : IsEmpty (Fin d) := hd ▸ inferInstanceAs (IsEmpty (Fin 0))
    change closure (Set.range g ∪ Set.range
      (fun i : Fin 3 × Fin 2 => (a ^ (i.1 : ℕ)) (w i.2))) = ⊤ at hgen
    rw [Set.range_eq_empty, Set.empty_union] at hgen
    let p := QuotientGroup.mk' (frattini N)
    have hlift (i : Fin 2) : ∃ x : N, p (automorphismDisplacement a x) = p (w i) := by
      obtain ⟨q, hq⟩ := automorphismDisplacement_surjective u hfree (p (w i))
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (frattini N) q
      exact ⟨x, by rw [frattini_mk_automorphismDisplacement, hx]; exact hq⟩
    choose x hx using hlift
    have hxgen := closure_rotation_orbits_of_eq_frattini_marks a
      (fun i => automorphismDisplacement a (x i)) w 3 hx hgen
    have hc := card_frattini_kernel_centralizer_le_of_lang_orbit_generators a 3 x hxgen
    have hp := card_automorphismDisplacement_range_mul_fixed (frattiniSubgroupAut N a)
    have hfix : Nat.card {x : frattini N // frattiniSubgroupAut N a x = x} = 4 := by
      rw [← hs]
      apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
      intro z
      constructor
      · exact congrArg Subtype.val
      · intro hz
        apply Subtype.ext
        simpa only [frattiniSubgroupAut_apply_coe] using hz
    rw [hΦ, hfix] at hp
    have hcard : Nat.card (Set.range (automorphismDisplacement (frattiniSubgroupAut N a))) = 4 := by
      omega
    rw [Nat.card_fin, hcard] at hc
    exact Nat.mul_le_mul (card_binary_inverters_le_thirty_of_moving_finrank α hα
      (by change d ≤ 1; omega) hm) hc

/-- Each order-256 rank-four kernel contributes at most 7680 dihedral
extension classes when the rotation has four fixed elements. -/
theorem gWith_order1536_rank_four_four_fixed_kernel_le (N : FiniteGrp.{0})
    (hN : Nat.card N = 256) (hR : Group.rank N = 4) :
    gWith (HasExactFixedDihedralRotation N 4) 1536 ≤ 7680 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hN' : Nat.card N = 2 ^ 8 := hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN') P
  rw [hR] at hdiv
  have hpow : Nat.pow 3 (4 / 2 + (4 / 2).factorial.factorization 3) = 9 := by decide +kernel
  have h9 : Nat.card P ∣ 9 := hdiv.trans (dvd_of_eq hpow)
  have hP : (Nat.card P - 1) / 2 ≤ 4 := by
    have hcard : Nat.card P ≤ 9 := Nat.le_of_dvd (by decide) h9
    omega
  have h := gWith_exactFixed_dihedral_rotation_le N hN' (by decide : 4 < 2 ^ 8) P hP
    (fun a ha hF => card_order256_rank_four_four_fixed_inverters_le hN hR a ha hF)
  rwa [hN] at h

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_rank_four_four_fixed_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_rank_four_four_fixed_kernel_le
