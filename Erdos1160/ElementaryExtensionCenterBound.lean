module

public import Erdos1160.ElementaryExtensionChartCount

/-!
# Central fibres of marked extension data

Fixing the conjugation of each lift determines the inner automorphisms
of its square and of every swap. Each inner automorphism has at most
as many preimages as the center of the kernel.
-/

@[expose] public section

namespace Erdos1160

open scoped BigOperators

private theorem card_conjugation_fibre_le {N : Type*} [Group N] [Finite N]
    (f : MulAut N) :
    Nat.card {z : N // MulAut.conj z = f} ≤ Nat.card (Subgroup.center N) := by
  by_cases h : Nonempty {z : N // MulAut.conj z = f}
  · obtain ⟨z⟩ := h
    let translate (y : {z : N // MulAut.conj z = f}) : Subgroup.center N := by
      have hconj : MulAut.conj ((z.val : N)⁻¹ * y.val) = 1 := by
        rw [map_mul, map_inv, z.property, y.property, inv_mul_cancel]
      refine ⟨z.val⁻¹ * y.val, Subgroup.mem_center_iff.mpr fun x => ?_⟩
      have hx := DFunLike.congr_fun hconj x
      simp only [MulAut.conj_apply, MulAut.one_apply] at hx
      have hx' := congrArg (· * (z.val⁻¹ * y.val)) hx
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using hx'.symm
    exact Nat.card_le_card_of_injective translate fun x y hxy =>
      Subtype.ext (mul_left_cancel (congrArg Subtype.val hxy))
  · let : IsEmpty {z : N // MulAut.conj z = f} := not_nonempty_iff.mp h
    simp

/-- At a fixed marked action, an elementary abelian quotient uses at most
one central fibre for each square and swap of the kernel coordinates. -/
theorem gWith_elementary_extension_chart_center_le {N Q ι : Type} [Group N] [Group Q]
    [Finite N] [Fintype ι] [LinearOrder ι]
    (P : FiniteGrp.{0} → Prop) (n : ℕ) (α : ι → MulAut N)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : ι → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        (∀ i, S.conjAct (x i) = α i) ∧
        (∀ i, S.rightHom (x i) ^ 2 = 1) ∧
        ∀ i j, Commute (S.rightHom (x i)) (S.rightHom (x j))) :
    gWith P n ≤ Nat.card (Subgroup.center N) ^
      (Fintype.card ι + Fintype.card (ElementarySwapPosition ι)) := by
  let A (i : ι) : Set N := {z | MulAut.conj z = α i ^ 2}
  let B (p : ElementarySwapPosition ι) : Set N := {z |
    MulAut.conj z = (α p.val.2 * α p.val.1) * (α p.val.1 * α p.val.2)⁻¹}
  have hdata : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : ι → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        (∀ i, S.conjAct (x i) = α i) ∧
        (∀ i, ∃ a : A i, x i ^ 2 = S.inl a) ∧
        ∀ p : ElementarySwapPosition ι, ∃ b : B p,
          x p.val.2 * x p.val.1 = S.inl b * (x p.val.1 * x p.val.2) := by
    intro E hE hPE
    obtain ⟨S, x, hbij, hact, hsq, hcomm⟩ := hP E hE hPE
    have hconj (z : N) : S.conjAct (S.inl z) = MulAut.conj z := by
      ext a
      apply S.inl_injective
      rw [GroupExtension.inl_conjAct_comm, MulAut.conj_apply, map_mul, map_mul, map_inv]
    refine ⟨S, x, hbij, hact, ?_, ?_⟩
    · intro i
      have hmem : x i ^ 2 ∈ S.inl.range :=
        S.range_inl_eq_ker_rightHom.symm ▸ MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (hsq i))
      obtain ⟨z, hz⟩ := hmem
      refine ⟨⟨z, ?_⟩, hz.symm⟩
      change MulAut.conj z = α i ^ 2
      rw [← hconj, hz, map_pow, hact]
    · intro p
      rcases p with ⟨⟨i, j⟩, hij⟩
      have hmem : x j * x i * (x i * x j)⁻¹ ∈ S.inl.range := by
        rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul,
          (hcomm j i).eq, mul_inv_cancel]
      obtain ⟨z, hz⟩ := hmem
      refine ⟨⟨z, ?_⟩, ?_⟩
      · change MulAut.conj z = (α j * α i) * (α i * α j)⁻¹
        rw [← hconj, hz, map_mul, map_inv, map_mul, map_mul, hact, hact]
      · change x j * x i = S.inl z * (x i * x j)
        rw [hz, inv_mul_cancel_right]
  calc
    _ ≤ (∏ i : ι, Nat.card (A i)) *
        (∏ p : ElementarySwapPosition ι, Nat.card (B p)) :=
      gWith_elementary_extension_chart_le P n α A B hdata
    _ ≤ (∏ _ : ι, Nat.card (Subgroup.center N)) *
        (∏ _ : ElementarySwapPosition ι, Nat.card (Subgroup.center N)) :=
      Nat.mul_le_mul (Finset.prod_le_prod fun i _ => card_conjugation_fibre_le (α i ^ 2))
        (Finset.prod_le_prod fun _ _ => card_conjugation_fibre_le _)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, pow_add]

end Erdos1160

/-- info: 'Erdos1160.gWith_elementary_extension_chart_center_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_elementary_extension_chart_center_le
