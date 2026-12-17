module

public import Erdos1160.FixedFreeDihedralActions
public import Erdos1160.FrattiniCoordinates
public import Erdos1160.FrattiniFixedPointLifts

/-!
# Frattini quotient marks for a fixed-free dihedral action in rank four
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- The binary plane in multiplicative coordinates. -/
abbrev DihedralBinaryPlane := Multiplicative (Fin 2 → ZMod 2)

/-- The two coordinate markers of the binary plane. -/
def dihedralBinarySeed (i : Fin 2) : DihedralBinaryPlane :=
  Multiplicative.ofAdd (Pi.single i 1)

/-- The two seeds and their rotated images in their ordered quotient marks. -/
def rankFourDihedralQuotientGenerator : Fin 4 → DihedralBinaryPlane × DihedralBinaryPlane :=
  ![(dihedralBinarySeed 0, 1), (1, dihedralBinarySeed 0),
      (dihedralBinarySeed 1, 1), (1, dihedralBinarySeed 1)]

private theorem closure_dihedralBinarySeed :
    closure (Set.range dihedralBinarySeed) = ⊤ := by
  classical
  apply top_unique
  intro y _
  have he : y = ∏ i : Fin 2, Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd y i)) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he]
  refine Subgroup.prod_mem _ fun i _ => ?_
  have hcase : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  exact (hcase (Multiplicative.toAdd y i)).elim
    (fun h => by simp [h, Pi.single_zero])
    (fun h => by simpa [h, dihedralBinarySeed] using (subset_closure (Set.mem_range_self i) :
      dihedralBinarySeed i ∈ closure (Set.range dihedralBinarySeed)))

/-- The four marks generate the Frattini quotient. -/
theorem closure_rankFourDihedralQuotientGenerator :
    closure (Set.range rankFourDihedralQuotientGenerator) = ⊤ := by
  let H := closure (Set.range rankFourDihedralQuotientGenerator)
  let f := MonoidHom.inl DihedralBinaryPlane DihedralBinaryPlane
  let g := MonoidHom.inr DihedralBinaryPlane DihedralBinaryPlane
  have hf : (closure (Set.range dihedralBinarySeed)).map f ≤ H := by
    rw [map_le_iff_le_comap, closure_le]
    rintro _ ⟨i, rfl⟩
    apply subset_closure
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  have hg : (closure (Set.range dihedralBinarySeed)).map g ≤ H := by
    rw [map_le_iff_le_comap, closure_le]
    rintro _ ⟨i, rfl⟩
    apply subset_closure
    fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
  rw [closure_dihedralBinarySeed] at hf hg
  apply top_unique
  rintro ⟨a, b⟩ _
  have hab : f a * g b ∈ H :=
    H.mul_mem (hf (mem_map_of_mem f (mem_top a))) (hg (mem_map_of_mem g (mem_top b)))
  change (a * 1, 1 * b) ∈ H at hab
  simpa only [mul_one, one_mul] using hab

/-- Mark a fixed-free dihedral action using two reflection-fixed quotient
seeds and their two rotated images. -/
theorem exists_rank_four_dihedral_frattini_marks {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (hr : Group.rank G = 4)
    (ψ : DihedralGroup 3 →* MulAut G)
    (hf : ∀ g : G, ψ (.r 1) g = g → g = 1) :
    ∃ (e : (G ⧸ frattini G) ≃* DihedralBinaryPlane × DihedralBinaryPlane) (x : Fin 2 → G),
      (∀ i, e (QuotientGroup.mk' (frattini G) (x i)) = (dihedralBinarySeed i, 1)) ∧
      (∀ i, e (QuotientGroup.mk' (frattini G) (ψ (.r 1) (x i))) =
        (1, dihedralBinarySeed i)) ∧
      (∀ i, QuotientGroup.mk' (frattini G) (ψ (.sr 0) (x i)) =
        QuotientGroup.mk' (frattini G) (x i)) := by
  classical
  let A := Multiplicative (Fin (Group.rank G) → ZMod 2)
  let a : MulAut G := ψ (.r 1)
  let η := (frattiniQuotientMulAut G).comp ψ
  have hQ : Nat.card (G ⧸ frattini G) = 16 := by
    rw [card_frattini_quotient_two_pow_rank hp, hr]
    decide
  have hsize : 16 ≤ Nat.card G :=
    Nat.le_of_dvd Nat.card_pos (hQ ▸ (frattini G).card_quotient_dvd_card)
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    ((show 1 < 16 by decide).trans_le hsize)
  have ha : orderOf a = 3 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply orderOf_eq_prime
    · change ψ (.r 1) ^ 3 = 1
      rw [← map_pow, show (DihedralGroup.r (1 : ZMod 3)) ^ 3 = 1 by decide, map_one]
    · intro he
      obtain ⟨u, hu⟩ := exists_ne (1 : G)
      exact hu (hf u (show a u = u from by rw [he]; rfl))
  have hη (z : G ⧸ frattini G) (hz : η (.r 1) z = z) : z = 1 := by
    obtain ⟨u, hu, hfix⟩ := exists_frattini_fixed_lift hp a ha z hz
    rw [hf u hfix, map_one] at hu
    exact hu.symm
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let φ : DihedralGroup 3 →* MulAut A := (MulAut.congr v).toMonoidHom.comp η
  have hφ (q : DihedralGroup 3) (z : G ⧸ frattini G) : φ q (v z) = v (η q z) := by
    change v (η q (v.symm (v z))) = _
    rw [v.symm_apply_apply]
  have hfree (z : A) (hz : φ (.r 1) z = z) : z = 1 := by
    obtain ⟨w, rfl⟩ := v.surjective z
    rw [hφ] at hz
    rw [hη w (v.injective hz), map_one]
  let F := involutionFixedSubgroup (φ (.sr 0))
  let c : F × F ≃* A := fixedFreeDihedralCoordinates φ hfree
  have hA : Nat.card A = 16 := (Nat.card_congr v.toEquiv).symm.trans hQ
  have hF : Nat.card F = 4 := card_reflection_fixed_of_order_sixteen hA φ hfree
  have hsq (z : F) : z ^ 2 = 1 := by
    apply Subtype.ext
    change (z.val : A) ^ 2 = 1
    apply Multiplicative.toAdd.injective
    ext i
    change 2 • z.val.toAdd i = 0
    rw [two_nsmul]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨d, ⟨w⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hsq
  have hd : d = 2 := by
    apply Nat.pow_right_injective (by decide : 1 < 2)
    calc
      2 ^ d = Nat.card (Fin d → ZMod 2) := by rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
      _ = Nat.card F := (Nat.card_congr (w.toEquiv.trans Multiplicative.toAdd)).symm
      _ = 2 ^ 2 := hF
  subst d
  let e := v.trans (c.symm.trans (w.prodCongr w))
  let z (i : Fin 2) : F := w.symm (dihedralBinarySeed i)
  let p := QuotientGroup.mk' (frattini G)
  obtain ⟨x, hx⟩ : ∃ x : Fin 2 → G, ∀ i, p (x i) = v.symm (z i : A) := by
    choose x hx using fun i : Fin 2 => QuotientGroup.mk'_surjective (frattini G) (v.symm (z i : A))
    exact ⟨x, hx⟩
  have hmark (i : Fin 2) : v (p (x i)) = z i := by
    rw [hx, v.apply_symm_apply]
  have hcoord (u : F × F) : e (v.symm (c u)) = (w u.1, w u.2) := by
    change (w.prodCongr w) (c.symm (v (v.symm (c u)))) = _
    rw [v.apply_symm_apply, c.symm_apply_apply]
    rfl
  have hc₁ (i : Fin 2) : c (z i, 1) = z i := by
    rw [fixedFreeDihedralCoordinates_apply, Subgroup.coe_one, map_one, mul_one]
  have hc₂ (i : Fin 2) : c (1, z i) = φ (.r 1) (z i) := by
    rw [fixedFreeDihedralCoordinates_apply, Subgroup.coe_one, one_mul]
  refine ⟨e, x, ?_, ?_, ?_⟩
  · intro i
    rw [hx, ← hc₁, hcoord, map_one, w.apply_symm_apply]
  · intro i
    have hm : v (p (ψ (.r 1) (x i))) = c (1, z i) := by
      change v (η (.r 1) (p (x i))) = _
      rw [← hφ, hmark, hc₂]
    rw [← v.symm_apply_apply (p (ψ (.r 1) (x i))), hm, hcoord, map_one, w.apply_symm_apply]
  · intro i
    apply v.injective
    change v (η (.sr 0) (p (x i))) = _
    rw [← hφ, hmark]
    exact (z i).property

end Erdos1160

/-- info: 'Erdos1160.exists_rank_four_dihedral_frattini_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_rank_four_dihedral_frattini_marks
