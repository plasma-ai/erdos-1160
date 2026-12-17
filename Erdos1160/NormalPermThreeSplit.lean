module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin

/-!
# Normal subgroups isomorphic to the symmetric group on three letters

Conjugation identifies this symmetric group with its automorphism group.
A normal copy therefore admits a retraction, which gives a direct product
with the quotient.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev SymThree := Equiv.Perm (Fin 3)

private def firstSwap : SymThree := Equiv.swap 0 1
private def secondSwap : SymThree := Equiv.swap 1 2

private theorem perm_three_words : ∀ x : SymThree,
    x = 1 ∨ x = firstSwap ∨ x = secondSwap ∨ x = firstSwap * secondSwap ∨
      x = secondSwap * firstSwap ∨ x = (firstSwap * secondSwap) * firstSwap := by
  decide +kernel

private theorem perm_three_mulAut_ext {f g : MulAut SymThree}
    (hfirst : f firstSwap = g firstSwap) (hsecond : f secondSwap = g secondSwap) : f = g := by
  apply MulEquiv.ext
  intro x
  rcases perm_three_words x with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [map_one, map_mul, hfirst, hsecond]

private theorem perm_three_conj_injective : ∀ x y : SymThree,
    x * firstSwap * x⁻¹ = y * firstSwap * y⁻¹ →
      x * secondSwap * x⁻¹ = y * secondSwap * y⁻¹ → x = y := by
  decide +kernel

private def permThreeWords : List SymThree :=
  [1, firstSwap, secondSwap, firstSwap * secondSwap, secondSwap * firstSwap,
    (firstSwap * secondSwap) * firstSwap]

private theorem perm_three_conj_swap_pair_certificate : ∀ x y : SymThree,
    (x * x = 1 ∧ y * y = 1 ∧ x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y) →
      permThreeWords.any (fun z => decide (z * firstSwap * z⁻¹ = x ∧ z * secondSwap * z⁻¹ = y)) = true := by
  decide +kernel

private theorem perm_three_conj_bijective : Function.Bijective (MulAut.conj : SymThree →* MulAut SymThree) := by
  constructor
  · intro x y h
    exact perm_three_conj_injective x y (DFunLike.congr_fun h firstSwap)
      (DFunLike.congr_fun h secondSwap)
  · intro f
    have hfirst : f firstSwap * f firstSwap = 1 := by
      rw [← map_mul, show firstSwap * firstSwap = 1 by decide +kernel, map_one]
    have hsecond : f secondSwap * f secondSwap = 1 := by
      rw [← map_mul, show secondSwap * secondSwap = 1 by decide +kernel, map_one]
    have hcert := perm_three_conj_swap_pair_certificate (f firstSwap) (f secondSwap)
      ⟨hfirst, hsecond,
        (fun h => (by decide +kernel : firstSwap ≠ 1) (f.map_eq_one_iff.mp h)),
        (fun h => (by decide +kernel : secondSwap ≠ 1) (f.map_eq_one_iff.mp h)),
        (fun h => (by decide +kernel : firstSwap ≠ secondSwap) (f.injective h))⟩
    obtain ⟨x, -, hx⟩ := List.any_eq_true.mp hcert
    obtain ⟨hx, hy⟩ := of_decide_eq_true hx
    exact ⟨x, perm_three_mulAut_ext hx hy⟩

private theorem conj_bijective_of_perm_three {K : Type*} [Group K]
    (e : K ≃* SymThree) : Function.Bijective (MulAut.conj : K →* MulAut K) := by
  have hconj (x : K) : MulAut.congr e (MulAut.conj x) = MulAut.conj (e x) := by
    apply MulEquiv.ext
    intro y
    change e (x * e.symm y * x⁻¹) = e x * y * (e x)⁻¹
    rw [map_mul, map_mul, map_inv, e.apply_symm_apply]
  constructor
  · intro x y h
    apply e.injective
    apply perm_three_conj_bijective.1
    rw [← hconj, ← hconj, h]
  · intro f
    obtain ⟨x, hx⟩ := perm_three_conj_bijective.2 (MulAut.congr e f)
    refine ⟨e.symm x, (MulAut.congr e).injective ?_⟩
    rw [hconj, e.apply_symm_apply, hx]

/-- A normal subgroup whose inner conjugation map is bijective splits off as a direct factor. -/
theorem exists_mulEquiv_prod_quotient_of_conj_bijective {G : Type*} [Group G]
    (K : Subgroup G) [K.Normal] (hK : Function.Bijective (MulAut.conj : K →* MulAut K)) :
    Nonempty (G ≃* K × (G ⧸ K)) := by
  let e : K ≃* MulAut K := MulEquiv.ofBijective MulAut.conj hK
  let r : G →* K := e.symm.toMonoidHom.comp MulAut.conjNormal
  have hr (k : K) : r (k : G) = k := by
    change e.symm (MulAut.conjNormal (k : G)) = k
    rw [MulAut.conjNormal_val]
    exact e.symm_apply_apply k
  let q := QuotientGroup.mk' K
  refine ⟨MulEquiv.ofBijective (r.prod q) ⟨?_, ?_⟩⟩
  · intro x y h
    have hxy : r x = r y := congrArg Prod.fst h
    have hqxy : q x = q y := congrArg Prod.snd h
    have hqdiv : q (x / y) = 1 := by rw [map_div, hqxy, div_self']
    let k : K := ⟨x / y, (QuotientGroup.eq_one_iff _).mp hqdiv⟩
    have hk : k = 1 := by
      rw [← hr k]
      change r (x / y) = 1
      rw [map_div, hxy, div_self']
    exact div_eq_one.mp (congrArg Subtype.val hk)
  · rintro ⟨k, c⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K c
    let d : K := k / r x
    refine ⟨(d : G) * x, Prod.ext ?_ ?_⟩
    · change r ((d : G) * x) = k
      rw [map_mul, hr]
      exact div_mul_cancel _ _
    · change q ((d : G) * x) = q x
      have hd : q (d : G) = 1 := (QuotientGroup.eq_one_iff _).mpr d.property
      rw [map_mul, hd, one_mul]

/-- A normal subgroup isomorphic to the symmetric group on three letters splits off. -/
theorem exists_mulEquiv_prod_quotient_of_normal_perm_three {G : Type*} [Group G]
    (K : Subgroup G) [K.Normal] (hK : Nonempty (K ≃* Equiv.Perm (Fin 3))) :
    Nonempty (G ≃* K × (G ⧸ K)) := by
  obtain ⟨e⟩ := hK
  exact exists_mulEquiv_prod_quotient_of_conj_bijective K (conj_bijective_of_perm_three e)

/-- info: 'Erdos1160.exists_mulEquiv_prod_quotient_of_normal_perm_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_mulEquiv_prod_quotient_of_normal_perm_three

end Erdos1160
