module

public import Mathlib.GroupTheory.SemidirectProduct
public import Erdos1160.TernaryPlaneCore
import Erdos1160.OrderFourHundredThirtyTwoNormalNine
import Erdos1160.TernaryCoreNoNormalThree
import Erdos1160.PrimeSquareAutOrder
import all Erdos1160.TernaryPlaneOrderTwoHundredSixteen

@[expose] public section

namespace Erdos1160

abbrev Order27648Plane := Multiplicative (ZMod 3 × ZMod 3)

abbrev Order27648Affine := Order27648Plane ⋊[MonoidHom.id (MulAut Order27648Plane)] MulAut Order27648Plane

theorem order27648_affine_card : Nat.card Order27648Affine = 432 := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, card_mulAut_elementary_plane,
    Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  decide

/-- The binary-core-free quotient of order 432 with nonnormal Sylow three is the full affine plane group. -/
theorem order27648_affine_quotient {Q : Type} [Group Q] [Finite Q] [Group.IsSolvable Q]
    (S : Sylow 3 Q) (hQ : Nat.card Q = 432)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥)
    (hn : ¬ S.toSubgroup.Normal) : Nonempty (Q ≃* Order27648Affine) := by
  obtain ⟨hR, ⟨v⟩, hc, hquot, _⟩ := ternary_plane_core_of_solvable_odd_twenty_seven_of_nonnormal_sylow_three
    (u := 4) S hQ hcore hn
  let R := S.normalCore
  have h48 : 24 ≤ Nat.card (Q ⧸ R) := hquot ▸ (by decide : 24 ≤ 2 ^ 4 * 3)
  have hno := not_card_three_of_normal_of_selfCentralizing_ternary_sylow_core S hR hc h48
  obtain ⟨_, H, hH, φ, ⟨e⟩⟩ := order_four_hundred_thirty_two_split_of_normal_nine hQ R hR
    (fun ⟨N, hN, h⟩ => hno N hN h)
  let π := (SemidirectProduct.rightHom (φ := φ)).comp e.toMonoidHom
  have hπ : Nat.card π.ker = 9 := (card_semidirect_right_kernel e).trans hR
  have hle : π.ker ≤ R := Subgroup.normal_le_normalCore.mpr
    ((IsPGroup.of_card (p := 3) (n := 2) hπ).le_sylow_of_normal S)
  have hK : π.ker = R := Subgroup.eq_of_le_of_card_ge hle (hR.trans hπ.symm).le
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    let y := e.symm (SemidirectProduct.inr (φ := φ) x)
    have hy : y ∈ Subgroup.centralizer (R : Set Q) := by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      have hz' : (e z).right = 1 := MonoidHom.mem_ker.mp (hK.symm ▸ hz)
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply]
      apply SemidirectProduct.ext <;> simp [hz', hx]
    have hyR : y ∈ π.ker := by
      rw [hK]
      exact hc.le hy
    have h1 := MonoidHom.mem_ker.mp hyR
    simpa [π,y] using h1
  let f : R ≃* Order27648Plane := v.trans
    (LinearEquiv.finTwoArrow (ZMod 3) (ZMod 3)).toAddEquiv.toMultiplicative
  let ψ := (MulAut.congr f).toMonoidHom.comp φ
  have hψinj : Function.Injective ψ := (MulAut.congr f).injective.comp hinj
  have hψcard : Nat.card H = Nat.card (MulAut Order27648Plane) := by
    rw [hH, card_mulAut_elementary_plane]
    decide
  let u : H ≃* MulAut Order27648Plane :=
    MulEquiv.ofBijective ψ ((Nat.bijective_iff_injective_and_card ψ).mpr ⟨hψinj, hψcard⟩)
  refine ⟨e.trans (SemidirectProduct.congr f u ?_)⟩
  intro x
  apply MulEquiv.ext
  intro z
  change f (φ x z) = f (φ x (f.symm (f z)))
  rw [f.symm_apply_apply]

end Erdos1160
