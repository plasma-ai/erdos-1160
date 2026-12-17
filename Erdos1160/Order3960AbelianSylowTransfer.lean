module

public import Erdos1160.SimpleAbelianSylowTransfer
public import Mathlib.Algebra.Category.Grp.FiniteGrp
import Erdos1160.BinaryFrattiniOddActions
import Erdos1160.EightAutomorphismOrder

/-!
# Transfer for an abelian Sylow two subgroup at order 3960
-/

@[expose] public section

open Subgroup MulAction
open scoped IsMulCommutative

namespace Erdos1160

/-- At order 3960, an abelian Sylow two subgroup has a nonidentity element
centralized by the normalizer, contradicting simplicity. -/
theorem order3960_false_of_abelian_sylow_two (G : FiniteGrp.{0}) [IsSimpleGroup G]
    [Fact (Nat.Prime 2)] (hG : Nat.card G = 3960) (P : Sylow 2 G) [IsMulCommutative P] : False := by
  classical
  have hP : Nat.card P = 8 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
  have hi : P.index = 495 := by rw [P.toSubgroup.index_eq_card_div, hP, hG]
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  let f := P.toSubgroup.normalizerMonoidHom
  let A := f.range
  let : Finite (MulAut P) := Finite.of_injective (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  have he : Nat.card A = C.relIndex N := by
    rw [show Nat.card A = f.ker.index from (Subgroup.index_ker f).symm]
    change P.toSubgroup.normalizerMonoidHom.ker.index = _
    rw [normalizerMonoidHom_ker]
    rfl
  have hd : Nat.card A ∣ 495 := by
    rw [he, ← hi]
    exact (relIndex_dvd_of_le_left N P.le_centralizer).trans (relIndex_dvd_index_of_le le_normalizer)
  have hAut : Nat.card A ∣ Nat.card (MulAut P) := f.range.card_subgroup_dvd_card
  have hperm : Function.Injective (MulAut.toPerm P) := fun a b h =>
    MulEquiv.ext fun x => congrArg (fun v : Equiv.Perm P => v x) h
  have hfac := Subgroup.card_dvd_of_injective (MulAut.toPerm P) hperm
  rw [Nat.card_perm, hP] at hfac
  have h9 := nine_not_dvd_card_mulAut_order_eight hP
  have h5 := five_not_dvd_card_mulAut_order_eight hP
  have htest : ∀ d ∈ (495 : ℕ).divisors, d ∣ Nat.factorial 8 → ¬ 9 ∣ d → ¬ 5 ∣ d →
      d = 1 ∨ d = 3 := by decide +kernel
  have hcase := htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (hAut.trans hfac)
    (fun h => h9 (h.trans hAut)) (fun h => h5 (h.trans hAut))
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hA : IsPGroup 3 A := by
    rcases hcase with h | h
    · exact IsPGroup.of_card (n := 0) h
    · exact IsPGroup.of_card (n := 1) h
  let F := FixedPoints.subgroup A P
  have hmod := hA.card_modEq_card_fixedPoints P
  change Nat.card P % 3 = Nat.card F % 3 at hmod
  rw [hP] at hmod
  let : Nontrivial F := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu⟩ := exists_ne (1 : F)
  let x : P := u
  have hx : (x : G) ∈ centralizer (N : Set G) := by
    apply mem_centralizer_iff.mpr
    intro y hy
    let z : N := ⟨y, hy⟩
    have hfix : f.rangeRestrict z • x = x := u.property (f.rangeRestrict z)
    have heq : y * (x : G) * y⁻¹ = x := congrArg Subtype.val hfix
    exact (mul_inv_eq_iff_eq_mul.mp heq)
  have hproper : P.toSubgroup ≠ ⊤ := by
    intro ht
    change Nat.card P.toSubgroup = 8 at hP
    rw [ht, card_top, hG] at hP
    contradiction
  have heq := eq_one_of_centralizes_abelian_sylow_normalizer P hproper x.property hx
  exact hu (Subtype.ext (Subtype.ext heq))

end Erdos1160
