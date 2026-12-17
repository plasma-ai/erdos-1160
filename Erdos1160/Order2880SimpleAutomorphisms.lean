module

public import Erdos1160.Order1440NormalSimpleChart
import all Erdos1160.Order3960RadicalQuotients
import all Erdos1160.Order3300RadicalQuotients
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.Order720NormalNine
import Erdos1160.Order2880Simple

/-! # Automorphisms of a simple group with ten trivially intersecting Sylow threes -/

@[expose] public section

open Equiv Subgroup MulAction
open scoped Pointwise

namespace Erdos1160

/-- An automorphism fixing two Sylow threes is determined by its restriction to the first. -/
theorem card_mulAut_dvd_4320_of_ten_sylow_three {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 3)] (hc : Nat.card (Sylow 3 G) = 10)
    (h9 : ∀ P : Sylow 3 G, Nat.card P = 9)
    (hti : ∀ {P Q : Sylow 3 G} {x : G}, x ≠ 1 → x ∈ P.toSubgroup → x ∈ Q.toSubgroup → P = Q) :
    Nat.card (MulAut G) ∣ 4320 := by
  classical
  let X := Sylow 3 G
  let A := MulAut G
  let : Finite A := Finite.of_injective (fun a : A => (a : G → G)) DFunLike.coe_injective
  let P : X := default
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by rw [hc]; decide)
  obtain ⟨Q, hQP⟩ := exists_ne P
  let H := stabilizer A P
  let K := stabilizer H Q
  have ho : orbit A P = Set.univ := Set.eq_univ_of_forall fun R => by
    obtain ⟨g, hg⟩ := exists_smul_eq G P R
    exact ⟨MulAut.conj g, hg⟩
  have hi : H.index = 10 := by
    change (stabilizer A P).index = 10
    rw [index_stabilizer, ho, Set.ncard_univ, hc]
  have hfix (a : P) : (a : G) • P = P :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer a.property)
  let reach (a : P) : {R : X // R ≠ P} := ⟨(a : G) • Q, fun he => hQP (by
    calc
      Q = (a : G)⁻¹ • ((a : G) • Q) := (inv_smul_smul _ _).symm
      _ = P := by rw [he]; exact hfix a⁻¹)⟩
  have hr : Function.Injective reach := by
    intro a b h
    have he : (a : G) • Q = (b : G) • Q := congrArg Subtype.val h
    have hq : ((a : G)⁻¹ * b) • Q = Q := by rw [mul_smul, ← he, inv_smul_smul]
    have hab : (a : G)⁻¹ * b ∈ P.toSubgroup ⊓ normalizer (Q : Set G) :=
      ⟨P.mul_mem (P.inv_mem a.property) b.property, Sylow.smul_eq_iff_mem_normalizer.mp hq⟩
    rw [P.isPGroup'.inf_normalizer_sylow Q] at hab
    exact Subtype.ext (inv_mul_eq_one.mp (not_not.mp (fun hn => hQP (hti hn hab.1 hab.2).symm)))
  have hsize : Nat.card {R : X // R ≠ P} = 9 := by
    have he := Nat.card_congr (Equiv.optionSubtypeNe P)
    rw [Finite.card_option, hc] at he
    omega
  have hs := ((Nat.bijective_iff_injective_and_card reach).mpr ⟨hr, (h9 P).trans hsize.symm⟩).2
  have ho' : orbit H Q = {R : X | R ≠ P} := by
    ext R
    constructor
    · rintro ⟨a, rfl⟩ he
      have he' : a.val • Q = a.val • P := he.trans (mem_stabilizer_iff.mp a.property).symm
      exact hQP (MulAction.injective a.val he')
    · intro hR
      obtain ⟨a, he⟩ := hs ⟨R,hR⟩
      exact ⟨⟨MulAut.conj (a : G), hfix a⟩, congrArg Subtype.val he⟩
  have hj : K.index = 9 := by
    change (stabilizer H Q).index = 9
    rw [index_stabilizer, ho', ← Nat.card_coe_set_eq]
    exact hsize
  have hstable (s : K) {x : G} (hx : x ∈ P.toSubgroup) : s.val.val x ∈ P.toSubgroup := by
    have he := congrArg (fun R : X => R.toSubgroup) (mem_stabilizer_iff.mp s.val.property)
    change s.val.val • P.toSubgroup = P.toSubgroup at he
    change s.val.val • x ∈ P.toSubgroup
    rw [← he]
    exact Subgroup.smul_mem_pointwise_smul x s.val.val P.toSubgroup hx
  let res : K →* MulAut P :=
    { toFun := fun s =>
        { toFun := fun x => ⟨s.val.val x, hstable s x.property⟩
          invFun := fun x => ⟨(s⁻¹).val.val x, hstable s⁻¹ x.property⟩
          left_inv := fun x => Subtype.ext (s.val.val.symm_apply_apply (x : G))
          right_inv := fun x => Subtype.ext (s.val.val.apply_symm_apply (x : G))
          map_mul' := fun x y => Subtype.ext (map_mul s.val.val (x : G) (y : G)) }
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ψ := MulAction.toPermHom A X
  have hψ : Function.Injective ψ := mulAut_sylow_action_injective
    (injective_sylow_action_of_simple (p := 3) (H := G) (by rw [hc]; decide))
  have hres : Function.Injective res := by
    apply (MonoidHom.ker_eq_bot_iff res).mp
    apply eq_bot_iff.mpr
    intro s hs'
    apply mem_bot.mpr
    apply Subtype.ext
    apply Subtype.ext
    apply hψ
    change ψ (s.val.val) = ψ 1
    rw [map_one]
    apply Equiv.ext
    intro R
    change s.val.val • R = R
    by_cases h : R = P
    · exact h.symm ▸ mem_stabilizer_iff.mp s.val.property
    obtain ⟨a, he⟩ := hs ⟨R,h⟩
    have ha : s.val.val (a : G) = a := congrArg Subtype.val
      (DFunLike.congr_fun (MonoidHom.mem_ker.mp hs') a)
    have hQ : s.val.val • Q = Q := mem_stabilizer_iff.mp s.property
    have hcj : s.val.val * MulAut.conj (a : G) = MulAut.conj (a : G) * s.val.val := by
      apply MulEquiv.ext
      intro y
      change s.val.val ((a : G) * y * (a : G)⁻¹) = (a : G) * s.val.val y * (a : G)⁻¹
      rw [map_mul, map_mul, map_inv, ha]
    have hR : (a : G) • Q = R := congrArg Subtype.val he
    rw [← hR]
    change s.val.val • (MulAut.conj (a : G) • Q) = MulAut.conj (a : G) • Q
    rw [← mul_smul, hcj, mul_smul, hQ]
  have hK : Nat.card K ∣ 48 := (card_dvd_of_injective res hres).trans
    (card_mulAut_prime_square_dvd Nat.prime_three (h9 P))
  have hprod := K.card_mul_index
  rw [hj] at hprod
  have hfull := H.card_mul_index
  rw [hi, ← hprod] at hfull
  rw [← hfull]
  exact mul_dvd_mul (mul_dvd_mul hK (dvd_refl 9)) (dvd_refl 10)

end Erdos1160
