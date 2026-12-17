module

public import Erdos1160.CrossSylowAction
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.OrderOneThousandEightInvolutionIncidence
import Erdos1160.FullIndexPrimeSylowFixed

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.SeedFifteen

/-- If a finite p-group action has one fixed point, a commuting map has
one fixed point modulo p. -/
theorem card_fixedPoints_modEq_one_of_commuting_pgroup {P X : Type*} [Group P] [Finite P]
    [Finite X] [MulAction P X] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
    (hfix : Nat.card (fixedPoints P X) = 1) (f : X → X)
    (hcomm : ∀ (g : P) (x : X), f (g • x) = g • f x) :
    Nat.card (Function.fixedPoints f) ≡ 1 [MOD p] := by
  let T := Function.fixedPoints f
  let : MulAction P T :=
    { smul := fun g x => ⟨g • (x : X), by
        have hx : f (x : X) = x := x.property
        change f (g • (x : X)) = g • (x : X)
        rw [hcomm, hx]⟩
      one_smul := fun x => Subtype.ext (one_smul P (x : X))
      mul_smul := fun g h x => Subtype.ext (mul_smul g h (x : X)) }
  obtain ⟨x₀, hx₀⟩ := Nat.card_eq_one_iff_exists.mp hfix
  have hffix (x : fixedPoints P X) : f (x : X) = x := by
    have hfx : f (x : X) ∈ fixedPoints P X := mem_fixedPoints.mpr (fun g => by
      rw [← hcomm, (mem_fixedPoints.mp x.property) g])
    exact congrArg Subtype.val ((hx₀ ⟨f (x : X), hfx⟩).trans (hx₀ x).symm)
  let e : fixedPoints P T ≃ fixedPoints P X :=
    { toFun := fun x => ⟨x.val.val, mem_fixedPoints.mpr (fun g =>
        congrArg Subtype.val ((mem_fixedPoints.mp x.property) g))⟩
      invFun := fun x => ⟨⟨(x : X), hffix x⟩, mem_fixedPoints.mpr (fun g =>
        Subtype.ext ((mem_fixedPoints.mp x.property) g))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm := hP.card_modEq_card_fixedPoints T
  rw [Nat.card_congr e, hfix] at hm
  exact hm

/-- A prime-order element of the Sylow normalizer must have compatible fixed
subgroups in the conjugation action and fixed points in the Sylow action. -/
theorem false_of_prime_normalizer_fixed_action {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p q u r : ℕ} [Fact p.Prime] [Fact q.Prime] (P : Sylow p G) (hP : Nat.card P = u)
    (hcount : Nat.card (Sylow p G) = r) (hr : 1 < r) (hqN : q ∣ Nat.card (normalizer (P : Set G)))
    (hfix : ∀ d ∈ u.divisors, d ≡ u [MOD q] → d = u)
    (hpoints : ∀ f ∈ Finset.range r, f ≡ 1 [MOD p] → ¬f ≡ r [MOD q]) : False := by
  let N := normalizer (P : Set G)
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := N) q hqN
  let U := zpowers z
  have hU : IsPGroup q U := IsPGroup.of_card (n := 1)
    ((Nat.card_zpowers z).trans (hz.trans (pow_one q).symm))
  let φ := P.toSubgroup.normalizerMonoidHom.comp U.subtype
  let : MulDistribMulAction U P := MulDistribMulAction.compHom P φ
  let F := FixedPoints.subgroup U P
  have hd := F.card_subgroup_dvd_card
  have hm : Nat.card F ≡ u [MOD q] := hP ▸ (hU.card_modEq_card_fixedPoints P).symm
  have htop := F.eq_top_of_card_eq ((hfix _ (Nat.mem_divisors.mpr ⟨hP ▸ hd,hP ▸ Nat.card_pos.ne'⟩) hm).trans hP.symm)
  have hc : (z : G) ∈ centralizer (P : Set G) := by
    intro a ha
    have hf : (⟨a,ha⟩ : P) ∈ F := htop ▸ mem_top _
    have he := congrArg Subtype.val (hf (⟨z,mem_zpowers z⟩ : U))
    change (z : G) * a * (z : G)⁻¹ = a at he
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  have hcomm (a : P) (Q : Sylow p G) : (z : G) • (a • Q) = a • ((z : G) • Q) := by
    change (z : G) • ((a : G) • Q) = (a : G) • ((z : G) • Q)
    rw [← mul_smul,← mul_smul,mem_centralizer_iff.mp hc a a.property]
  have hpfix := card_fixedPoints_modEq_one_of_commuting_pgroup P.isPGroup'
    (card_fixedPoints_sylow_self P) ((z : G) • ·) hcomm
  have hzG := (Subgroup.orderOf_coe z).trans hz
  have hq : IsPGroup q (zpowers (z : G)) := IsPGroup.of_card (n := 1)
    ((Nat.card_zpowers _).trans (hzG.trans (pow_one q).symm))
  have hqfix := hq.card_modEq_card_fixedPoints (Sylow p G)
  rw [fixedPoints_zpowers_eq_fixedBy,hcount] at hqfix
  have hzne : (z : G) ≠ 1 := by
    intro he
    rw [he,orderOf_one] at hzG
    exact (Fact.out : q.Prime).ne_one hzG.symm
  have hlt := order1040_simple_fixedBy_sylow_lt (p := p) hzne (hcount ▸ hr)
  exact hpoints _ (Finset.mem_range.mpr (hcount ▸ hlt)) hpfix hqfix.symm

end Erdos1160.SeedFifteen
