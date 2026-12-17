module

public import Erdos1160.FrattiniCoordinates
public import Erdos1160.FrattiniFixedPointLifts
import Erdos1160.SelfCentralizingOddHall
import Mathlib.Data.Finite.Perm

/-!
# Centrality at rank six and four rotation-fixed elements

A nontrivial conjugation action on the order-four Frattini subgroup
would give an invariant quotient of order two. It would also force the
rotation to fix the Frattini subgroup pointwise.
-/

@[expose] public section

namespace Erdos1160

private theorem exists_mulAut_order_four_perm_fin_three
    {F : Type*} [Group F] [Finite F] (hF : Nat.card F = 4) :
    ∃ ψ : MulAut F →* Equiv.Perm (Fin 3), Function.Injective ψ := by
  classical
  let T := {x : F // x ≠ 1}
  let ρ : MulAut F →* Equiv.Perm T :=
    { toFun := fun e => e.toEquiv.subtypeEquiv fun x => by
        change x ≠ 1 ↔ e x ≠ 1
        exact ((e.injective.ne_iff : e x ≠ e 1 ↔ x ≠ 1).symm.trans
          (by rw [map_one]))
      map_one' := Equiv.ext (fun _ => Subtype.ext rfl)
      map_mul' := fun _ _ => Equiv.ext (fun _ => Subtype.ext rfl) }
  have hρ : Function.Injective ρ := by
    intro e f hef
    apply MulEquiv.ext
    intro x
    by_cases hx : x = 1
    · simp [hx]
    · exact congrArg (fun p : Equiv.Perm T => (p ⟨x, hx⟩).val) hef
  have hT : Nat.card T = 3 := by
    let : Fintype F := Fintype.ofFinite F
    have hcard : Fintype.card F = 4 := Nat.card_eq_fintype_card.symm.trans hF
    change Nat.card {x : F // ¬ x = 1} = 3
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hcard]
    simp
  let e := Finite.equivFinOfCardEq hT
  let ψ := e.permCongrHom.toMonoidHom.comp ρ
  exact ⟨ψ, e.permCongrHom.injective.comp hρ⟩

local instance : Fintype (Equiv.Perm (Fin 3)) := fintypePerm

private theorem cube_one_eq_one_of_commute_with_involution_fin_three :
    ∀ x y : Equiv.Perm (Fin 3), x ^ 3 = 1 → y ^ 2 = 1 → y ≠ 1 → x * y = y * x → x = 1 := by
  decide +kernel

private theorem cube_one_eq_one_of_commute_with_involution_order_four
    {F : Type*} [Group F] (ψ : MulAut F →* Equiv.Perm (Fin 3)) (hψ : Function.Injective ψ)
    (u b : MulAut F) (hu : u ^ 3 = 1) (hb : b ^ 2 = 1) (hbne : b ≠ 1)
    (hc : Commute u b) : u = 1 := by
  have hu' : ψ u ^ 3 = 1 := by rw [← map_pow, hu, map_one]
  have hb' : ψ b ^ 2 = 1 := by rw [← map_pow, hb, map_one]
  have hbn' : ψ b ≠ 1 := fun h => hbne (hψ (h.trans (map_one ψ).symm))
  have hc' : ψ u * ψ b = ψ b * ψ u := by
    rw [← map_mul, ← map_mul, hc.eq]
  exact hψ ((cube_one_eq_one_of_commute_with_involution_fin_three (ψ u) (ψ b)
    hu' hb' hbn' hc').trans (map_one ψ).symm)

/-- An order-256 group of rank six with an order-three automorphism fixing
exactly four elements has central Frattini subgroup. -/
theorem order256_rank_six_frattini_central_of_four_fixed
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (hr : Group.rank N = 6)
    (a : MulAut N) (ha : orderOf a = 3) (hfix : Nat.card {x : N // a x = x} = 4) :
    frattini N ≤ Subgroup.center N := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := frattini N
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hF : Nat.card F = 4 := by
    have hc := F.card_eq_card_quotient_mul_card_subgroup
    rw [hN, card_frattini_quotient_two_pow_rank hp, hr] at hc
    omega
  let f := MulAut.conjNormal (H := F)
  let : Finite (MulAut F) :=
    Finite.of_injective (fun e : MulAut F => (e : F → F)) DFunLike.coe_injective
  obtain ⟨ψ, hψ⟩ := exists_mulAut_order_four_perm_fin_three hF
  have hdiv6 : Nat.card (MulAut F) ∣ 6 := by
    have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; decide
    exact hcard ▸ Subgroup.card_dvd_of_injective ψ hψ
  have hdiv2 : Nat.card f.range ∣ 2 := by
    have hgcd : Nat.gcd 256 6 = 2 := by decide
    have hdivN : Nat.card f.range ∣ 256 := hN ▸ Subgroup.card_range_dvd f
    rw [← hgcd]
    exact Nat.dvd_gcd hdivN (f.range.card_subgroup_dvd_card.trans hdiv6)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdiv2 with h | h
  · let : Subsingleton f.range := Finite.card_le_one_iff_subsingleton.mp h.le
    have hker (g : N) : g ∈ f.ker := MonoidHom.mem_ker.mpr
      (congrArg Subtype.val (Subsingleton.elim (⟨f g, ⟨g, rfl⟩⟩ : f.range) 1))
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro g
    have hg := hker g
    rw [conjNormal_ker_eq_centralizer] at hg
    exact (Subgroup.mem_centralizer_iff.mp hg x hx).symm
  · exfalso
    let A := (a.subgroupMap F).trans (MulEquiv.subgroupCongr
      (Subgroup.characteristic_iff_map_eq.mp (inferInstance : F.Characteristic) a))
    have ha3 : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
    have hA3 : A ^ 3 = 1 := by
      apply MulEquiv.ext
      intro z
      apply Subtype.ext
      change a (a (a (z : N))) = z
      rw [show a ^ 3 = a * (a * a) by rw [pow_succ', pow_two]] at ha3
      exact DFunLike.congr_fun ha3 (z : N)
    have hcompat (g : N) : A * f g = f (a g) * A := by
      apply MulEquiv.ext
      intro z
      apply Subtype.ext
      change a (g * (z : N) * g⁻¹) = a g * a (z : N) * (a g)⁻¹
      simp only [map_mul, map_inv]
    obtain ⟨b, hb, huniq⟩ := (Nat.card_eq_two_iff' (1 : f.range)).mp h
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp b.property
    have hbn : b.val ≠ 1 := fun he => hb (Subtype.ext he)
    have hgbn : f (a g) ≠ 1 := by
      intro he
      have he' : A * f g = A * 1 := by simpa only [he, one_mul, mul_one] using hcompat g
      exact hbn (hg.symm.trans (mul_left_cancel he'))
    have hb' : (⟨f (a g), ⟨a g, rfl⟩⟩ : f.range) = b :=
      huniq _ fun he => hgbn (congrArg Subtype.val he)
    have hAb : Commute A b.val := by
      change A * b.val = b.val * A
      rw [← hg, hcompat]
      exact congrArg (fun x : f.range => x.val * A) hb' |>.trans (congrArg (· * A) hg.symm)
    have hb2 : b.val ^ 2 = 1 := by
      have hb2 := pow_card_eq_one' (x := b)
      rw [h] at hb2
      exact congrArg Subtype.val hb2
    have hA := cube_one_eq_one_of_commute_with_involution_order_four ψ hψ A b.val hA3 hb2 hbn hAb
    have hinv (y : N) : f (a y) = f y := by
      have he := hcompat y
      simpa only [hA, one_mul, mul_one] using he.symm
    let Fix := a.toMonoidHom.eqLocus (MonoidHom.id N)
    have hFF : F ≤ Fix := by
      intro x hx
      exact congrArg Subtype.val (DFunLike.congr_fun hA (⟨x, hx⟩ : F))
    have hEq : F = Fix := Subgroup.eq_of_le_of_card_ge hFF (hF.trans hfix.symm).ge
    let : IsMulCommutative F := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hF
    have hFk : F ≤ f.ker := by
      rw [conjNormal_ker_eq_centralizer]
      exact Subgroup.le_centralizer F
    let q := QuotientGroup.mk' F
    let u := frattiniQuotientMulAut N a
    let φ := QuotientGroup.lift F f hFk
    obtain ⟨e⟩ := frattini_binary_coordinates hp
    have hcomm (x y : N ⧸ F) : x * y = y * x := by
      apply e.injective
      rw [map_mul, map_mul, mul_comm]
    have hφ (x : N ⧸ F) : φ (u x) = φ x := by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective F x
      exact hinv y
    let t := q g * u (q g) * u (u (q g))
    have ht : u t = t := by
      have hcube : u (u (u (q g))) = q g := by
        have he : u ^ 3 = 1 := by rw [← map_pow, ha3, map_one]
        rw [show u ^ 3 = u * (u * u) by rw [pow_succ', pow_two]] at he
        exact DFunLike.congr_fun he (q g)
      change u (q g * u (q g) * u (u (q g))) = _
      rw [map_mul, map_mul, hcube]
      dsimp only [t]
      rw [mul_assoc (q g)]
      exact hcomm _ _
    have hφt : φ t = b.val := by
      dsimp only [t]
      rw [map_mul, map_mul, hφ, hφ, hφ]
      change f g * f g * f g = b.val
      rw [hg, ← pow_two, hb2, one_mul]
    obtain ⟨y, hy, hay⟩ := exists_frattini_fixed_lift hp a ha t ht
    have hyF : y ∈ F := hEq.symm ▸ (show y ∈ Fix from hay)
    have hty : t = 1 := hy.symm.trans ((QuotientGroup.eq_one_iff y).mpr hyF)
    exact hbn (hφt.symm.trans (by rw [hty, map_one]))

end Erdos1160

/-- info: 'Erdos1160.order256_rank_six_frattini_central_of_four_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_six_frattini_central_of_four_fixed
