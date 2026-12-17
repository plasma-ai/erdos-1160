module

public import Erdos1160.SylowCore
import Mathlib.Algebra.Group.Subgroup.Actions

/-!
# Order-eleven automorphisms of groups of order thirty-six

An action of order eleven fixes a Sylow two subgroup, whose four elements
then stay fixed individually. The fixed subgroup has order dividing
thirty-six and congruent to thirty-six modulo eleven. It must be the
whole group.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160

/-- The automorphism group of a group of order thirty-six has order prime to eleven. -/
theorem eleven_not_dvd_card_mulAut_order_thirty_six {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 36) : ¬ 11 ∣ Nat.card (MulAut N) := by
  intro hd
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := MulAut N) 11 hd
  let P := Subgroup.zpowers a
  have hP : IsPGroup 11 P := by
    apply IsPGroup.of_card (n := 1)
    rw [Nat.card_zpowers, ha, pow_one]
  let R : Sylow 2 N := Classical.choice inferInstance
  have hR : R.index = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 2) hN (by decide)).2
  have hnot : ¬ 11 ∣ Nat.card (Sylow 2 N) := by
    intro h
    exact (by decide : ¬ 11 ∣ 9) (h.trans (hR ▸ R.card_dvd_index))
  obtain ⟨Q, hQ⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card (Sylow 2 N) hnot
  have hQcard : Nat.card Q = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 9) hN (by decide)).1
  have hmem (b : P) (x : Q) : b • (x : N) ∈ (Q : Subgroup N) := by
    have hs : b • (Q : Subgroup N) = (Q : Subgroup N) :=
      congrArg Sylow.toSubgroup (hQ b)
    rw [← hs]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ x.property
  let : SMul P Q := ⟨fun b x => ⟨b • (x : N), hmem b x⟩⟩
  let : MulDistribMulAction P Q :=
    Subtype.coe_injective.mulDistribMulAction (Q : Subgroup N).subtype (fun _ _ => rfl)
  let B := FixedPoints.subgroup P Q
  have hBle : Nat.card B ≤ Nat.card Q := Nat.card_le_card_of_injective B.subtype Subtype.val_injective
  have hBmod := hP.card_modEq_card_fixedPoints Q
  change Nat.card Q % 11 = Nat.card B % 11 at hBmod
  have hB : B = ⊤ := B.eq_top_of_card_eq (by omega)
  let F := FixedPoints.subgroup P N
  have hQF : (Q : Subgroup N) ≤ F := by
    intro x hx
    have hxB : (⟨x, hx⟩ : Q) ∈ B := by rw [hB]; exact Subgroup.mem_top _
    intro b
    exact congrArg (fun y : Q => (y : N)) (hxB b)
  have hFlo : 4 ≤ Nat.card F := hQcard ▸
    Nat.card_le_card_of_injective (Subgroup.inclusion hQF) (Subgroup.inclusion_injective hQF)
  have hFdiv : Nat.card F ∣ 36 := hN ▸ F.card_subgroup_dvd_card
  have hFhi := Nat.le_of_dvd (by decide : 0 < 36) hFdiv
  have hFmod := hP.card_modEq_card_fixedPoints N
  change Nat.card N % 11 = Nat.card F % 11 at hFmod
  have hn14 : Nat.card F ≠ 14 := fun h => (by decide : ¬ 14 ∣ 36) (h ▸ hFdiv)
  have hn25 : Nat.card F ≠ 25 := fun h => (by decide : ¬ 25 ∣ 36) (h ▸ hFdiv)
  have hF : F = ⊤ := F.eq_top_of_card_eq (by omega)
  have ha' : a = 1 := by
    apply MulEquiv.ext
    intro x
    have hxF : x ∈ F := by rw [hF]; exact Subgroup.mem_top x
    exact hxF ⟨a, Subgroup.mem_zpowers a⟩
  exact (by decide : 1 ≠ 11) ((orderOf_eq_one_iff.mpr ha').symm.trans ha)

/--
info: 'Erdos1160.eleven_not_dvd_card_mulAut_order_thirty_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eleven_not_dvd_card_mulAut_order_thirty_six

end Erdos1160
