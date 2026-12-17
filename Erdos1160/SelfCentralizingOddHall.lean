module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Self-centralizing normal subgroups at odd part nine or fifteen
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G]

/-- Conjugation on a normal subgroup has its centralizer as kernel. -/
theorem conjNormal_ker_eq_centralizer (H : Subgroup G) [H.Normal] :
    (MulAut.conjNormal (H := H)).ker = Subgroup.centralizer (H : Set G) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
  constructor
  · intro hg x hx
    have h := congrArg (fun f : MulAut H => (f ⟨x, hx⟩ : G)) hg
    change g * x * g⁻¹ = x at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  · intro hg
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change g * (x : G) * g⁻¹ = x
    exact mul_inv_eq_iff_eq_mul.mpr (hg x x.property).symm

/-- Conjugation induces a faithful action of the quotient by a self-centralizing
normal subgroup on that subgroup. -/
theorem exists_quotient_injective_mulAut_of_selfCentralizing (H : Subgroup G) [H.Normal]
    (hcentral : Subgroup.centralizer (H : Set G) = H) :
    ∃ f : G ⧸ H →* MulAut H, Function.Injective f := by
  let f : G →* MulAut H := MulAut.conjNormal
  have hker : f.ker = H := (conjNormal_ker_eq_centralizer H).trans hcentral
  exact ⟨QuotientGroup.lift H f hker.ge,
    (QuotientGroup.injective_lift_iff H f hker.ge).mpr hker.symm⟩

/-- The quotient by a self-centralizing normal subgroup has order dividing
the order of its automorphism group. -/
theorem card_quotient_dvd_card_mulAut_of_selfCentralizing (H : Subgroup G) [H.Normal]
    (hcentral : Subgroup.centralizer (H : Set G) = H) :
    Nat.card (G ⧸ H) ∣ Nat.card (MulAut H) := by
  obtain ⟨f, hf⟩ := exists_quotient_injective_mulAut_of_selfCentralizing H hcentral
  exact Subgroup.card_dvd_of_injective f hf

private theorem small_odd_divisor {k q : ℕ} (hq : q = 9 ∨ q = 15) (hk : k ∣ q) :
    k = q ∨ k = 1 ∨ k = 3 ∨ k = 5 := by
  rcases hq with rfl | rfl
  · have hle : k ≤ 9 := Nat.le_of_dvd (by decide) hk
    interval_cases k <;> first | decide | norm_num at hk
  · have hle : k ≤ 15 := Nat.le_of_dvd (by decide) hk
    interval_cases k <;> first | decide | norm_num at hk

/-- A self-centralizing normal odd subgroup at odd part nine or fifteen
contains the whole odd part of the ambient group. -/
theorem card_eq_oddCofactor_of_selfCentralizing [Finite G] (H : Subgroup G) [H.Normal]
    {a q : ℕ} (hq : q = 9 ∨ q = 15) (hG : Nat.card G = 2 ^ a * q)
    (hodd : Odd (Nat.card H)) (hcentral : Subgroup.centralizer (H : Set G) = H) :
    Nat.card H = q := by
  have hcopTwo : (Nat.card H).Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h))).symm
  have hdiv : Nat.card H ∣ q :=
    (hcopTwo.pow_right a).dvd_of_dvd_mul_left (hG ▸ H.card_subgroup_dvd_card)
  have hquot := card_quotient_dvd_card_mulAut_of_selfCentralizing H hcentral
  have hAut : q ∣ Nat.card (MulAut H) * Nat.card H := by
    calc
      q ∣ 2 ^ a * q := dvd_mul_left _ _
      _ = Nat.card (G ⧸ H) * Nat.card H := by
        rw [← hG, H.card_eq_card_quotient_mul_card_subgroup]
      _ ∣ _ := mul_dvd_mul_right hquot _
  rcases small_odd_divisor hq hdiv with h | h | h | h
  · exact h
  · let : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h).1
    let : Subsingleton (MulAut H) := ⟨fun f g => MulEquiv.ext fun _ => Subsingleton.elim _ _⟩
    have hc : Nat.card (MulAut H) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
    rw [hc, h] at hAut
    rcases hq with rfl | rfl <;> norm_num at hAut
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let : IsCyclic H := isCyclic_of_prime_card h
    rw [IsCyclic.card_mulAut, h] at hAut
    have hc : Nat.totient 3 = 2 := by rw [Nat.totient_prime (by decide : Nat.Prime 3)]
    rw [hc] at hAut
    rcases hq with rfl | rfl <;> norm_num at hAut
  · let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let : IsCyclic H := isCyclic_of_prime_card h
    rw [IsCyclic.card_mulAut, h] at hAut
    have hc : Nat.totient 5 = 4 := by rw [Nat.totient_prime (by decide : Nat.Prime 5)]
    rw [hc] at hAut
    rcases hq with rfl | rfl <;> norm_num at hAut

end Erdos1160

/-- info: 'Erdos1160.card_eq_oddCofactor_of_selfCentralizing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_eq_oddCofactor_of_selfCentralizing
