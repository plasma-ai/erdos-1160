module

public import Erdos1160.OrderEightPrimeActions
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Subgroup.Actions

/-!
# Prime-order actions on groups of order sixteen

A group of order sixteen admits no subgroup of order twenty-five in its
automorphism group. Indeed, a five-subgroup acting by automorphisms has a
trivial stabilizer at each nonidentity element. The common fixed subgroup
of a stabilizer contains that element and has order congruent to one
modulo five, so Lagrange's theorem forces it to be the whole group.
-/

@[expose] public section

open MulAction SemidirectProduct

namespace Erdos1160

/-- If the only nontrivial subgroup order congruent to the full order modulo
`p` is the full order, a `p`-subgroup of automorphisms has order at most the
group order. In particular it cannot have order divisible by `p ^ 2` when
the group itself has fewer than `p ^ 2` elements. -/
theorem prime_sq_not_dvd_card_mulAut_of_fixed_divisor {p : ℕ} [Fact p.Prime]
    {P : Type*} [Group P] [Finite P] (hP : 1 < Nat.card P) (hbound : Nat.card P < p ^ 2)
    (hcount : ∀ d : ℕ, 1 < d → d ∣ Nat.card P → Nat.card P ≡ d [MOD p] → d = Nat.card P) :
    ¬ p ^ 2 ∣ Nat.card (MulAut P) := by
  let : Finite (MulAut P) := Finite.of_injective
    (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hP
  let S : Sylow p (MulAut P) := Classical.choice inferInstance
  obtain ⟨x, hx⟩ := exists_ne (1 : P)
  let T : Subgroup (MulAut P) := stabilizer (MulAut P) x ⊓ (S : Subgroup (MulAut P))
  have hT : IsPGroup p T := S.isPGroup'.to_le inf_le_right
  let F : Subgroup P :=
    { carrier := fixedPoints T P
      one_mem' := fun t => smul_one t
      mul_mem' := fun {y z} hy hz t => by rw [smul_mul', hy t, hz t]
      inv_mem' := fun {y} hy t => by rw [smul_inv', hy t] }
  have hxF : x ∈ F := fun t => t.property.1
  have hFx : Nontrivial F := ⟨⟨x, hxF⟩, 1, fun h => hx (congrArg Subtype.val h)⟩
  have hF : F = ⊤ := F.eq_top_of_card_eq
    (hcount (Nat.card F) (Finite.one_lt_card_iff_nontrivial.mpr hFx)
      F.card_subgroup_dvd_card (hT.card_modEq_card_fixedPoints P))
  have hfix (s : S) (hs : s • x = x) : s = 1 := by
    let t : T := ⟨s, ⟨hs, s.property⟩⟩
    apply Subtype.ext
    apply MulEquiv.ext
    intro y
    have hy : y ∈ F := hF ▸ Subgroup.mem_top y
    exact hy t
  have hinj : Function.Injective (fun s : S => s • x) := by
    intro s t hst
    have hst' : s • x = t • x := hst
    have hs : (t⁻¹ * s) • x = x := by rw [mul_smul, hst', inv_smul_smul]
    exact (inv_mul_eq_one.mp (hfix (t⁻¹ * s) hs)).symm
  intro hd
  exact (not_le_of_gt hbound)
    ((Nat.le_of_dvd Nat.card_pos (S.pow_dvd_card_of_pow_dvd_card hd)).trans
      (Nat.card_le_card_of_injective _ hinj))

/-- The automorphism group of a group of order sixteen has no second factor of five. -/
theorem twenty_five_not_dvd_card_mulAut_order_sixteen {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 16) : ¬ 25 ∣ Nat.card (MulAut P) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply prime_sq_not_dvd_card_mulAut_of_fixed_divisor (p := 5) (by rw [hP]; decide)
    (by rw [hP]; decide)
  intro d hne hd hm
  rw [hP] at hd hm ⊢
  have hle : d ≤ 16 := Nat.le_of_dvd (by decide) hd
  change 16 % 5 = d % 5 at hm
  rcases (show d = 6 ∨ d = 11 ∨ d = 16 by omega) with rfl | rfl | rfl
  · exact ((by decide : ¬ 6 ∣ 16) hd).elim
  · exact ((by decide : ¬ 11 ∣ 16) hd).elim
  · rfl

/-- At most two semidirect product types arise from actions of a group of
order five on a fixed group of order sixteen. -/
theorem exists_five_action_representatives (P : Type*) [Group P] [Finite P]
    (hP : Nat.card P = 16) :
    ∃ ψ : Multiplicative (ZMod 5) →* MulAut P,
      ∀ φ : Multiplicative (ZMod 5) →* MulAut P, ∃ b : Bool,
        Nonempty (P ⋊[φ] Multiplicative (ZMod 5) ≃*
          P ⋊[if b then ψ else 1] Multiplicative (ZMod 5)) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact exists_prime_action_representatives (p := 5) (by simp)
    (twenty_five_not_dvd_card_mulAut_order_sixteen hP)

end Erdos1160

/-- info: 'Erdos1160.exists_five_action_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_five_action_representatives
