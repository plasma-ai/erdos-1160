module

public import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.SubMulAction

@[expose] public section

namespace Erdos1160

open MulAction

/-- If distinct Sylow subgroups intersect trivially, each Sylow subgroup acts
freely by conjugation on all the others. -/
theorem card_sylow_modEq_one_of_trivial_intersections
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G)
    (hti : ∀ {Q R : Sylow p G} {x : G}, x ≠ 1 → x ∈ (Q : Subgroup G) →
      x ∈ (R : Subgroup G) → Q = R) :
    Nat.card (Sylow p G) ≡ 1 [MOD Nat.card (P : Subgroup G)] := by
  classical
  let s : Set (Sylow p G) := {P}
  let A : SubMulAction P (Sylow p G) :=
    { carrier := sᶜ
      smul_mem' := by
        intro g Q hQ
        change Q ≠ P at hQ
        change g • Q ≠ P
        intro h
        have hf : g⁻¹ • P = P :=
          Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer (g⁻¹).2)
        apply hQ
        calc
          Q = g⁻¹ • (g • Q) := (inv_smul_smul _ _).symm
          _ = P := by rw [h, hf] }
  have hstab (Q : A) : stabilizer P Q = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    have hfix : (g : G) • (Q : Sylow p G) = (Q : Sylow p G) :=
      congrArg Subtype.val (mem_stabilizer_iff.mp hg)
    have hn : (g : G) ∈ (P : Subgroup G) ⊓ Subgroup.normalizer (Q : Sylow p G) :=
      ⟨g.property, Sylow.smul_eq_iff_mem_normalizer.mp hfix⟩
    rw [P.isPGroup'.inf_normalizer_sylow (Q : Sylow p G)] at hn
    apply Subtype.ext
    by_contra! h
    exact Q.property (hti h hn.1 hn.2).symm
  have hd : Nat.card (P : Subgroup G) ∣ Nat.card A := by
    let D := Quotient (orbitRel P A)
    let e : A ≃ D × P := (selfEquivSigmaOrbitsQuotientStabilizer P A).trans
      (Equiv.sigmaEquivProdOfEquiv fun d => by
        rw [hstab d.out]
        exact QuotientGroup.quotientBot.toEquiv)
    rw [Nat.card_congr e, Nat.card_prod]
    exact dvd_mul_left _ _
  have hsum := Set.ncard_add_ncard_compl s
  rw [show s.ncard = 1 from Set.ncard_singleton P] at hsum
  change 1 + Nat.card A = Nat.card (Sylow p G) at hsum
  rw [← hsum, ← Nat.add_zero 1]
  exact Nat.ModEq.add_left 1 (Nat.modEq_zero_iff_dvd.mpr hd)

end Erdos1160

/-- info: 'Erdos1160.card_sylow_modEq_one_of_trivial_intersections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_modEq_one_of_trivial_intersections
