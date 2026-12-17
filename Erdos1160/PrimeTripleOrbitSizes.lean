module

public import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.Group.Action.Prod

/-! # The off-diagonal subdegrees in the Sylow 37 action of degree 112 -/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160

local instance orbitSizesPrime : Fact (Nat.Prime 37) := ⟨by decide⟩

theorem order16576_sylow_subdegrees {G : Type*} [Group G] [Finite G]
    (P Q : Sylow 37 G) (hP : Nat.card P = 37) (hne : P ≠ Q)
    (hX : Nat.card (Sylow 37 G) = 112) (hH : Nat.card (stabilizer G P) = 148) :
    (Nat.card (orbit (stabilizer G P) Q) = 37 ∧ Nat.card (stabilizer G (P,Q)) = 4) ∨
    (Nat.card (orbit (stabilizer G P) Q) = 74 ∧ Nat.card (stabilizer G (P,Q)) = 2) := by
  let H := stabilizer G P
  let D := stabilizer G (P,Q)
  have hQ : Nat.card Q = 37 := (Nat.card_congr (Sylow.equiv Q P).toEquiv).trans hP
  have hnd : ¬ 37 ∣ Nat.card D := by
    intro h
    obtain ⟨x, ho⟩ := exists_prime_orderOf_dvd_card' (G := D) 37 h
    let K := zpowers (x : G)
    have hK : Nat.card K = 37 := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe x).trans ho)
    have hp : IsPGroup 37 K := IsPGroup.of_card (n := 1) (by simpa using hK)
    have hfix : ((x : G) • P, (x : G) • Q) = (P,Q) := x.property
    have heq (S : Sylow 37 G) (hs : Nat.card S = 37) (hf : (x : G) • S = S) :
        K = S.toSubgroup := by
      have hle : K ≤ normalizer (S : Set G) := zpowers_le.mpr
        (Sylow.smul_eq_iff_mem_normalizer.mp hf)
      have hcon := hp.inf_normalizer_sylow S
      rw [inf_of_le_left hle] at hcon
      exact eq_of_le_of_card_ge (hcon.le.trans inf_le_right) (hs.trans hK.symm).le
    exact hne (Sylow.ext ((heq P hP (congrArg Prod.fst hfix)).symm.trans
      (heq Q hQ (congrArg Prod.snd hfix))))
  have he : stabilizer H Q ≃ D :=
    { toFun := fun g => ⟨g.val.val, Prod.ext g.val.property g.property⟩
      invFun := fun g => ⟨⟨g.val, congrArg Prod.fst g.property⟩, congrArg Prod.snd g.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmul := (stabilizer H Q).card_mul_index
  rw [Nat.card_congr he, index_stabilizer] at hmul
  change Nat.card D * Nat.card (orbit H Q) = Nat.card H at hmul
  rw [show Nat.card H = 148 from hH] at hmul
  have hsmall : Nat.card (orbit H Q) ≤ 112 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hX.le
  have htest : ∀ d ∈ (148 : ℕ).divisors, ¬37 ∣ d → 148 / d ≤ 112 →
      (148 / d = 37 ∧ d = 4) ∨ (148 / d = 74 ∧ d = 2) := by decide
  have hd : Nat.card D ∣ 148 := ⟨_, hmul.symm⟩
  have hdiv : 148 / Nat.card D = Nat.card (orbit H Q) := by
    rw [← hmul, Nat.mul_div_cancel_left _ Nat.card_pos]
  exact hdiv ▸ htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hnd (hdiv ▸ hsmall)

end Erdos1160
