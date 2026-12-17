module

public import Erdos1160.SylowPrimeSuccessorKernel
import Erdos1160.FourSylowThree
import Erdos1160.SylowCore

/-!
# The sign of a faithful Sylow action of degree one more than the prime

When the point stabilizer order fails to divide the even normalizer order,
the sign kernel has index two.
-/

public section

open Equiv Subgroup

namespace Erdos1160

private theorem sign_kernel_half_of_normalizer {G X : Type} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    (P : Subgroup G) (f : G →* Perm X) (hf : Function.Injective f) {n b : ℕ}
    (hG : Nat.card G = 2 * n)
    (hb : Nat.card (Perm.sign.comp (normalizer ((P.map f : Subgroup (Perm X)) : Set (Perm X))).subtype).ker ∣ b)
    (hnd : ¬ Nat.card (normalizer (P : Set G)) ∣ b) : Nat.card (Perm.sign.comp f).ker = n := by
  let M := normalizer (P : Set G)
  let N := normalizer ((P.map f : Subgroup (Perm X)) : Set (Perm X))
  let s := Perm.sign.comp N.subtype
  let t := Perm.sign.comp f
  let v : M →* N := (f.comp M.subtype).codRestrict N fun x => le_normalizer_map f ⟨x, x.property, rfl⟩
  have ht : Nat.card t.range ≤ 2 := by
    have hu : Nat.card ℤˣ = 2 := Nat.card_eq_fintype_card.trans Fintype.card_units_int
    simpa only [card_top, hu] using t.range.card_le_of_le (show t.range ≤ ⊤ from le_top)
  have hr : Nat.card t.range = 2 := by
    by_contra! h
    let : Subsingleton t.range := Finite.card_le_one_iff_subsingleton.mp (by omega)
    let w : M →* s.ker := v.codRestrict s.ker fun x => MonoidHom.mem_ker.mpr
      (show t x = 1 from congrArg Subtype.val (Subsingleton.elim (t.rangeRestrict x) 1))
    have hw : Function.Injective w := by
      intro x y h
      exact Subtype.ext (hf (congrArg (fun z : s.ker => ((z : N) : Perm X)) h))
    exact hnd ((card_dvd_of_injective w hw).trans hb)
  have hprod := card_ker_mul_card_range t
  rw [hr, hG] at hprod
  change Nat.card t.ker = n
  omega

/-- The Sylow subgroup is normal, the sign kernel has half the order,
or the action kernel is nontrivial with order dividing the point stabilizer. -/
theorem sylow_successor_normal_or_half_or_kernel {p m a n b : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ m) (ha : a * (p + 1) = p * m) (hn : p * m = 2 * n) (hnd : ¬ a ∣ b)
    (hd : ∀ d ∈ m.divisors, d ≡ 1 [MOD p] → d = 1 ∨ d = p + 1)
    (hb : ∀ C : Subgroup (Perm (Fin (p + 1))), Nat.card C = p →
      Nat.card (Perm.sign.comp (normalizer (C : Set (Perm (Fin (p + 1))))).subtype).ker ∣ b)
    (G : FiniteGrp.{0}) (hG : Nat.card G = p * m) :
    HasNormalPrime p G ∨ (∃ H : Subgroup G, H.Normal ∧ Nat.card H = n) ∨
      ∃ K : Subgroup G, K.Normal ∧ Nat.card K ∈ a.divisors ∧ ¬ p ∣ Nat.card K ∧ Nat.card K ≠ 1 := by
  classical
  let P : Sylow p G := default
  have hP (Q : Sylow p G) : Nat.card Q = p ∧ Q.index = m := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1)
      (by simpa only [pow_one] using hG) hp
  have hdiv : Nat.card (Sylow p G) ∣ m := (hP P).2 ▸ P.card_dvd_index
  rcases hd _ (Nat.mem_divisors.mpr ⟨hdiv, fun h => hp (h ▸ dvd_zero p)⟩) (card_sylow_modEq_one p G) with h | h
  · let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let v := MulAction.toPermHom G (Sylow p G)
  let M := normalizer (P : Set G)
  have hM : Nat.card M = a := by
    have prod := M.card_mul_index
    rw [show M.index = p + 1 from P.card_eq_index_normalizer.symm.trans h, hG] at prod
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p + 1) (prod.trans ha.symm)
  by_cases hk : Nat.card v.ker = 1
  · let e := (Finite.equivFin (Sylow p G)).trans (finCongr h)
    let f := e.permCongrHom.toMonoidHom.comp v
    have hf : Function.Injective f := e.permCongrHom.injective.comp (v.ker_eq_bot_iff.mp (v.ker.eq_bot_of_card_eq hk))
    have hC : Nat.card (P.toSubgroup.map f) = p := (card_map_of_injective hf).trans (hP P).1
    exact Or.inr (Or.inl ⟨(Perm.sign.comp f).ker, inferInstance,
      sign_kernel_half_of_normalizer P.toSubgroup f hf (hG.trans hn) (hb _ hC) (hM.symm ▸ hnd)⟩)
  · have hle : v.ker ≤ M := by
      intro x hx
      exact Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun s : Perm (Sylow p G) => s P) (MonoidHom.mem_ker.mp hx))
    exact Or.inr (Or.inr ⟨v.ker, inferInstance, Nat.mem_divisors.mpr
      ⟨hM ▸ card_dvd_of_le hle, hM ▸ Nat.card_pos.ne'⟩,
      not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1)
        (h.symm ▸ Nat.lt_succ_of_le (Fact.out : p.Prime).one_le), hk⟩)

end Erdos1160
