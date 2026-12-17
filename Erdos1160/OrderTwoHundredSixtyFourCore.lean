module

public import Erdos1160.NormalPrime
public import Erdos1160.OrderOneHundredThirtyTwo

import all Erdos1160.OrderOneHundredThirtyTwo
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-!
# An order-eleven obstruction at order twelve

An automorphism of order eleven on a group of order twelve would be
transitive on nonidentity elements. Elements of orders two and three
exclude that possibility. This makes the transfer complement at
order 132 a direct factor.
-/

@[expose] public section

open CategoryTheory MulAction

namespace Erdos1160

private theorem orderOf_mulAut_ne_eleven_of_card_twelve
    (N : FiniteGrp.{0}) (hN : Nat.card N = 12) (a : MulAut N) : orderOf a ≠ 11 := by
  intro ha
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let A := Subgroup.zpowers a
  let F := FixedPoints.subgroup A N
  have hA : Nat.card A = 11 := (Nat.card_zpowers a).trans ha
  let : Fact (Nat.card A).Prime := ⟨hA.symm ▸ (by decide : Nat.Prime 11)⟩
  have hgroup : IsPGroup 11 A := IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hA)
  have hn : F ≠ ⊤ := by
    intro hf
    have h := MulEquiv.ext (f := a) (g := 1) fun x => by
      have hx : x ∈ F := hf ▸ Subgroup.mem_top x
      exact (FixedPoints.mem_subgroup A N x).mp hx ⟨a, Subgroup.mem_zpowers a⟩
    simp [h] at ha
  have hlt : Nat.card F < Nat.card N :=
    lt_of_not_ge fun h => hn (F.eq_top_of_le_card h)
  have hmod := hgroup.card_modEq_card_fixedPoints N
  change Nat.card N % 11 = Nat.card F % 11 at hmod
  have hF : F = ⊥ := F.eq_bot_of_card_eq (by omega)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (by rw [hN]; decide)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (by rw [hN]; decide)
  have hxne : x ≠ 1 := by intro h; simp [h] at hx
  have hyne : y ≠ 1 := by intro h; simp [h] at hy
  have hs : stabilizer A x = ⊥ := by
    apply (stabilizer A x).eq_bot_or_eq_top_of_prime_card.resolve_right
    intro ht
    have hf : x ∈ F := by
      apply (FixedPoints.mem_subgroup A N x).mpr
      intro b
      apply mem_stabilizer_iff.mp
      rw [ht]
      exact Subgroup.mem_top b
    exact hxne (hF ▸ hf : x ∈ (⊥ : Subgroup N))
  have horbit : orbit A x = ({1} : Set N)ᶜ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · intro y hy
      obtain ⟨b, rfl⟩ := mem_orbit_iff.mp hy
      exact fun h => hxne ((b : MulAut N).injective (h.trans (map_one _).symm))
    · rw [Set.ncard_compl, Set.ncard_singleton, hN, ← index_stabilizer, hs,
        Subgroup.index_bot, hA]
  obtain ⟨b, hb⟩ := mem_orbit_iff.mp (horbit.symm ▸ hyne : y ∈ orbit A x)
  change (b : MulAut N) x = y at hb
  rw [← hb, (b : MulAut N).orderOf_eq x, hx] at hy
  contradiction

/-- Every group of order 132 has a normal subgroup of order eleven. -/
theorem exists_normal_eleven_of_card_one_hundred_thirty_two (G : FiniteGrp.{0})
    (hG : Nat.card G = 132) : HasNormalPrime 11 G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rcases order_one_hundred_thirty_two_models G hG with h | ⟨N, hN, φ, ⟨e⟩⟩
  · exact h
  have hφ : φ = 1 := MonoidHom.ext fun x => by
    change φ x = 1
    by_contra h
    have hx : x ^ 11 = 1 := by simpa only [card_eleven] using pow_card_eq_one' (x := x)
    have ha : φ x ^ 11 = 1 := by rw [← map_pow, hx, map_one]
    exact orderOf_mulAut_ne_eleven_of_card_twelve N hN (φ x) (orderOf_eq_prime ha h)
  subst φ
  let m := e.trans SemidirectProduct.mulEquivProd
  let R := (MonoidHom.fst N Eleven).ker
  let P := R.map m.symm.toMonoidHom
  have hP : P.Normal := (inferInstance : R.Normal).map _ m.symm.surjective
  have hR : Nat.card R = 11 := by
    dsimp only [R]
    rw [MonoidHom.ker_fst, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,
      Nat.card_prod, Subgroup.card_bot, Subgroup.card_top, one_mul]
    exact card_eleven
  exact ⟨P, hP, (Subgroup.card_map_of_injective m.symm.injective).trans hR⟩

/--
info: 'Erdos1160.exists_normal_eleven_of_card_one_hundred_thirty_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_normal_eleven_of_card_one_hundred_thirty_two

end Erdos1160
