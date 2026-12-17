module

public import Erdos1160.FrattiniSylowThree

/-!
# A cover for actions of groups of order nine
-/

@[expose] public section

open MulAction

namespace Erdos1160

private theorem card_nine_generating_pair {H : Type*} [Group H] [Finite H]
    (hH : Nat.card H = 9) : ∃ x y : H, Subgroup.closure ({x, y} : Set H) = ⊤ := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [hH]; decide)
  let P := Subgroup.zpowers x
  have hP : Nat.card P = 3 := (Nat.card_zpowers x).trans hx
  obtain ⟨y, hy⟩ : ∃ y : H, y ∉ P := by
    by_contra! h
    have htop : P = ⊤ := eq_top_iff.mpr fun x _ => h x
    rw [htop, Subgroup.card_top, hH] at hP
    contradiction
  let L := Subgroup.closure ({x, y} : Set H)
  have hPL : P ≤ L := Subgroup.zpowers_le.mpr <| Subgroup.subset_closure (by simp)
  have hyL : y ∈ L := Subgroup.subset_closure (by simp)
  have hlt : Nat.card P < Nat.card L :=
    Subgroup.card_lt_of_lt (lt_of_le_not_ge hPL fun h => hy (h hyL))
  have hd : Nat.card L ∣ 3 ^ 2 := by
    rw [show 3 ^ 2 = 9 by decide, ← hH]
    exact L.card_subgroup_dvd_card
  obtain ⟨e, he, hcard⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have he₂ : e = 2 := by
    by_contra h
    have hle := Nat.pow_le_pow_right (show 0 < 3 by decide) (show e ≤ 1 by omega)
    rw [pow_one, ← hcard] at hle
    rw [hP] at hlt
    omega
  exact ⟨x, y, L.eq_top_of_card_eq (hcard.trans (he₂ ▸ hH.symm))⟩

/-- Conjugating into a fixed Sylow three-subgroup gives a cover of the actions
of a group of order nine. The condition depends only on the action's image. -/
theorem exists_odd_nine_action_range_predicate {N H : Type*} [Group N] [Finite N]
    [Group H] [Finite H] {n : ℕ} (hN : Nat.card N = 2 ^ n) (hH : Nat.card H = 9) :
    ∃ A : Subgroup (MulAut N) → Prop,
      Nat.card {f : H →* MulAut N // A f.range} ≤ 3 ^ (2 * n) ∧
      ∀ f : H →* MulAut N, ∃ a : MulAut N, A (((MulAut.conj a).toMonoidHom.comp f).range) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let R : Sylow 3 (MulAut N) := Classical.choice Sylow.nonempty
  let X := {f : H →* MulAut N // f.range ≤ (R : Subgroup (MulAut N))}
  refine ⟨fun I => I ≤ (R : Subgroup (MulAut N)), ?_, ?_⟩
  · obtain ⟨x, y, hgen⟩ := card_nine_generating_pair hH
    let code (f : X) : R × R := (⟨f.val x, f.property ⟨x, rfl⟩⟩, ⟨f.val y, f.property ⟨y, rfl⟩⟩)
    have hcode : Function.Injective code := by
      intro f g h
      apply Subtype.ext
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro z hz
      rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
      · exact congrArg (fun t : R × R => (t.1 : MulAut N)) h
      · exact congrArg (fun t : R × R => (t.2 : MulAut N)) h
    have hR := card_sylow_three_mulAut_le_three_pow hN R
    calc
      Nat.card X ≤ Nat.card (R × R) := Nat.card_le_card_of_injective code hcode
      _ ≤ 3 ^ n * 3 ^ n := (Nat.card_prod _ _).trans_le (Nat.mul_le_mul hR hR)
      _ = 3 ^ (2 * n) := by rw [← pow_add, two_mul]
  · intro f
    have h₃ : IsPGroup 3 H := IsPGroup.of_card (n := 2) hH
    obtain ⟨T, hT⟩ := (h₃.of_surjective f.rangeRestrict f.rangeRestrict_surjective).exists_le_sylow
    obtain ⟨a, ha⟩ := exists_smul_eq (MulAut N) T R
    have ha' := congrArg Sylow.toSubgroup ha
    refine ⟨a, ?_⟩
    change ((MulAut.conj a).toMonoidHom.comp f).range ≤ (R : Subgroup (MulAut N))
    rw [MonoidHom.range_comp, ← ha']
    exact Subgroup.map_mono hT

end Erdos1160

/-- info: 'Erdos1160.exists_odd_nine_action_range_predicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_nine_action_range_predicate
