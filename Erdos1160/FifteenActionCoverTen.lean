module

public import Erdos1160.BinaryFrattiniOddActions
import all Erdos1160.OddFifteenActionCover
import Erdos1160.DihedralBinaryKernelCount

/-!
# Action covers for order fifteen on small two-groups
-/

@[expose] public section

open MulAction

namespace Erdos1160

/-- A binary kernel of order at most 1024 has Sylow automorphism orders at most 729
at three and 25 at five. -/
theorem card_sylow_mulAut_le_of_binary_rank_at_most_ten
    {N : Type} [Group N] [Finite N] {n p : ℕ}
    (hN : Nat.card N = 2 ^ n) (hn : n ≤ 10) (hp : p = 3 ∨ p = 5)
    [Fact p.Prime] (S : Sylow p (MulAut N)) :
    Nat.card S ≤ if p = 3 then 729 else 25 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp2 : p ≠ 2 := by rcases hp with rfl | rfl <;> decide
  have hP : IsPGroup 2 N := IsPGroup.of_card hN
  have hRank := rank_le_of_card_two_pow N hN
  have hp' : p.Prime := Fact.out
  have hS := Nat.le_of_dvd (pow_pos hp'.pos _)
    (card_sylow_mulAut_dvd_gl_prime_part hp2 hP S)
  refine hS.trans ?_
  have hd := hRank.trans hn
  generalize Group.rank N = d at hd ⊢
  rcases hp with rfl | rfl <;> interval_cases d <;> decide +kernel

/-- A bounded image-stable action cover for a cyclic group of order fifteen.
The generator of order three determines which centralizer is used to
conjugate the generator of order five. -/
theorem exists_fifteen_action_cover {N H : Type}
    [Group N] [Finite N] [Group H] [Finite H] {b c : ℕ}
    (hH : Nat.card H = 15)
    (h₃ : ∀ [Fact (Nat.Prime 3)] (R : Sylow 3 (MulAut N)), Nat.card R ≤ b)
    (h₅ : ∀ [Fact (Nat.Prime 5)] (S : Sylow 5 (MulAut N)), Nat.card S ≤ c) :
    ∃ A : Subgroup (MulAut N) → Prop,
      Nat.card {f : H →* MulAut N // A f.range} ≤ b * c ∧
      ∀ f : H →* MulAut N, ∃ a : MulAut N, A (((MulAut.conj a).toMonoidHom.comp f).range) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : IsCyclic H := isCyclic_of_card_fifteen hH
  let M := MulAut N
  let : Finite M := Finite.of_injective (fun a : M => (a : N → N)) DFunLike.coe_injective
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [hH]; decide)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 (by rw [hH]; decide)
  have hgen : Subgroup.closure ({x, y} : Set H) = ⊤ := by
    let L := Subgroup.closure ({x, y} : Set H)
    have hxL : Subgroup.zpowers x ≤ L :=
      Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    have hyL : Subgroup.zpowers y ≤ L :=
      Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    have hd := Nat.lcm_dvd (Subgroup.card_dvd_of_le hxL) (Subgroup.card_dvd_of_le hyL)
    rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy] at hd
    exact Subgroup.eq_top_of_le_card L (hH ▸ Nat.le_of_dvd Nat.card_pos hd)
  have hx₃ : x ^ 3 = 1 := hx ▸ pow_orderOf_eq_one x
  have hy₅ : y ^ 5 = 1 := hy ▸ pow_orderOf_eq_one y
  let R : Sylow 3 M := default
  let P₃ (I : Subgroup M) : Set M := {z | z ∈ I ∧ z ^ 3 = 1}
  let Z (r : M) : Set M := Subgroup.zpowers r
  let C (U : Set M) := Subgroup.centralizer U
  let T (U : Set M) : Sylow 5 (C U) := default
  let B (U : Set M) : Subgroup M := (T U).toSubgroup.map (C U).subtype
  let A (I : Subgroup M) := P₃ I ⊆ R ∧ ∀ z ∈ I, z ^ 5 = 1 → z ∈ B (P₃ I)
  have hZ (f : H →* M) : P₃ f.range = Z (f x) := by
    ext z
    constructor
    · rintro ⟨hz, hp⟩
      exact mem_action_zpowers_of_pow_eq_one (m := 10) hx (by rw [hH]; decide)
        (by decide) f hz hp
    · intro hz
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      refine ⟨⟨x ^ i, map_zpow _ _ _⟩, ?_⟩
      have hf : (f x) ^ 3 = 1 := by rw [← map_pow, hx₃, map_one]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hf, one_zpow]
  refine ⟨A, ?_, ?_⟩
  · let X := {f : H →* M // A f.range}
    let r (f : X) : R := ⟨f.val x, f.property.1 ⟨⟨x, rfl⟩, by rw [← map_pow, hx₃, map_one]⟩⟩
    have hY (f : X) : f.val y ∈ B (Z (r f)) := by
      rw [← show P₃ f.val.range = Z (r f) from hZ f.val]
      exact f.property.2 (f.val y) ⟨y, rfl⟩ (by rw [← map_pow, hy₅, map_one])
    have hchoose (f : X) : ∃ t : T (Z (r f)), ((t : C (Z (r f))) : M) = f.val y := by
      obtain ⟨t, ht, he⟩ := Subgroup.mem_map.mp (hY f)
      exact ⟨⟨t, ht⟩, he⟩
    let code (f : X) : Σ r : R, T (Z r) := ⟨r f, (hchoose f).choose⟩
    have hcode : Function.Injective code := by
      intro f g h
      apply Subtype.ext
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro z hz
      rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
      · exact congrArg (fun s : Σ r : R, T (Z r) => (s.1 : M)) h
      · exact ((hchoose f).choose_spec).symm.trans
          ((congrArg (fun s : Σ r : R, T (Z r) => ((s.2 : C (Z s.1)) : M)) h).trans
            (hchoose g).choose_spec)
    have hR : Nat.card R ≤ b := h₃ R
    have hT (r : R) : Nat.card (T (Z r)) ≤ c := by
      obtain ⟨S, hS⟩ := ((T (Z r)).isPGroup'.map (C (Z r)).subtype).exists_le_sylow
      have hcard : Nat.card ((T (Z r)).toSubgroup.map (C (Z r)).subtype) =
          Nat.card (T (Z r)) := Subgroup.card_map_of_injective (C (Z r)).subtype_injective
      rw [← hcard]
      exact (Subgroup.card_le_of_le hS).trans
        (h₅ S)
    let : Fintype R := Fintype.ofFinite _
    calc
      _ ≤ Nat.card (Σ r : R, T (Z r)) := Nat.card_le_card_of_injective code hcode
      _ = ∑ r : R, Nat.card (T (Z r)) := Nat.card_sigma
      _ ≤ ∑ _r : R, c := Finset.sum_le_sum fun r _ => hT r
      _ = Nat.card R * c := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := by
        exact Nat.mul_le_mul_right c hR
  · intro f
    obtain ⟨a, ha⟩ := exists_conj_mem_sylow_of_pow_eq_one R
      (x := f x) (by rw [← map_pow, hx₃, map_one])
    let f₀ := (MulAut.conj a).toMonoidHom.comp f
    have hyC : f₀ y ∈ C (P₃ f₀.range) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro z hz
      obtain ⟨u, rfl⟩ := hz.1
      rw [← map_mul, ← map_mul, mul_comm' u y]
    let y₀ : C (P₃ f₀.range) := ⟨f₀ y, hyC⟩
    have hy₀ : y₀ ^ 5 = 1 := Subtype.ext (by
      change (f₀ y) ^ 5 = 1
      rw [← map_pow, hy₅, map_one])
    obtain ⟨c, hc⟩ := exists_conj_mem_sylow_of_pow_eq_one (T (P₃ f₀.range)) hy₀
    let f₁ := (MulAut.conj (c : M)).toMonoidHom.comp f₀
    have hx₀ : f₀ x ∈ P₃ f₀.range := ⟨⟨x, rfl⟩, by rw [← map_pow, hx₃, map_one]⟩
    have hfx : f₁ x = f₀ x := by
      have hcomm : (c : M) * f₀ x = f₀ x * (c : M) := by
        have h := Subgroup.mem_centralizer_iff.mp c.property (f₀ x) hx₀
        exact h.symm
      change (c : M) * f₀ x * (c : M)⁻¹ = f₀ x
      rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
    have hP₃ : P₃ f₁.range = P₃ f₀.range := by rw [hZ, hZ, hfx]
    have hfy : f₁ y ∈ B (P₃ f₁.range) := by
      rw [hP₃]
      exact ⟨MulAut.conj c y₀, hc, rfl⟩
    refine ⟨(c : M) * a, ?_⟩
    have heq : (MulAut.conj ((c : M) * a)).toMonoidHom.comp f = f₁ := by
      apply MonoidHom.ext
      intro z
      change MulAut.conj ((c : M) * a) (f z) = MulAut.conj (c : M) (MulAut.conj a (f z))
      simp only [map_mul, MulAut.mul_apply]
    rw [heq]
    refine ⟨?_, fun z hz hp => (Subgroup.zpowers_le.mpr hfy) ?_⟩
    · rw [hZ, hfx]
      exact Subgroup.zpowers_le.mpr ha
    · exact mem_action_zpowers_of_pow_eq_one (m := 6) hy
        (by rw [hH]; decide) (by decide) f₁ hz hp

theorem exists_odd_fifteen_action_range_predicate_le_18225 {N H : Type}
    [Group N] [Finite N] [Group H] [Finite H] {n : ℕ}
    (hN : Nat.card N = 2 ^ n) (hn : n ≤ 10) (hH : Nat.card H = 15) :
    ∃ A : Subgroup (MulAut N) → Prop,
      Nat.card {f : H →* MulAut N // A f.range} ≤ 18225 ∧
      ∀ f : H →* MulAut N, ∃ a : MulAut N, A (((MulAut.conj a).toMonoidHom.comp f).range) := by
  exact exists_fifteen_action_cover (b := 729) (c := 25) hH
    (fun R => card_sylow_mulAut_le_of_binary_rank_at_most_ten hN hn (Or.inl rfl) R)
    (fun S => card_sylow_mulAut_le_of_binary_rank_at_most_ten hN hn (Or.inr rfl) S)

end Erdos1160

/-- info: 'Erdos1160.exists_odd_fifteen_action_range_predicate_le_18225' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_fifteen_action_range_predicate_le_18225
