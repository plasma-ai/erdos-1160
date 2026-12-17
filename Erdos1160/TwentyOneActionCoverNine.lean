module

public import Erdos1160.Order1280And1792NormalSylow
import all Erdos1160.OddTwentyOneActionCover
import all Erdos1160.OddFifteenActionCover
import Erdos1160.FifteenSmallActionCover
public import Erdos1160.FifteenActionCoverNine

/-! # Small binary actions of groups of order twenty-one -/

@[expose] public section

namespace Erdos1160

local instance twentyOneNineActionCoverPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance twentyOneNineActionCoverPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Normalize the action of an order-twenty-one group into a family
defined by its image. The normalized seven-generator, a conjugator in
its cyclic subgroup, and the normalized three-generator serve as codes. -/
theorem exists_twenty_one_action_range_predicate_to_nine {N : Type} {H : Type}
    [Group N] [Finite N] [Group H] [Finite H] {r : ℕ}
    (hN : Nat.card N = 2 ^ r) (hr : r ≤ 9) (hH : Nat.card H = 21) :
    ∃ A : Subgroup (MulAut N) → Prop,
      Nat.card {f : H →* MulAut N // A f.range} ≤ ((if r ≤ 8 then 49 else 343) * (7 * 243)) ∧
      ∀ f : H →* MulAut N, ∃ e : MulAut N, A (((MulAut.conj e).toMonoidHom.comp f).range) := by
  classical
  let M := MulAut N
  let : Finite M := Finite.of_injective (fun a : M => (a : N → N)) DFunLike.coe_injective
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [hH]; decide)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) 7 (by rw [hH]; decide)
  have hY := normal_zpowers_seven_of_card_twenty_one hH hy
  have hx3 : x ^ 3 = 1 := hx ▸ pow_orderOf_eq_one x
  have hy7 : y ^ 7 = 1 := hy ▸ pow_orderOf_eq_one y
  have hgen : Subgroup.closure ({x, y} : Set H) = ⊤ := by
    let D := Subgroup.closure ({x, y} : Set H)
    have hxD : Subgroup.zpowers x ≤ D := Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    have hyD : Subgroup.zpowers y ≤ D := Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    have hd := Nat.lcm_dvd (Subgroup.card_dvd_of_le hxD) (Subgroup.card_dvd_of_le hyD)
    rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy] at hd
    exact Subgroup.eq_top_of_le_card D (hH ▸ Nat.le_of_dvd Nat.card_pos hd)
  let R : Sylow 7 M := Classical.choice Sylow.nonempty
  let C (Z : Subgroup M) := Subgroup.normalizer (Z : Set M)
  let T (Z : Subgroup M) : Sylow 3 (C Z) := Classical.choice Sylow.nonempty
  let B (Z : Subgroup M) : Subgroup M := (T Z : Subgroup (C Z)).map (C Z).subtype
  let A (I : Subgroup M) : Prop := ∃ Z : Subgroup M, Z ≤ R.toSubgroup ∧
    (∀ z, z ∈ Z ↔ z ∈ I ∧ z ^ 7 = 1) ∧
    ∀ z ∈ I, z ^ 3 = 1 → ∃ v : Z, MulAut.conj (v : M) z ∈ B Z
  refine ⟨A, ?_, ?_⟩
  · let X := {f : H →* M // A f.range}
    let U := {u : R // (u : M) ^ 7 = 1}
    let Z (u : U) := Subgroup.zpowers (u : M)
    have hyf (f : X) : (f.val y) ^ 7 = 1 := by rw [← map_pow, hy7, map_one]
    let u (f : X) : U := ⟨⟨f.val y, f.property.choose_spec.1
      ((f.property.choose_spec.2.1 _).2 ⟨⟨y, rfl⟩, hyf f⟩)⟩, hyf f⟩
    have he (f : X) : f.property.choose = Z (u f) := by
      ext z
      exact (f.property.choose_spec.2.1 z).trans (mem_zpowers_seven_action_iff hH hy hY f.val z).symm
    have hconj (f : X) : ∃ v : Z (u f), MulAut.conj (v : M) (f.val x) ∈ B (Z (u f)) := by
      have hx' : (f.val x) ^ 3 = 1 := by rw [← map_pow, hx3, map_one]
      exact he f ▸ f.property.choose_spec.2.2 (f.val x) ⟨x, rfl⟩ hx'
    let v (f : X) := (hconj f).choose
    let code (f : X) : Σ w : U, Z w × B (Z w) :=
      ⟨u f, v f, ⟨MulAut.conj (v f : M) (f.val x), (hconj f).choose_spec⟩⟩
    have hcode : Function.Injective code := by
      intro f g h
      apply Subtype.ext
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro z hz
      rcases (show z = x ∨ z = y by simpa using hz) with heq | heq
      · subst z
        have hv := congrArg (fun t : Σ w : U, Z w × B (Z w) => (t.2.1 : M)) h
        have hval := congrArg (fun t : Σ w : U, Z w × B (Z w) => (t.2.2 : M)) h
        change (v f : M) = v g at hv
        change MulAut.conj (v f : M) (f.val x) = MulAut.conj (v g : M) (g.val x) at hval
        rw [← hv] at hval
        exact (MulAut.conj (v f : M)).injective hval
      · subst z
        exact congrArg (fun t : Σ w : U, Z w × B (Z w) => (t.1 : M)) h
    have hU : Nat.card U ≤ (if r ≤ 8 then 49 else 343) :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
        (by
          split_ifs with he
          · exact card_sylow_seven_mulAut_le_forty_nine hN he R
          · have hP : IsPGroup 2 N := IsPGroup.of_card hN
            have hd := (rank_le_of_card_two_pow N hN).trans hr
            have hv := Nat.le_of_dvd (Nat.pow_pos (by decide : 0 < 7)) (card_sylow_mulAut_dvd_gl_prime_part (by decide : 7 ≠ 2) hP R)
            apply hv.trans
            generalize Group.rank N = d at hd ⊢
            interval_cases d <;> decide +kernel)
    have hZ (w : U) : Nat.card (Z w) ≤ 7 := by
      change Nat.card (Subgroup.zpowers (w : M)) ≤ 7
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr w.property)
    have hB (w : U) : Nat.card (B (Z w)) ≤ 243 := by
      obtain ⟨S, hS⟩ := ((T (Z w)).isPGroup'.map (C (Z w)).subtype).exists_le_sylow
      exact (Subgroup.card_le_of_le hS).trans ((card_sylow_mulAut_le_of_binary_rank_at_most_nine hN hr (Or.inl rfl) S).trans (by split_ifs <;> decide))
    let : Fintype U := Fintype.ofFinite U
    calc
      Nat.card X ≤ Nat.card (Σ w : U, Z w × B (Z w)) := Nat.card_le_card_of_injective code hcode
      _ = ∑ w : U, Nat.card (Z w) * Nat.card (B (Z w)) := by simp [Nat.card_sigma]
      _ ≤ ∑ _w : U, 7 * 243 := Finset.sum_le_sum fun w _ => Nat.mul_le_mul (hZ w) (hB w)
      _ ≤ (if r ≤ 8 then 49 else 343) * (7 * 243) := by
        simpa [← Nat.card_eq_fintype_card] using Nat.mul_le_mul_right (7 * 243) hU
  · intro f
    obtain ⟨a, ha⟩ := exists_conj_mem_sylow_of_pow_eq_one R
      (x := f y) (by rw [← map_pow, hy7, map_one])
    let f₀ := (MulAut.conj a).toMonoidHom.comp f
    let Z := Subgroup.zpowers (f₀ y)
    let : (Subgroup.zpowers y).Normal := hY
    have hxC : f₀ x ∈ C Z := by
      have hle : f₀.range ≤ C Z := by
        have h := Subgroup.le_normalizer_map (H := Subgroup.zpowers y) f₀
        rwa [(Subgroup.zpowers y).normalizer_eq_top, Subgroup.map_top, MonoidHom.map_zpowers] at h
      exact hle ⟨x, rfl⟩
    let x₀ : C Z := ⟨f₀ x, hxC⟩
    have hx₀ : x₀ ^ 3 = 1 := Subtype.ext (by change (f₀ x) ^ 3 = 1; rw [← map_pow, hx3, map_one])
    obtain ⟨c, hc⟩ := exists_conj_mem_sylow_of_pow_eq_one (T Z) hx₀
    let f₁ := (MulAut.conj (c : M)).toMonoidHom.comp f₀
    have hZ : Z = Subgroup.zpowers (f₁ y) := by
      have h := Subgroup.mem_normalizer_iff_map_conj_eq.mp c.property
      change (Subgroup.zpowers (f₀ y)).map (MulAut.conj (c : M)) = Z at h
      rw [MonoidHom.map_zpowers] at h
      exact h.symm
    have hfx : f₁ x ∈ B Z := ⟨MulAut.conj c x₀, hc, rfl⟩
    refine ⟨(c : M) * a, ?_⟩
    have heq : (MulAut.conj ((c : M) * a)).toMonoidHom.comp f = f₁ := by
      apply MonoidHom.ext
      intro z
      change MulAut.conj ((c : M) * a) (f z) = MulAut.conj (c : M) (MulAut.conj a (f z))
      simp only [map_mul, MulAut.mul_apply]
    rw [heq]
    refine ⟨Z, Subgroup.zpowers_le.mpr ha, ?_, ?_⟩
    · intro z
      rw [hZ]
      exact mem_zpowers_seven_action_iff hH hy hY f₁ z
    · intro z hz hp
      obtain ⟨v, hv⟩ := exists_zpowers_seven_conj_into_three hH hx hy f₁ hz hp
      exact ⟨⟨v.val, hZ.symm ▸ v.property⟩, (Subgroup.zpowers_le.mpr hfx) hv⟩

end Erdos1160

/-- info: 'Erdos1160.exists_twenty_one_action_range_predicate_to_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_twenty_one_action_range_predicate_to_nine
