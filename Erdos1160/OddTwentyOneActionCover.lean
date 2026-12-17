module

public import Erdos1160.BinaryOddSylowAut
public import Erdos1160.FrattiniSylowThree
import all Erdos1160.OddFifteenActionCover
import Mathlib.Tactic.Group

/-!
# A cover for actions of groups of order twenty-one

The generator of order seven is normalized first. Its cyclic image is
the unique Sylow seven-subgroup of the image. A Sylow three-subgroup of
its normalizer then supplies the second generator, up to conjugation
by an element of that cyclic image.
-/

@[expose] public section

namespace Erdos1160

local instance oddTwentyOneActionCoverPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance oddTwentyOneActionCoverPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

variable {H M : Type*} [Group H] [Finite H] [Group M]

private theorem normal_zpowers_seven_of_card_twenty_one (hH : Nat.card H = 21)
    {y : H} (hy : orderOf y = 7) : (Subgroup.zpowers y).Normal := by
  let Y : Sylow 7 H := Sylow.ofCard (Subgroup.zpowers y) (by
    rw [Nat.card_zpowers, hy, hH]; decide +kernel)
  have hi : Y.index = 3 := by
    have h := (Subgroup.zpowers y).card_mul_index
    rw [Nat.card_zpowers, hy, hH] at h
    change (Subgroup.zpowers y).index = 3
    omega
  have hd : Nat.card (Sylow 7 H) ∣ 3 := hi ▸ Y.card_dvd_index
  have hc : Nat.card (Sylow 7 H) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact h
    · exact ((by decide : ¬ (3 : ℕ) ≡ 1 [MOD 7]) (h ▸ card_sylow_modEq_one 7 H)).elim
  let : Subsingleton (Sylow 7 H) := Finite.card_le_one_iff_subsingleton.mp hc.le
  exact Y.normal_of_subsingleton

omit [Finite H] in
private theorem exists_preimage_pow_eq_one_of_card_twenty_one (hH : Nat.card H = 21)
    {p k : ℕ} (hdiv : 21 ∣ k * p) (hmod : k % p = 1) (f : H →* M)
    {z : M} (hz : z ∈ f.range) (hp : z ^ p = 1) :
    ∃ v : H, f v = z ∧ v ^ p = 1 := by
  obtain ⟨t, rfl⟩ := hz
  refine ⟨t ^ k, ?_, ?_⟩
  · rw [map_pow, ← pow_mod_orderOf (f t) k,
      ← Nat.mod_mod_of_dvd k (orderOf_dvd_iff_pow_eq_one.mpr hp), hmod, pow_mod_orderOf, pow_one]
  · rw [← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard t).trans (hH.symm ▸ hdiv))

private theorem mem_zpowers_seven_action_iff (hH : Nat.card H = 21)
    {y : H} (hy : orderOf y = 7) (hY : (Subgroup.zpowers y).Normal) (f : H →* M) (z : M) :
    z ∈ Subgroup.zpowers (f y) ↔ z ∈ f.range ∧ z ^ 7 = 1 := by
  constructor
  · intro hz
    have hfy : (f y) ^ 7 = 1 := by rw [← map_pow, ← hy, pow_orderOf_eq_one, map_one]
    have hcard : Nat.card (Subgroup.zpowers (f y)) ∣ 7 := by
      rw [Nat.card_zpowers]
      exact orderOf_dvd_iff_pow_eq_one.mpr hfy
    have hm : f y ∈ f.range := ⟨y, rfl⟩
    exact ⟨(Subgroup.zpowers_le.mpr hm) hz,
      orderOf_dvd_iff_pow_eq_one.mp (((Subgroup.zpowers (f y)).orderOf_dvd_natCard hz).trans hcard)⟩
  · rintro ⟨hz, hz7⟩
    obtain ⟨v, hv, hv7⟩ := exists_preimage_pow_eq_one_of_card_twenty_one
      (p := 7) (k := 15) hH (by decide) (by decide) f hz hz7
    let Y : Sylow 7 H := Sylow.ofCard (Subgroup.zpowers y) (by
      rw [Nat.card_zpowers, hy, hH]; decide +kernel)
    let : Unique (Sylow 7 H) := Sylow.unique_of_normal Y hY
    have hV : IsPGroup 7 (Subgroup.zpowers v) := IsPGroup.of_card_dvd_pow (n := 1) (by
      rw [Nat.card_zpowers, pow_one]
      exact orderOf_dvd_iff_pow_eq_one.mpr hv7)
    obtain ⟨V, hV⟩ := hV.exists_le_sylow
    have he : V = Y := Subsingleton.elim _ _
    have hvY : v ∈ Subgroup.zpowers y := (he ▸ hV) (Subgroup.mem_zpowers v)
    rw [← MonoidHom.map_zpowers]
    exact ⟨v, hvY, hv⟩

private theorem exists_zpowers_seven_conj_into_three (hH : Nat.card H = 21)
    {x y : H} (hx : orderOf x = 3) (hy : orderOf y = 7) (f : H →* M)
    {z : M} (hz : z ∈ f.range) (hz3 : z ^ 3 = 1) :
    ∃ v : Subgroup.zpowers (f y), MulAut.conj (v : M) z ∈ Subgroup.zpowers (f x) := by
  obtain ⟨w, hw, hw3⟩ := exists_preimage_pow_eq_one_of_card_twenty_one
    (p := 3) (k := 7) hH (by decide) (by decide) f hz hz3
  let P : Sylow 3 H := Sylow.ofCard (Subgroup.zpowers x) (by
    rw [Nat.card_zpowers, hx, hH]; decide +kernel)
  obtain ⟨a, ha⟩ := exists_conj_mem_sylow_of_pow_eq_one P hw3
  have hcomp : (Subgroup.zpowers x).IsComplement' (Subgroup.zpowers y) :=
    Subgroup.isComplement'_of_coprime
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy, hH])
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy]; decide)
  obtain ⟨⟨b, c⟩, hab⟩ := hcomp.2 a
  change (b : H) * (c : H) = a at hab
  have hb : (b : H)⁻¹ * MulAut.conj a w * b ∈ Subgroup.zpowers x :=
    P.toSubgroup.mul_mem (P.toSubgroup.mul_mem (P.toSubgroup.inv_mem b.property) ha) b.property
  have he : (b : H)⁻¹ * MulAut.conj a w * b = MulAut.conj (c : H) w := by
    rw [← hab, MulAut.conj_apply, MulAut.conj_apply]
    group
  rw [he] at hb
  have hc : f c ∈ Subgroup.zpowers (f y) := by
    rw [← MonoidHom.map_zpowers]
    exact Subgroup.mem_map_of_mem f c.property
  refine ⟨⟨f c, hc⟩, ?_⟩
  change MulAut.conj (f c) z ∈ Subgroup.zpowers (f x)
  have hm : f (MulAut.conj (c : H) w) ∈ Subgroup.zpowers (f x) := by
    rw [← MonoidHom.map_zpowers]
    exact Subgroup.mem_map_of_mem f hb
  simpa only [MulAut.conj_apply, map_mul, map_inv, hw] using hm

/-- Normalize the action of an order-twenty-one group into a family
defined by its image. The normalized seven-generator, a conjugator in
its cyclic subgroup, and the normalized three-generator serve as codes. -/
theorem exists_odd_twenty_one_action_range_predicate {N : Type*} {H : Type}
    [Group N] [Finite N] [Group H] [Finite H] {r : ℕ}
    (hN : Nat.card N = 2 ^ r) (hH : Nat.card H = 21) :
    ∃ A : Subgroup (MulAut N) → Prop,
      Nat.card {f : H →* MulAut N // A f.range} ≤ 2 ^ (4 * r + 3) ∧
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
    have hU : Nat.card U ≤ 4 ^ r :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
        (card_sylow_odd_prime_mulAut_le_four_pow (by decide) hN R)
    have hZ (w : U) : Nat.card (Z w) ≤ 7 := by
      change Nat.card (Subgroup.zpowers (w : M)) ≤ 7
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr w.property)
    have hB (w : U) : Nat.card (B (Z w)) ≤ 3 ^ r := by
      obtain ⟨S, hS⟩ := ((T (Z w)).isPGroup'.map (C (Z w)).subtype).exists_le_sylow
      exact (Subgroup.card_le_of_le hS).trans (card_sylow_three_mulAut_le_three_pow hN S)
    let : Fintype U := Fintype.ofFinite U
    calc
      Nat.card X ≤ Nat.card (Σ w : U, Z w × B (Z w)) := Nat.card_le_card_of_injective code hcode
      _ = ∑ w : U, Nat.card (Z w) * Nat.card (B (Z w)) := by simp [Nat.card_sigma]
      _ ≤ ∑ _w : U, 7 * 3 ^ r := Finset.sum_le_sum fun w _ => Nat.mul_le_mul (hZ w) (hB w)
      _ ≤ 4 ^ r * (7 * 3 ^ r) := by
        simpa [← Nat.card_eq_fintype_card] using Nat.mul_le_mul_right (7 * 3 ^ r) hU
      _ ≤ 4 ^ r * (8 * 4 ^ r) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _))
      _ = 2 ^ (2 * r) * (2 ^ 3 * 2 ^ (2 * r)) := by
        simp only [show (4 : ℕ) = 2 ^ 2 by decide, show (8 : ℕ) = 2 ^ 3 by decide, pow_mul]
      _ = 2 ^ (4 * r + 3) := by
        rw [← pow_add, ← pow_add, show 2 * r + (3 + 2 * r) = 4 * r + 3 by omega]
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

/-- info: 'Erdos1160.exists_odd_twenty_one_action_range_predicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_twenty_one_action_range_predicate
