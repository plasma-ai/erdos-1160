module

public import Erdos1160.FrattiniSylowThree
public import Erdos1160.FiveSylowFrattini
import Erdos1160.PrimeSquareAndFifteen
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# A cover for actions of groups of order fifteen
-/

@[expose] public section

open MulAction

namespace Erdos1160

private theorem isCyclic_of_card_fifteen {H : Type} [Group H] [Finite H] (hH : Nat.card H = 15) :
    IsCyclic H := by
  let A := FiniteGrp.of H
  let B := FiniteGrp.of (Multiplicative (ZMod 15))
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 15}
  have hB : Nat.card B = 15 := by
    change Nat.card (Multiplicative (ZMod 15)) = 15
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let x : X := ⟨cls A, ⟨A, hH, rfl⟩⟩
  let y : X := ⟨cls B, ⟨B, hB, rfl⟩⟩
  let : Finite X := (classes_finite 15).to_subtype
  let : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp (by change g 15 ≤ 1; rw [g_fifteen])
  have hxy : cls A = cls B := congrArg Subtype.val (Subsingleton.elim x y)
  obtain ⟨e⟩ := (cls_eq_iff A B).mp hxy
  let : IsCyclic B := inferInstanceAs (IsCyclic (Multiplicative (ZMod 15)))
  exact isCyclic_of_surjective e.symm e.symm.surjective

/-- Conjugate a prime-order element into a fixed Sylow subgroup. -/
private theorem exists_conj_mem_sylow_of_pow_eq_one {M : Type*} [Group M] [Finite M]
    {p : ℕ} [Fact p.Prime] (R : Sylow p M) {x : M} (hx : x ^ p = 1) :
    ∃ a : M, MulAut.conj a x ∈ (R : Subgroup M) := by
  have hp : IsPGroup p (Subgroup.zpowers x) := by
    rcases (Nat.dvd_prime Fact.out).mp (orderOf_dvd_iff_pow_eq_one.mpr hx) with h | h
    · exact IsPGroup.of_card (n := 0) (by rw [Nat.card_zpowers, h, pow_zero])
    · exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h, pow_one])
  obtain ⟨S, hS⟩ := hp.exists_le_sylow
  obtain ⟨a, ha⟩ := exists_smul_eq M S R
  have ha' := congrArg Sylow.toSubgroup ha
  refine ⟨a, ?_⟩
  rw [← ha']
  exact Subgroup.mem_map.mpr ⟨x, hS (Subgroup.mem_zpowers x), rfl⟩

private theorem mem_action_zpowers_of_pow_eq_one {H M : Type*} [Group H] [Group M]
    [Finite H] [IsCyclic H] {p m : ℕ} {x : H} (hx : orderOf x = p)
    (hdiv : Nat.card H ∣ m * p) (hmod : m % p = 1) (f : H →* M) {z : M}
    (hz : z ∈ f.range) (hp : z ^ p = 1) : z ∈ Subgroup.zpowers (f x) := by
  obtain ⟨t, rfl⟩ := hz
  have hpow : (t ^ m) ^ p = 1 := by
    rw [← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard t).trans hdiv)
  have hle : Subgroup.zpowers (t ^ m) ≤ Subgroup.zpowers x := by
    apply IsCyclic.subgroup_le_iff_card_dvd.mpr
    rw [Nat.card_zpowers, Nat.card_zpowers, hx]
    exact orderOf_dvd_iff_pow_eq_one.mpr hpow
  have he : f (t ^ m) = f t := by
    rw [map_pow, ← pow_mod_orderOf (f t) m,
      ← Nat.mod_mod_of_dvd m (orderOf_dvd_iff_pow_eq_one.mpr hp), hmod, pow_mod_orderOf, pow_one]
  rw [← MonoidHom.map_zpowers f]
  exact ⟨t ^ m, hle (Subgroup.mem_zpowers _), he⟩

private theorem card_sylow_five_mulAut_le_two_pow {N : Type*} [Group N] [Finite N]
    {n : ℕ} (hN : Nat.card N = 2 ^ n) (S : Sylow 5 (MulAut N)) : Nat.card S ≤ 2 ^ n := by
  have hP : IsPGroup 2 N := IsPGroup.of_card hN
  have hd := (frattini N).card_quotient_dvd_card
  rw [card_frattini_quotient_two_pow_rank hP, hN] at hd
  have hr := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hd
  exact (card_sylow_five_mulAut_of_isPGroup_two_le hP S).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- The action cover is stable under replacing a homomorphism by another with
the same image. The two prime-order parts are normalized in succession. -/
theorem exists_odd_fifteen_action_range_predicate {N : Type*} {H : Type} [Group N] [Finite N]
    [Group H] [Finite H] {n : ℕ} (hN : Nat.card N = 2 ^ n) (hH : Nat.card H = 15) :
    ∃ A : Subgroup (MulAut N) → Prop,
      Nat.card {f : H →* MulAut N // A f.range} ≤ 2 ^ (3 * n + 2) ∧
      ∀ f : H →* MulAut N, ∃ a : MulAut N, A (((MulAut.conj a).toMonoidHom.comp f).range) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : IsCyclic H := isCyclic_of_card_fifteen hH
  let M := MulAut N
  let : Finite M :=
    Finite.of_injective (fun a : M => (a : N → N)) DFunLike.coe_injective
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [hH]; decide)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 (by rw [hH]; decide)
  have hgen : Subgroup.closure ({x, y} : Set H) = ⊤ := by
    let L := Subgroup.closure ({x, y} : Set H)
    have hxL : Subgroup.zpowers x ≤ L := Subgroup.zpowers_le.mpr <| Subgroup.subset_closure (by simp)
    have hyL : Subgroup.zpowers y ≤ L := Subgroup.zpowers_le.mpr <| Subgroup.subset_closure (by simp)
    have hd := Nat.lcm_dvd (Subgroup.card_dvd_of_le hxL) (Subgroup.card_dvd_of_le hyL)
    rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy] at hd
    exact Subgroup.eq_top_of_le_card L (hH ▸ Nat.le_of_dvd Nat.card_pos hd)
  have hx₃ : x ^ 3 = 1 := hx ▸ pow_orderOf_eq_one x
  have hy₅ : y ^ 5 = 1 := hy ▸ pow_orderOf_eq_one y
  let R : Sylow 3 M := Classical.choice Sylow.nonempty
  let U := {u : R // (u : M) ^ 3 = 1}
  let C (u : U) := Subgroup.centralizer ({(u : M)} : Set M)
  let T (u : U) : Sylow 5 (C u) := Classical.choice Sylow.nonempty
  let B (u : U) : Subgroup M := (T u : Subgroup (C u)).map (C u).subtype
  let Z (u : U) := Subgroup.zpowers (u : M)
  let A (I : Subgroup M) : Prop := ∃ u : U,
    (∀ z ∈ I, z ^ 3 = 1 → z ∈ Z u) ∧ (∀ z ∈ I, z ^ 5 = 1 → z ∈ B u)
  refine ⟨A, ?_, ?_⟩
  · let X := {f : H →* M // A f.range}
    let u (f : X) : U := f.property.choose
    let code (f : X) : Σ w : U, Z w × B w :=
      ⟨u f, ⟨f.val x, f.property.choose_spec.1 (f.val x) ⟨x, rfl⟩ (by simp [← map_pow, hx₃])⟩,
        ⟨f.val y, f.property.choose_spec.2 (f.val y) ⟨y, rfl⟩ (by simp [← map_pow, hy₅])⟩⟩
    have hcode : Function.Injective code := by
      intro f g h
      apply Subtype.ext
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro z hz
      rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
      · exact congrArg (fun t : Σ w : U, Z w × B w => (t.2.1 : M)) h
      · exact congrArg (fun t : Σ w : U, Z w × B w => (t.2.2 : M)) h
    have hU : Nat.card U ≤ 3 ^ n :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
        (card_sylow_three_mulAut_le_three_pow hN R)
    have hZ (w : U) : Nat.card (Z w) ≤ 3 := by
      change Nat.card (Subgroup.zpowers (w : M)) ≤ 3
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr w.property)
    have hB (w : U) : Nat.card (B w) ≤ 2 ^ n := by
      obtain ⟨S, hS⟩ := ((T w).isPGroup'.map (C w).subtype).exists_le_sylow
      exact (Subgroup.card_le_of_le hS).trans (card_sylow_five_mulAut_le_two_pow hN S)
    let : Fintype U := Fintype.ofFinite U
    calc
      Nat.card X ≤ Nat.card (Σ w : U, Z w × B w) := Nat.card_le_card_of_injective code hcode
      _ = ∑ w : U, Nat.card (Z w) * Nat.card (B w) := by simp [Nat.card_sigma]
      _ ≤ ∑ _w : U, 3 * 2 ^ n := Finset.sum_le_sum fun w _ => Nat.mul_le_mul (hZ w) (hB w)
      _ ≤ 3 ^ n * (3 * 2 ^ n) := by
        simpa [← Nat.card_eq_fintype_card] using Nat.mul_le_mul_right (3 * 2 ^ n) hU
      _ ≤ 4 ^ n * (4 * 2 ^ n) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.mul_le_mul_right _ (by decide))
      _ = 2 ^ (3 * n + 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
  · intro f
    obtain ⟨a, ha⟩ := exists_conj_mem_sylow_of_pow_eq_one R
      (x := f x) (by rw [← map_pow, hx₃, map_one])
    let f₀ := (MulAut.conj a).toMonoidHom.comp f
    let u : U := ⟨⟨f₀ x, ha⟩, by rw [← map_pow, hx₃, map_one]⟩
    have hcomm : (f₀ x) * (f₀ y) = (f₀ y) * (f₀ x) := by
      rw [← map_mul, ← map_mul, mul_comm' x y]
    have hyC : f₀ y ∈ C u := Subgroup.mem_centralizer_singleton_iff.mpr hcomm.symm
    let y₀ : C u := ⟨f₀ y, hyC⟩
    have hy₀ : y₀ ^ 5 = 1 := Subtype.ext (by change (f₀ y) ^ 5 = 1; rw [← map_pow, hy₅, map_one])
    obtain ⟨c, hc⟩ := exists_conj_mem_sylow_of_pow_eq_one (T u) hy₀
    let f₁ := (MulAut.conj (c : M)).toMonoidHom.comp f₀
    have hfx : f₁ x = (u : M) := by
      have hc' : (c : M) * f₀ x = f₀ x * (c : M) :=
        Subgroup.mem_centralizer_singleton_iff.mp c.property
      change (c : M) * f₀ x * (c : M)⁻¹ = f₀ x
      rw [hc', mul_assoc, mul_inv_cancel, mul_one]
    have hfy : f₁ y ∈ B u := ⟨MulAut.conj c y₀, hc, rfl⟩
    refine ⟨(c : M) * a, ?_⟩
    have heq : (MulAut.conj ((c : M) * a)).toMonoidHom.comp f = f₁ := by
      apply MonoidHom.ext
      intro z
      change MulAut.conj ((c : M) * a) (f z) = MulAut.conj (c : M) (MulAut.conj a (f z))
      simp only [map_mul, MulAut.mul_apply]
    rw [heq]
    refine ⟨u, ?_, ?_⟩
    · intro z hz hp
      have hm := mem_action_zpowers_of_pow_eq_one (m := 10) hx
        (by rw [hH]; decide) (by decide) f₁ hz hp
      rwa [hfx] at hm
    · intro z hz hp
      exact (Subgroup.zpowers_le.mpr hfy) <| mem_action_zpowers_of_pow_eq_one (m := 6) hy
        (by rw [hH]; decide) (by decide) f₁ hz hp

end Erdos1160

/-- info: 'Erdos1160.exists_odd_fifteen_action_range_predicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_fifteen_action_range_predicate
