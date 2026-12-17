module

public import Erdos1160.PrimeTriangularExtension
public import Mathlib.GroupTheory.Sylow
import Erdos1160.NormalizerSylowTwo
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Counting prime-index extensions within a prime-power group

A lift of a quotient generator determines an automorphism of the kernel
and a power in the kernel. The automorphism can be taken from a fixed
Sylow subgroup, and its power determines the kernel element up to the center.
-/

@[expose] public section

open CategoryTheory Subgroup MulAction
open scoped Pointwise

namespace Erdos1160

private theorem conjAct_inl_eq_conj {N E Q : Type} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (n : N) : S.conjAct (S.inl n) = MulAut.conj n := by
  ext m
  apply S.inl_injective
  rw [S.inl_conjAct_comm, MulAut.conj_apply, map_mul, map_mul, map_inv]

private theorem ker_conj_eq_center (N : Type) [Group N] :
    (MulAut.conj (G := N)).ker = center N := by
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · intro hx y
    have hy := DFunLike.congr_fun hx y
    change x * y * x⁻¹ = y at hy
    exact (mul_inv_eq_iff_eq_mul.mp hy).symm
  · intro hx
    apply MulEquiv.ext
    intro y
    change x * y * x⁻¹ = y
    rw [← hx y, mul_inv_cancel_right]

private theorem card_conj_fiber_le_center {N : Type} [Group N] [Finite N]
    (a : MulAut N) : Nat.card {n : N // MulAut.conj n = a} ≤ Nat.card (center N) := by
  by_cases h : Nonempty {n : N // MulAut.conj n = a}
  · obtain ⟨⟨n, rfl⟩⟩ := h
    change Nat.card ((MulAut.conj : N →* MulAut N) ⁻¹' {MulAut.conj n} : Set N) ≤ _
    rw [Nat.card_congr (MonoidHom.fiberEquivKer MulAut.conj n)]
    rw [ker_conj_eq_center]
  · let : IsEmpty {n : N // MulAut.conj n = a} := not_nonempty_iff.mp h
    simp

private theorem extension_equiv_of_eq_lift_power {N E E' Q : Type} [Group N] [Group E]
    [Group E'] [Group Q] [Finite E] [Finite E'] {p : ℕ} (hp : p.Prime)
    (hQ : Nat.card Q = p) {q : Q} (hq : zpowers q = ⊤)
    (S : GroupExtension N E Q) (T : GroupExtension N E' Q) {x : E} {y : E'} {u : N}
    (hx : S.rightHom x = q) (hy : T.rightHom y = q)
    (ha : S.conjAct x = T.conjAct y) (hpx : x ^ p = S.inl u) (hpy : y ^ p = T.inl u) :
    Nonempty (S.Equiv T) := by
  let q' : Fin 1 → Q := fun _ => q
  let x' : Fin 1 → E := fun _ => x
  let y' : Fin 1 → E' := fun _ => y
  have hgen : closure (Set.range q') = ⊤ := by
    rw [show Set.range q' = {q} by simp [q'], ← zpowers_eq_closure, hq]
  refine PrimePresentation.extension_equiv_of_triangular_pair hp.pos
    (by simpa only [pow_one] using hQ) S T q' hgen x' y' (fun _ => hx)
    (fun _ => hy) (fun _ => ha) ?_ ?_
  · intro j
    exact (le_sup_left : (S.inl.prod T.inl).range ≤ _) ⟨u, Prod.ext hpx.symm hpy.symm⟩
  · intro a b hab
    have := Fin.lt_def.mp hab
    have := a.isLt
    omega

private theorem gWith_prime_index_extension_le_of_actions {p r : ℕ} [Fact p.Prime]
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    (hN : Nat.card N = p ^ r) (hQ : Nat.card Q = p) (R : Sylow p (MulAut N))
    {A : Type} [Finite A] (act : A → MulAut N)
    (hact : ∀ a : R, ∃ v, ∃ n : N, (a : MulAut N) * MulAut.conj n = act v) :
    gWith (fun G => Nonempty (GroupExtension N G Q)) (Nat.card N * p) ≤
      Nat.card A * Nat.card (center N) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_of_prime_card hQ)
  have hqp : q ^ p = 1 := hQ ▸ pow_card_eq_one'
  let X := classesWith (fun G => Nonempty (GroupExtension N G Q)) (Nat.card N * p)
  have hrep (c : X) : ∃ G : FiniteGrp.{0}, Nat.card G = Nat.card N * p ∧ cls G = c.val ∧
      ∃ S : GroupExtension N G Q, ∃ x : G, ∃ a : A, ∃ u : N,
        S.rightHom x = q ∧ S.conjAct x = act a ∧ x ^ p = S.inl u := by
    obtain ⟨G, ⟨hG, ⟨S⟩⟩, hclass⟩ := c.property
    obtain ⟨x, hx⟩ := S.rightHom_surjective q
    have hGp : IsPGroup p G := IsPGroup.of_card (by rw [hG, hN, ← pow_succ])
    obtain ⟨k, hk⟩ := hGp x
    have ha : S.conjAct x ^ p ^ k = 1 := by rw [← map_pow, hk, map_one]
    have hz : IsPGroup p (zpowers (S.conjAct x)) := IsPGroup.of_card_dvd_pow (n := k) (by
      rw [Nat.card_zpowers]
      exact orderOf_dvd_of_pow_eq_one ha)
    obtain ⟨P, hP⟩ := hz.exists_le_sylow
    obtain ⟨e, he⟩ := exists_smul_eq (MulAut N) P R
    let T := changeKernel e⁻¹ S
    have haR : T.conjAct x ∈ (R : Subgroup (MulAut N)) := by
      change (changeKernel e⁻¹ S).conjAct x ∈ _
      rw [conjAct_changeKernel_eq, inv_inv]
      change MulAut.conj e (S.conjAct x) ∈ (R : Set (MulAut N))
      rw [← he, Sylow.coe_smul]
      exact Set.smul_mem_smul_set (hP (mem_zpowers (S.conjAct x)))
    obtain ⟨v, n, hv⟩ := hact ⟨T.conjAct x, haR⟩
    let y : G := x * T.inl n
    have hy : T.rightHom y = q := by
      rw [show y = x * T.inl n from rfl, map_mul, T.rightHom_inl, mul_one]
      exact hx
    have hya : T.conjAct y = act v := by
      simpa only [y, map_mul, conjAct_inl_eq_conj] using hv
    have hpow : y ^ p ∈ T.inl.range := by
      rw [T.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow, hy, hqp]
    obtain ⟨u, hu⟩ := hpow
    exact ⟨G, hG, hclass, T, y, v, u, hy, hya, hu.symm⟩
  choose G _ hclass S x a u hx ha hu using hrep
  let C (v : A) := {w : N // MulAut.conj w = act v ^ p}
  let code (c : X) : Σ v : A, C v :=
    ⟨a c, ⟨u c, by rw [← ha c, ← map_pow, hu c, conjAct_inl_eq_conj]⟩⟩
  have hinj : Function.Injective code := by
    intro c d h
    have ha' : act (a c) = act (a d) := congrArg (fun z : Σ v : A, C v => act z.1) h
    have hu' : u c = u d := congrArg (fun z : Σ v : A, C v => z.2.val) h
    have he := extension_equiv_of_eq_lift_power hp hQ hq (S c) (S d) (hx c) (hx d)
      ((ha c).trans (ha'.trans (ha d).symm)) (hu c) (hu'.symm ▸ hu d)
    apply Subtype.ext
    exact (hclass c).symm.trans (((cls_eq_iff _ _).2 ⟨he.some.toMulEquiv⟩).trans (hclass d))
  let : Fintype A := Fintype.ofFinite A
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Σ v : A, C v) := Nat.card_le_card_of_injective code hinj
    _ = ∑ v : A, Nat.card (C v) := Nat.card_sigma
    _ ≤ ∑ _v : A, Nat.card (center N) := Finset.sum_le_sum fun v _ =>
      card_conj_fiber_le_center (act v ^ p)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl

/-- Prime-power extensions with prime-order quotient have at most one central
kernel coordinate for each action in a fixed defining-prime Sylow subgroup. -/
theorem gWith_prime_index_extension_le {p r : ℕ} [Fact p.Prime]
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    (hN : Nat.card N = p ^ r) (hQ : Nat.card Q = p) (R : Sylow p (MulAut N)) :
    gWith (fun G => Nonempty (GroupExtension N G Q)) (Nat.card N * p) ≤
      Nat.card R * Nat.card (center N) :=
  gWith_prime_index_extension_le_of_actions N Q hN hQ R Subtype.val
    (fun a => ⟨a, 1, by simp⟩)

private theorem conj_range_normal (N : Type) [Group N] : (MulAut.conj (G := N)).range.Normal := by
  constructor
  intro v hv a
  obtain ⟨n, rfl⟩ := hv
  refine ⟨a n, ?_⟩
  ext x
  simp [MulAut.mul_apply, MulAut.conj_apply, MulAut.inv_apply, map_mul]

/-- Changing the lift by a kernel element allows one action representative
per coset of the inner automorphisms in the defining-prime Sylow subgroup. -/
theorem gWith_prime_index_extension_mul_card_le {p r : ℕ} [Fact p.Prime]
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    (hN : Nat.card N = p ^ r) (hQ : Nat.card Q = p) (R : Sylow p (MulAut N)) :
    gWith (fun G => Nonempty (GroupExtension N G Q)) (Nat.card N * p) * Nat.card N ≤
      Nat.card R * Nat.card (center N) ^ 2 := by
  let I := (MulAut.conj (G := N)).range
  let : I.Normal := conj_range_normal N
  have hI : IsPGroup p I := (IsPGroup.of_card hN).of_surjective
    (MulAut.conj (G := N)).rangeRestrict (MulAut.conj (G := N)).rangeRestrict_surjective
  have hIR : I ≤ R.toSubgroup := hI.le_sylow_of_normal R
  let K := I.subgroupOf R.toSubgroup
  let act : R ⧸ K → MulAut N := fun a => a.out.val
  have hact (a : R) : ∃ v, ∃ n : N, (a : MulAut N) * MulAut.conj n = act v := by
    obtain ⟨i, hi⟩ := QuotientGroup.mk_out_eq_mul K a
    have hi' : (i.val : MulAut N) ∈ I := i.property
    obtain ⟨n, hn⟩ := hi'
    refine ⟨QuotientGroup.mk a, n, ?_⟩
    rw [hn]
    exact (congrArg Subtype.val hi).symm
  have h := gWith_prime_index_extension_le_of_actions N Q hN hQ R act hact
  have hcard : Nat.card K * Nat.card (center N) = Nat.card N := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hIR).toEquiv, mul_comm]
    simpa only [ker_conj_eq_center] using Subgroup.card_ker_mul_card_range (MulAut.conj (G := N))
  calc
    _ ≤ (Nat.card (R ⧸ K) * Nat.card (center N)) * Nat.card N :=
      Nat.mul_le_mul_right _ h
    _ = (Nat.card K * Nat.card (R ⧸ K)) * (Nat.card (center N) * Nat.card (center N)) := by
      rw [← hcard]
      ac_rfl
    _ = _ := by
      change (Nat.card K * K.index) * _ = _
      rw [K.card_mul_index, pow_two]

end Erdos1160

/--
info: 'Erdos1160.gWith_prime_index_extension_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_prime_index_extension_le

/-- info: 'Erdos1160.gWith_prime_index_extension_mul_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_prime_index_extension_mul_card_le
