module

public import Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.PrimeSquareAutOrder
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order3960RadicalQuotients
import all Erdos1160.RepeatedPrimeCycleNormalizer
import Erdos1160.SimpleAbelianSylowTransfer
import Mathlib.GroupTheory.Perm.Option

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- The actual Sylow count gives a faithful action whose degree is an index divisor. -/
theorem cross_sylow_count {G : Type} [Group G] [Finite G] [IsSimpleGroup G] {p m : ℕ}
    [Fact p.Prime] (P : Sylow p G) (hd : p ∣ Nat.card G) (hns : ¬ Group.IsSolvable G)
    (hi : P.index = m) :
    let r := Nat.card (Sylow p G)
    r ∈ m.divisors ∧ 1 < r ∧ r ≡ 1 [MOD p] ∧ Nat.card G ∣ r.factorial := by
  let N := normalizer (P : Set G)
  have hn : N ≠ ⊤ := by
    intro ht
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp ht
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup).elim
      (P.ne_bot_of_dvd_card hd) (sylow_ne_top_of_not_solvable hns P)
  have hr : 1 < Nat.card (Sylow p G) := P.card_eq_index_normalizer ▸ one_lt_index_of_ne_top hn
  refine ⟨Nat.mem_divisors.mpr ⟨hi ▸ P.card_dvd_index, hi ▸ P.toSubgroup.index_ne_zero_of_finite⟩,
    hr, card_sylow_modEq_one p G, ?_⟩
  simpa only [Nat.card_perm] using card_dvd_of_injective _ (injective_sylow_action_of_simple hr)

/-- For an abelian Sylow subgroup of order `p²`, the complement and a linear group
have a common prime divisor in the actual normalizer. -/
theorem actual_prime_square_normalizer_not_coprime {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p m : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p ^ 2) (hi : P.index = m)
    (hns : ¬ Group.IsSolvable G) :
    ¬ (m / Nat.card (Sylow p G)).Coprime ((p ^ 2 - 1) * (p ^ 2 - p)) := by
  intro hcop
  let d := Nat.card (Sylow p G)
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP
  have hmul : (P : Subgroup G).relIndex N * d = m := by
    rw [show d = N.index from P.card_eq_index_normalizer]
    exact (relIndex_mul_index (show (P : Subgroup G) ≤ N from le_normalizer)).trans hi
  have hau : C.relIndex N ∣ Nat.card (MulAut P) := by
    have h := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rwa [normalizerMonoidHom_ker, ← index, ← relIndex] at h
  have hrel : C.relIndex N ∣ m / d := by
    rw [← hmul, Nat.mul_div_cancel _ (Nat.card_pos : 0 < Nat.card (Sylow p G))]
    exact relIndex_dvd_of_le_left N P.le_centralizer
  have hc : N ≤ C := relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes hcop hrel
    (hau.trans (card_mulAut_prime_square_dvd (Fact.out : p.Prime) hP)))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) p
    (hP.symm ▸ dvd_pow_self p (by decide : 2 ≠ 0))
  have hzc : (z : G) ∈ centralizer (N : Set G) := fun x hx =>
    (Subgroup.mem_centralizer_iff.mp (hc hx) z z.property).symm
  have hz1 : z = 1 := Subtype.ext (eq_one_of_centralizes_abelian_sylow_normalizer P
    (sylow_ne_top_of_not_solvable hns P) z.property hzc)
  exact (Fact.out : p.Prime).ne_one (hz.symm.trans (hz1 ▸ orderOf_one))

/-- When a Sylow action has degree `k*p` and no point stabilizer meets a prime-order
Sylow `p`-subgroup, its normalizer embeds in the even half of the cycle normalizer. -/
theorem two_mul_normalizer_dvd_of_free_cross_sylow {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p q k : ℕ} [Fact p.Prime] [Fact q.Prime] (P : Sylow p G) (hP : Nat.card P = p)
    (hk : 1 < k) (hG : 2 < Nat.card G) (hd : Nat.card (Sylow q G) = k * p)
    (hfree : ∀ Q : Sylow q G, ¬ p ∣ Nat.card (normalizer (Q : Set G))) :
    Nat.card (normalizer (P : Set G)) * 2 ∣ p ^ k * k.factorial * (p - 1) := by
  classical
  let X := Sylow q G
  let : Fintype X := Fintype.ofFinite X
  let u := MulAction.toPermHom G X
  have hu : Function.Injective u := injective_sylow_action_of_simple (by
    rw [hd]; exact (Nat.le_mul_of_pos_right k (Fact.out : p.Prime).pos).trans_lt' hk)
  let f : G →* Perm (Option X) := {
    toFun := fun g => (u g).optionCongr
    map_one' := by simp
    map_mul' := by intro a b; ext (_ | i) <;> simp [Perm.mul_apply] }
  have hf : Function.Injective f := fun _ _ h => hu (Equiv.optionCongr_injective h)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [hP])
  have hz' : orderOf (z : G) = p := (Subgroup.orderOf_coe z).trans hz
  have hzp : zpowers (z : G) = P.toSubgroup := eq_of_le_of_card_ge
    (zpowers_le.mpr z.property) (by rw [Nat.card_zpowers, hz', hP])
  let s := f z
  have hord : orderOf s = p := (orderOf_injective f hf _).trans hz'
  have hone : Function.fixedPoints s = {none} := by
    ext a
    cases a with
    | none => simp [s, f, Function.fixedPoints, Function.IsFixedPt]
    | some i =>
      change (some ((z : G) • i) = some i) ↔ _
      simp only [Option.some.injEq, Set.mem_singleton_iff, reduceCtorEq, iff_false]
      intro he
      exact hfree i (hz' ▸ (normalizer (i : Set G)).orderOf_dvd_natCard (Sylow.smul_eq_iff_mem_normalizer.mp he))
  let H := normalizer (P : Set G)
  let C := zpowers s
  let N := normalizer (C : Set (Perm (Option X)))
  have hmap : P.toSubgroup.map f = C := (congrArg (Subgroup.map f) hzp.symm).trans (MonoidHom.map_zpowers f _)
  have hsub : H.map f ≤ N := by
    change H.map f ≤ normalizer (C : Set (Perm (Option X)))
    rw [← hmap]
    exact Subgroup.le_normalizer_map f
  let S := H.map f
  let v := Perm.sign.comp N.subtype
  have hle : S.subgroupOf N ≤ v.ker := by
    intro y hy
    obtain ⟨x, _, he⟩ := (show (y : Perm (Option X)) ∈ S from hy)
    apply MonoidHom.mem_ker.mpr
    change Perm.sign (y : Perm (Option X)) = 1
    rw [← he]
    exact sign_eq_one_of_simple_of_two_lt_card hG f x
  have hdiv := Subgroup.card_dvd_of_le hle
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hsub).toEquiv,
    show Nat.card S = Nat.card H from Subgroup.card_map_of_injective hf] at hdiv
  exact (Nat.mul_dvd_mul hdiv (dvd_refl 2)).trans (repeated_prime_cycles_normalizer s hord hk
    (by rw [Fintype.card_option, ← Nat.card_eq_fintype_card, hd]) (by rw [hone]; simp))

end Erdos1160
