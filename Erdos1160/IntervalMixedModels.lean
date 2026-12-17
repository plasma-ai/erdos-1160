module

public import Erdos1160.FifteenSylowDegreeCounts
public import Erdos1160.PrimeOrderPermutationImages
public import Erdos1160.OddThreeCoreSquareRemainder
public import Erdos1160.PrimePowerSubgroupMarks

/-!
# Counting a Sylow subgroup and two elements of prescribed orders

An element of order one denotes the identity when the first element suffices.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.SylowPartners

def Model (p a q r d : ℕ) (G : FiniteGrp.{0}) : Prop :=
  (∃ f : G →* Perm (Fin d), Function.Injective f) ∧
    ∃ (P : Sylow p G) (x y : G), Nat.card P = p ^ a ∧ orderOf x = q ∧ orderOf y = r ∧
      (P.toSubgroup ⊔ zpowers x) ⊔ zpowers y = ⊤

/-- Count chains of subgroups of successive index two down to order `2 ^ a`. -/
def binaryMarks (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ (a + k + 1) * binaryMarks a k

theorem binary_bound {a k : ℕ} (T : Type) [Group T] [Finite T]
    (ht : Nat.card T = 2 ^ (a + k)) :
    Nat.card {U : Subgroup T // Nat.card U = 2 ^ a} ≤ binaryMarks a k := by
  induction k generalizing T with
  | zero => exact card_subgroups_full_order_le_one T ht
  | succ k ih =>
    have hmin : (2 ^ (a + k + 1) : ℕ).minFac = 2 :=
      (Nat.minFac_eq_two_iff _).mpr (dvd_pow_self 2 (Nat.succ_ne_zero _))
    simpa only [Nat.reduceSub, Nat.div_one, binaryMarks] using
      card_subgroups_prime_power_step_le Nat.prime_two (Nat.le_add_right a k) hmin
        (M := binaryMarks a k) (fun S _ _ he => ih S he) T ht

def marks (p a d : ℕ) : ℕ :=
  if p = 2 then binaryMarks a (d.factorial.factorization 2 - a) else
  2 * (p ^ (d.factorial.factorization p - a)) ^ a

def price (p a q r d : ℕ) : ℕ :=
  marks p a d * primeOrderPermutationCount d q *
    (if r = 1 then 1 else primeOrderPermutationCount d r)

private theorem mark_bound {p a d : ℕ} (hp : p.Prime)
    (ha : a ≤ d.factorial.factorization p) (V : Sylow p (Perm (Fin d))) :
    Nat.card {U : Subgroup V // Nat.card U = p ^ a} ≤ marks p a d := by
  let : Fact p.Prime := ⟨hp⟩
  unfold marks
  split
  · next he =>
    subst p
    apply binary_bound
    rw [V.card_eq_multiplicity, Nat.card_perm, Nat.card_fin, Nat.add_sub_of_le ha]
  · next he =>
    have ho := hp.two_le
    apply card_subgroups_odd_prime_power_le hp (by omega)
    rw [V.card_eq_multiplicity, Nat.card_perm, Nat.card_fin, ← pow_add, Nat.add_sub_of_le ha]

theorem model_le {n p a q r d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r = 1 ∨ r.Prime) (ha : a ≤ d.factorial.factorization p) :
    gWith (Model p a q r d) n ≤ price p a q r d := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let A := Perm (Fin d)
  let V : Sylow p A := default
  let M := {U : Subgroup V // Nat.card U = p ^ a}
  let X := {x : A // orderOf x = q}
  let Y := {y : A // orderOf y = r}
  let model (z : (M × X) × Y) :=
    cls (FiniteGrp.of ↥((z.1.1.val.map V.toSubgroup.subtype ⊔ zpowers z.1.2.val) ⊔
      zpowers z.2.val))
  have hsub : classesWith (Model p a q r d) n ⊆ Set.range model := by
    rintro _ ⟨G, ⟨_, ⟨f, hf⟩, P, x, y, hP, hx, hy, htop⟩, rfl⟩
    obtain ⟨U, hU⟩ := (P.isPGroup'.map f).exists_le_sylow
    obtain ⟨v, hv⟩ := MulAction.exists_smul_eq A U V
    let j := (MulAut.conj v).toMonoidHom.comp f
    have hj : Function.Injective j := (MulAut.conj v).injective.comp hf
    let W := P.toSubgroup.map j
    have hWV : W ≤ V.toSubgroup := by
      rw [← hv]
      change P.toSubgroup.map ((MulAut.conj v).toMonoidHom.comp f) ≤
        U.toSubgroup.map (MulAut.conj v).toMonoidHom
      rw [← Subgroup.map_map]
      exact Subgroup.map_mono hU
    let T := W.subgroupOf V.toSubgroup
    have hT : Nat.card T = p ^ a := (Nat.card_congr (subgroupOfEquivOfLe hWV).toEquiv).trans
      ((card_map_of_injective hj).trans hP)
    let b : M := ⟨T, hT⟩
    let u : X := ⟨j x, (orderOf_injective j hj x).trans hx⟩
    let w : Y := ⟨j y, (orderOf_injective j hj y).trans hy⟩
    have hm := congrArg (Subgroup.map j) htop
    have hw : P.toSubgroup.map j = b.val.map V.toSubgroup.subtype :=
      (map_subgroupOf_eq_of_le hWV).symm
    rw [Subgroup.map_sup, Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers,
      hw, ← MonoidHom.range_eq_map] at hm
    exact ⟨((b, u), w), ((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hj).trans
      (MulEquiv.subgroupCongr hm.symm)⟩).symm⟩
  have hY : Nat.card Y ≤ if r = 1 then 1 else primeOrderPermutationCount d r := by
    split
    · next he =>
      apply Finite.card_le_one_iff_subsingleton.mpr
      exact ⟨fun u v => Subtype.ext ((orderOf_eq_one_iff.mp (u.property.trans he)).trans
        (orderOf_eq_one_iff.mp (v.property.trans he)).symm)⟩
    · next he => exact card_prime_order_permutations_le d (hr.resolve_left he)
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ Nat.card ((M × X) × Y) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ _ := by
      rw [Nat.card_prod, Nat.card_prod]
      exact Nat.mul_le_mul (Nat.mul_le_mul (mark_bound hp ha V)
        (card_prime_order_permutations_le d hq)) hY

end Erdos1160.SylowPartners

/-- info: 'Erdos1160.SylowPartners.model_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SylowPartners.model_le
