module

public import Erdos1160.Order792Sylow
import Erdos1160.FourSylowThree
import Erdos1160.SylowCore

/-!
# A normal prime subgroup from a Sylow action of degree one more than the prime

In the nontrivial action the image of a point stabilizer has order dividing
`p * (p - 1)`. This restricts the action kernel independently of solvability.
-/

public section

open Equiv Subgroup

namespace Erdos1160

/-- The kernel of the action on Sylow subgroups of prime order divides the
point stabilizer order, and the quotient of those orders divides a permutation normalizer bound. -/
theorem sylow_prime_action_kernel_divisors {G : Type} [Group G] [Finite G] {p d a b : ℕ}
    [Fact p.Prime] (P : Sylow p G) (hP : ∀ Q : Sylow p G, Nat.card Q = p)
    (h : Nat.card (Sylow p G) = d) (hd : 1 < d) (ha : a * d = Nat.card G)
    (hbound : ∀ s : Perm (Sylow p G), orderOf s = p → Nat.card (Function.fixedPoints s) = 1 →
      Nat.card (normalizer ((zpowers s : Subgroup (Perm (Sylow p G))) : Set (Perm (Sylow p G)))) ∣ b) :
    let K := (MulAction.toPermHom G (Sylow p G)).ker
    Nat.card K ∈ a.divisors ∧ ¬ p ∣ Nat.card K ∧ a / Nat.card K ∣ b := by
  classical
  let X := Sylow p G
  let f := MulAction.toPermHom G X
  let H := normalizer (P : Set G)
  let S := H.map f
  have hH : Nat.card H = a := by
    have hh := H.card_mul_index
    rw [show H.index = d from P.card_eq_index_normalizer.symm.trans h, ← ha] at hh
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) hh
  have hKH : f.ker ≤ H := by
    intro x hx
    exact Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun v : Perm X => v P) (MonoidHom.mem_ker.mp hx))
  have hnot : ¬ p ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime hP (h.symm ▸ hd)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [hP P])
  have hz' : orderOf (z : G) = p := (Subgroup.orderOf_coe z).trans hz
  have hzP : zpowers (z : G) = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', hP P]
  have hfz : f z ≠ 1 := by
    intro he
    let u : f.ker := ⟨z, MonoidHom.mem_ker.mpr he⟩
    have hu : orderOf u = p := (Subgroup.orderOf_coe u).symm.trans hz'
    exact hnot (hu ▸ orderOf_dvd_natCard u)
  have hzpow : (f z) ^ p = 1 := by
    rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp hz'.dvd, map_one]
  have hfz' := orderOf_eq_prime hzpow hfz
  let C := (P : Subgroup G).map f
  have hC : C = zpowers (f z) :=
    (congrArg (Subgroup.map f) hzP.symm).trans (MonoidHom.map_zpowers f _)
  have hfix : Function.fixedPoints (f z) = {P} := by
    ext Q
    change (z : G) • Q = Q ↔ Q = P
    constructor
    · intro h
      have hle : (P : Subgroup G) ≤ normalizer (Q : Set G) := by
        rw [← hzP]
        exact zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp h)
      have he := P.isPGroup'.inf_normalizer_sylow Q
      rw [inf_of_le_left hle] at he
      exact Sylow.ext (P.is_maximal' Q.isPGroup' (he.le.trans inf_le_right))
    · rintro rfl
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer z.property)
  have hfixcard : Nat.card (Function.fixedPoints (f z)) = 1 := by rw [hfix]; simp
  have hSle : S ≤ normalizer (C : Set (Perm X)) := Subgroup.le_normalizer_map f
  have hSd : Nat.card S ∣ b := (card_dvd_of_le hSle).trans (hC ▸ hbound (f z) hfz' hfixcard)
  have hprod : Nat.card f.ker * Nat.card S = a := by
    have hh := card_ker_mul_card_range (f.comp H.subtype)
    rw [MonoidHom.range_comp, range_subtype] at hh
    change Nat.card (f.ker.subgroupOf H) * Nat.card S = Nat.card H at hh
    rw [Nat.card_congr (subgroupOfEquivOfLe hKH).toEquiv, hH] at hh
    exact hh
  have hkdiv : Nat.card f.ker ∣ a := ⟨_, hprod.symm⟩
  have hak : a / Nat.card f.ker ∣ b := by
    rwa [← hprod, Nat.mul_div_cancel_left _ Nat.card_pos]
  exact ⟨Nat.mem_divisors.mpr ⟨hkdiv, hH ▸ Nat.card_pos.ne'⟩, hnot, hak⟩

/-- If the nontrivial Sylow action has degree `p + 1` and its kernel has
order `q` or `2 * q`, then the group has a normal subgroup of order `p` or `q`. -/
theorem normal_prime_or_normal_prime_of_sylow_successor {p q m a : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hqm : ¬ q ∣ 2) (hp : ¬ p ∣ m)
    (ha : a * (p + 1) = p * m)
    (hcounts : ∀ d ∈ m.divisors, d ≡ 1 [MOD p] → d = 1 ∨ d = p + 1)
    (hk : ∀ k ∈ a.divisors, ¬ p ∣ k → a / k ∣ p * (p - 1) → k = q ∨ k = q * 2)
    (G : FiniteGrp.{0}) (hG : Nat.card G = p * m) :
    HasNormalPrime p G ∨ HasNormalPrime q G := by
  classical
  let P : Sylow p G := default
  have hP (Q : Sylow p G) : Nat.card Q = p ∧ Q.index = m := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1)
      (by simpa only [pow_one] using hG) hp
  have hm : m ≠ 0 := fun h => hp (h ▸ dvd_zero p)
  have hd : Nat.card (Sylow p G) ∣ m := (hP P).2 ▸ P.card_dvd_index
  rcases hcounts _ (Nat.mem_divisors.mpr ⟨hd, hm⟩) (card_sylow_modEq_one p G) with h | h
  · let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let X := Sylow p G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  have hX : Fintype.card X = p + 1 := Nat.card_eq_fintype_card.symm.trans h
  obtain ⟨hkdiv, hnot, hak⟩ := sylow_prime_action_kernel_divisors P (fun Q => (hP Q).1) h
    (Nat.lt_succ_of_le (Fact.out : p.Prime).one_le) (ha.trans hG.symm)
    (b := p * (p - 1)) (fun s hs _ =>
      card_normalizer_prime_perm_succ_dvd (Fact.out : p.Prime) hX (zpowers s) ((Nat.card_zpowers s).trans hs))
  have hcases : Nat.card f.ker = q ∨ Nat.card f.ker = q * 2 := hk _ hkdiv hnot hak
  let T : Sylow q f.ker := default
  have hT : Nat.card T = q ∧ (T.index = 1 ∨ T.index = 2) := by
    rcases hcases with hq | hq
    · have hc := sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 1)
        (by simpa only [pow_one, mul_one] using hq) (Fact.out : q.Prime).not_dvd_one
      exact ⟨hc.1.trans (pow_one q), Or.inl hc.2⟩
    · have hc := sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 2)
        (by simpa only [pow_one, mul_one] using hq) hqm
      exact ⟨hc.1.trans (pow_one q), Or.inr hc.2⟩
  have hn : (T : Subgroup f.ker).Normal := hT.2.elim normal_of_index_eq_one normal_of_index_eq_two
  let : (T : Subgroup f.ker).Characteristic := T.characteristic_of_normal hn
  exact Or.inr ⟨(T : Subgroup f.ker).map f.ker.subtype, inferInstance,
    (card_map_of_injective f.ker.subtype_injective).trans hT.1⟩

end Erdos1160

/--
info: 'Erdos1160.normal_prime_or_normal_prime_of_sylow_successor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_prime_or_normal_prime_of_sylow_successor
