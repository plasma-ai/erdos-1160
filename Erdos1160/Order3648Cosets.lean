module

public import Erdos1160.Order3648Reflection
import all Erdos1160.Order3648Reflection
import all Erdos1160.Order1040InvolutionIncidence
import Erdos1160.ConjugacyActionIncidence

/-!
# The unique Sylow two coset fixed by the inverter at order 3648
-/

@[expose] public section

open Subgroup MulAction

namespace Erdos1160

/-- The inverter fixes one Sylow two coset, and its stabilizer contains every
two-subgroup containing the inverter. -/
theorem order3648_reflection_stabilizer (G : FiniteGrp.{0}) (hG : Nat.card G = 3648)
    (hn : ¬ Group.IsSolvable G) [Fact (Nat.Prime 19)] (P : Sylow 19 G)
    (t : G) (ht : orderOf t = 2) (hi : InvertsSubgroup t (P : Subgroup G)) :
    ∃ S : Subgroup G, Nat.card S = 64 ∧ centralizer ({t} : Set G) ≤ S ∧
      ∀ H : Subgroup G, IsPGroup 2 H → t ∈ H → H ≤ S := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsSimpleGroup G := isSimpleGroup_of_order3648_nonsolvable G hG hn
  let D : Sylow 2 G := default
  let X := G ⧸ (D : Subgroup G)
  have hX : Nat.card X = 57 := D.toSubgroup.index_eq_card.symm.trans
    (sylow_card_index_of_card_eq_prime_pow_mul D (a := 6) (k := 57) hG (by decide)).2
  have hsize (x : X) : Nat.card (stabilizer G x) = 64 := by
    have h := (stabilizer G x).card_mul_index
    rw [index_stabilizer_of_transitive G x, hX, hG] at h
    omega
  have hP := (order3648_sylow_nineteen G hG hn P).1
  have hfree (x : X) : x ∉ fixedPoints P.toSubgroup X := by
    intro hx
    have hle : P.toSubgroup ≤ stabilizer G x := fun y hy =>
      mem_stabilizer_iff.mpr ((mem_fixedPoints.mp hx) ⟨y, hy⟩)
    exact (by decide : ¬ 19 ∣ 64) (hP ▸ hsize x ▸ card_dvd_of_le hle)
  have hbound := card_fixedBy_mul_prime_le_of_inverts P.toSubgroup hP (by decide) hfree hi
  have hmod := simple_fixedBy_mod_four (X := X) (by rw [hG]; decide) (ht ▸ pow_orderOf_eq_one t)
  change _ % 4 = _ % 4 at hmod
  rw [hX] at hmod hbound
  have hf : Nat.card (fixedBy X t) = 1 := by omega
  obtain ⟨a, ha⟩ := Nat.card_eq_one_iff_exists.mp hf
  refine ⟨stabilizer G (a : X), hsize _, ?_, ?_⟩
  · intro g hg
    have hga : g • (a : X) ∈ fixedBy X t := by
      apply mem_fixedBy.mpr
      rw [← mul_smul, ← (mem_centralizer_singleton_iff.mp hg), mul_smul, mem_fixedBy.mp a.property]
    exact mem_stabilizer_iff.mpr (congrArg Subtype.val (ha ⟨_, hga⟩))
  · intro H hH htH
    obtain ⟨b, hb⟩ := hH.nonempty_fixed_point_of_prime_not_dvd_card X (by rw [hX]; decide)
    have htb : b ∈ fixedBy X t := mem_fixedBy.mpr ((mem_fixedPoints.mp hb) ⟨t, htH⟩)
    have he : b = a := congrArg Subtype.val (ha ⟨b, htb⟩)
    intro g hg
    exact mem_stabilizer_iff.mpr (he ▸ (mem_fixedPoints.mp hb) ⟨g, hg⟩)

/-- A conjugacy incidence formula for the Sylow subgroups fixed by t. -/
theorem card_sylow_fixedBy_mul_normalizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (t : G) (Q : Sylow p G) :
    Nat.card {x : G // IsConj t x ∧ x ∈ normalizer (Q : Set G)} *
        Nat.card (centralizer ({t} : Set G)) =
      Nat.card (fixedBy (Sylow p G) t) * Nat.card (normalizer (Q : Set G)) := by
  have h := card_conjugate_relation_mul_card_centralizer
    (fun (x : G) (R : Sylow p G) => x ∈ normalizer (R : Set G)) order1040_normalizer_move t Q
  have hf : {R : Sylow p G | t ∈ normalizer (R : Set G)} = fixedBy (Sylow p G) t :=
    Set.ext fun _ => Sylow.smul_eq_iff_mem_normalizer.symm
  change _ = Nat.card {R : Sylow p G | t ∈ normalizer (R : Set G)} * _ at h
  rwa [hf, Q.stabilizer_eq_normalizer] at h

/-- The four fixed Sylow nineteen subgroups force a centralizer of order at most eight. -/
theorem order3648_card_reflection_centralizer_le {G : Type} [Group G] [Finite G]
    [Fact (Nat.Prime 19)] (t : G) (P : Sylow 19 G) (S : Subgroup G)
    (hS : Nat.card S = 64) (hC : centralizer ({t} : Set G) ≤ S)
    (hF : Nat.card (fixedBy (Sylow 19 G) t) = 4) (hN : Nat.card (normalizer (P : Set G)) = 38) :
    Nat.card (centralizer ({t} : Set G)) ≤ 8 := by
  have hi := card_sylow_fixedBy_mul_normalizer t P
  rw [hF, hN] at hi
  have hd : Nat.card (centralizer ({t} : Set G)) ∣ 152 := ⟨_, hi.symm.trans (mul_comm _ _)⟩
  have hd64 : Nat.card (centralizer ({t} : Set G)) ∣ 64 := hS ▸ card_dvd_of_le hC
  exact Nat.le_of_dvd (by decide : 0 < Nat.gcd 64 152) (Nat.dvd_gcd hd64 hd)

end Erdos1160
