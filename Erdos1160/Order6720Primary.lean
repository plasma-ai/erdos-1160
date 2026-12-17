module

public import Erdos1160.Order6864Simple
import all Erdos1160.Order6864Simple
import all Erdos1160.Order1680Simple
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.SeedThirteenPrimeSocleDivisors

@[expose] public section

open Subgroup

namespace Erdos1160.Order6720

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

omit [Finite G] in
theorem nonsolvable (hg : Nat.card G = 6720) : ¬ Group.IsSolvable G := by
  intro h
  let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
  have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
  rw [hg] at hp
  exact (by decide : 6720 ≠ 2) (((Nat.dvd_prime hp).mp (by decide : 2 ∣ 6720)).resolve_left (by decide)).symm

private abbrev Compatible (p r q s : ℕ) : Prop :=
  p ∣ 6720/s → ∃ a ∈ (6720/s/p).divisors, a ≡ 1 [MOD p] ∧
    ∃ b ∈ (6720/r/q).divisors, b ≡ 1 [MOD q] ∧ 6720/s*b=6720/r*a

private instance decidableCompatible (p r q s : ℕ) : Decidable (Compatible p r q s) := by
  unfold Compatible
  infer_instance

omit [IsSimpleGroup G] in
private theorem compatible {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : ∀ P : Sylow p G, Nat.card P = p ∧ Nat.card (normalizer (P : Set G)) = 6720/Nat.card (Sylow p G))
    (hq : ∀ Q : Sylow q G, Nat.card Q = q ∧ Nat.card (normalizer (Q : Set G)) = 6720/Nat.card (Sylow q G))
    (hc : p.Coprime (q-1)) : Compatible p (Nat.card (Sylow p G)) q (Nat.card (Sylow q G)) := by
  let Q : Sylow q G := default
  intro hd
  obtain ⟨a,ha,ham,P,b,hb,hbm,he⟩ := exists_normalizer_incidence_of_coprime_primes
    Q (hq Q).1 (fun P => (hp P).1) hc ((hq Q).2.symm ▸ hd)
  rw [(hq Q).2] at ha he
  rw [(hp P).2] at hb he
  exact ⟨a,ha,ham,b,hb,hbm,he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem odd_normalizers (hg : Nat.card G = 6720) :
    (∀ P : Sylow 5 G, Nat.card (normalizer (P : Set G)) = 20) ∧
    (∀ P : Sylow 7 G, Nat.card (normalizer (P : Set G)) = 56) ∧
    Nat.card (Sylow 5 G) = 336 ∧ Nat.card (Sylow 7 G) = 120 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h5 (P : Sylow 5 G) := actual_incidence_conditions 5 (by decide : 2 < 6720) hg
    (by decide : 6720 = 5 * 1344) (by decide) (nonsolvable hg) P
  have h7 (P : Sylow 7 G) := actual_incidence_conditions 5 (by decide : 2 < 6720) hg
    (by decide : 6720 = 7 * 960) (by decide) (nonsolvable hg) P
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 (P : Sylow 3 G) := actual_incidence_conditions 5 (by decide : 2 < 6720) hg
    (by decide : 6720 = 3 * 2240) (by decide) (nonsolvable hg) P
  have b3 : ∀ r ∈ SeedThirteen.socleFactoredDivisors 2240, primeSylowIncidenceConditions 5 6720 3 r →
      r ∈ [28,40,70,112,160,280,1120].toFinset := by decide +kernel
  have b5 : ∀ r ∈ SeedThirteen.socleFactoredDivisors 1344, primeSylowIncidenceConditions 5 6720 5 r →
      r ∈ [56,96,336].toFinset := by decide +kernel
  have b7 : ∀ r ∈ SeedThirteen.socleFactoredDivisors 960, primeSylowIncidenceConditions 5 6720 7 r →
      r ∈ [64,120].toFinset := by decide +kernel
  rw [SeedThirteen.socleFactoredDivisors_eq] at b3 b5 b7
  have ht : ∀ a ∈ [28,40,70,112,160,280,1120].toFinset, ∀ b ∈ [56,96,336].toFinset,
      ∀ c ∈ [64,120].toFinset, Compatible 3 a 5 b → Compatible 5 b 3 a →
        Compatible 5 b 7 c → Compatible 7 c 5 b →
        b = 336 ∧ c = 120 := by
    intro a ha b hb c hc h35 h53 h57 h75
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at ha hb hc
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl
    all_goals first
      | exact ⟨rfl,rfl⟩
      | exact False.elim (of_decide_eq_false (by decide +kernel) h35)
      | exact False.elim (of_decide_eq_false (by decide +kernel) h53)
      | exact False.elim (of_decide_eq_false (by decide +kernel) h57)
      | exact False.elim (of_decide_eq_false (by decide +kernel) h75)
  obtain ⟨n5,n7⟩ := ht _ (b3 _ (h3 default).2.2.1 (h3 default).2.2.2)
    _ (b5 _ (h5 default).2.2.1 (h5 default).2.2.2) _ (b7 _ (h7 default).2.2.1 (h7 default).2.2.2)
    (compatible (fun P => ⟨(h3 P).1,(h3 P).2.1⟩) (fun Q => ⟨(h5 Q).1,(h5 Q).2.1⟩) (by decide))
    (compatible (fun P => ⟨(h5 P).1,(h5 P).2.1⟩) (fun Q => ⟨(h3 Q).1,(h3 Q).2.1⟩) (by decide))
    (compatible (fun P => ⟨(h5 P).1,(h5 P).2.1⟩) (fun Q => ⟨(h7 Q).1,(h7 Q).2.1⟩) (by decide))
    (compatible (fun P => ⟨(h7 P).1,(h7 P).2.1⟩) (fun Q => ⟨(h5 Q).1,(h5 Q).2.1⟩) (by decide))
  exact ⟨fun P => by rw [(h5 P).2.1,n5], fun P => by rw [(h7 P).2.1,n7],n5,n7⟩

theorem primary_elements (hg : Nat.card G = 6720) :
    ({x : G | orderOf x ∣ 64} : Set G).ncard ≤ 256 ∧
    (∀ P : Sylow 5 G, Nat.card (centralizer (P : Set G)) = 5) ∧
    (∀ P : Sylow 7 G, Nat.card (centralizer (P : Set G)) = 28) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨n5,n7,k5,_⟩ := odd_normalizers hg
  let A (p : ℕ) : Set G := {x | p ∣ orderOf x}
  let E : Set G := {x | orderOf x ∣ 64}
  have f5 (P : Sylow 5 G) : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1344) hg (by decide)).1
  have f7 (P : Sylow 7 G) : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 960) hg (by decide)).1
  have h3 : 2240 ≤ (A 3).ncard := by
    obtain ⟨a, ha, _, hb⟩ := SeedThirteen.primary_count_of_normalizer_action (nonsolvable hg) (m := 2240)
      hg (by decide) (default : Sylow 3 G)
    have h := hb.trans (Nat.mul_le_mul_right (A 3).ncard (Nat.le_of_dvd (by decide) ha))
    change 2240 * 2 ≤ 2 * (A 3).ncard at h
    omega
  have h5 : 1344 ≤ (A 5).ncard := by
    obtain ⟨a, ha, _, hb⟩ := SeedThirteen.primary_count_of_normalizer_action (nonsolvable hg) (m := 1344)
      hg (by decide) (default : Sylow 5 G)
    have h := hb.trans (Nat.mul_le_mul_right (A 5).ncard (Nat.le_of_dvd (by decide) ha))
    change 1344 * 4 ≤ 4 * (A 5).ncard at h
    omega
  have h7 : 2880 ≤ (A 7).ncard := by
    obtain ⟨a, ha, hN, hb⟩ := SeedThirteen.primary_count_of_normalizer_action (nonsolvable hg) (m := 960)
      hg (by decide) (default : Sylow 7 G)
    rw [n7] at hN
    have hle : a ≤ 2 := Nat.le_of_dvd (by decide) (Nat.dvd_gcd ha hN)
    have h := hb.trans (Nat.mul_le_mul_right (A 7).ncard hle)
    change 960 * 6 ≤ 2 * (A 7).ncard at h
    omega
  have dis {p q k : ℕ} [Fact p.Prime] (hP : ∀ P : Sylow p G, Nat.card P = p)
      (hN : ∀ P : Sylow p G, Nat.card (normalizer (P : Set G)) = k) (hq : ¬ q ∣ k) :
      Disjoint (A q) (A p) := by
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨P, h⟩ := exists_sylow_centralizer_dvd_of_dvd_orderOf hP hy hx
    exact hq (hN P ▸ h.trans (Subgroup.card_dvd_of_le (Subgroup.centralizer_le_normalizer _)))
  have d1 : Disjoint (A 3) (A 5) := dis f5 n5 (by decide)
  have d2 : Disjoint (A 3 ∪ A 5) (A 7) :=
    disjoint_sup_left.mpr ⟨dis f7 n7 (by decide),dis f7 n7 (by decide)⟩
  have de (p : ℕ) (hp : ¬p ∣ 64) : Disjoint (A p) E :=
    Set.disjoint_left.mpr fun x (h : p ∣ orderOf x) (hh : orderOf x ∣ 64) => hp (h.trans hh)
  have d3 : Disjoint (A 3 ∪ A 5 ∪ A 7) E :=
    disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨de 3 (by decide),de 5 (by decide)⟩,de 7 (by decide)⟩
  have hs := Set.ncard_le_card (A 3 ∪ A 5 ∪ A 7 ∪ E)
  rw [Set.ncard_union_eq d3, Set.ncard_union_eq d2, Set.ncard_union_eq d1, hg] at hs
  refine ⟨by change E.ncard ≤ 256; omega, ?_, ?_⟩
  · intro P
    obtain ⟨hm, hd, hgt⟩ := order1680_prime_sylow_centralizer_arithmetic (nonsolvable hg) P (f5 P)
    rw [n5] at hm
    have ha : Nat.card P.toSubgroup.normalizerMonoidHom.range = 2 ∨
        Nat.card P.toSubgroup.normalizerMonoidHom.range = 4 := by
      have hc : ∀ a ∈ (4 : ℕ).divisors, 1 < a → a=2 ∨ a=4 := by decide +kernel
      exact hc _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hgt
    rcases ha with h | h <;> rw [h] at hm
    · have hC (Q : Sylow 5 G) : Nat.card (centralizer (Q : Set G)) = 5*2 :=
        (order1680_sylow_centralizer_card_eq Q P).trans (by omega)
      have hh := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (m := 1344) hg (by decide) hC
      change Nat.card (Sylow 5 G)*4*2 ≤ (A 5).ncard at hh
      rw [k5] at hh
      omega
    · omega
  · intro P
    obtain ⟨hm, hd, hgt⟩ := order1680_prime_sylow_centralizer_arithmetic (nonsolvable hg) P (f7 P)
    rw [n7] at hm
    have hd' := Nat.dvd_gcd hd (show Nat.card P.toSubgroup.normalizerMonoidHom.range ∣ 56 from hm ▸ dvd_mul_left _ _)
    have hle : Nat.card P.toSubgroup.normalizerMonoidHom.range ≤ 2 := Nat.le_of_dvd (by decide) hd'
    rw [show Nat.card P.toSubgroup.normalizerMonoidHom.range = 2 by omega] at hm
    omega

end Erdos1160.Order6720
