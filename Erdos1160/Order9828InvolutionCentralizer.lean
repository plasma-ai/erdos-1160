module

import Erdos1160.Order9828EdgeArithmetic
import Erdos1160.SeedThirteenPrimeSocleDivisors
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Erdos1160.PairedPrimeClassSquareEdge
public import Erdos1160.PrimeClassSquareCoefficient
public import Erdos1160.ClassSquareCentralizerBound
public import Erdos1160.SylowFourInvolutionFusion
import all Erdos1160.Order1980Simple
import all Erdos1160.CyclicSylowInverseFusion
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1040SylowFixedPoints

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem order9828_involution_centralizer (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 9828) (hns : ¬ Group.IsSolvable G) (s : G) (hs : orderOf s = 2) :
    Nat.card (centralizer ({s} : Set G)) = 28 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h₁₃ (P : Sylow 13 G) := actual_incidence_conditions 4 (by decide : 2 < 9828) hG
    (by decide : 9828 = 13 * 756) (by decide) hns P
  have htab : ∀ r ∈ (756 : ℕ).divisors, primeSylowIncidenceConditions 4 9828 13 r → 9828 / r = 26 := by decide +kernel
  have hN (P : Sylow 13 G) : Nat.card (normalizer (P : Set G)) = 26 := (h₁₃ P).2.1.trans (htab _ (h₁₃ P).2.2.1 (h₁₃ P).2.2.2)
  let P : Sylow 13 G := default
  obtain ⟨x,hx,hcent,hfus⟩ := exists_generator_with_inverse_sylow_fusion hns P (h₁₃ P).1 (hN P)
  let R := zpowers x
  have hR : Nat.card R = 13 := (Nat.card_zpowers x).trans hx
  have hp : IsPGroup 13 R := IsPGroup.of_card (n := 1) (by simpa using hR)
  obtain ⟨Q,hRQ⟩ := hp.exists_le_sylow
  have hRQ' : R = Q.toSubgroup := eq_of_le_of_card_ge hRQ ((h₁₃ Q).1.trans hR.symm).le
  let N := normalizer (R : Set G)
  have hNR : Nat.card N = 26 := by change Nat.card (normalizer (R : Set G)) = 26; rw [hRQ']; exact hN Q
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (hNR ▸ (by decide : 2 ∣ 26))
  let t : G := u.val
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe u).trans hu
  have hspan (a : ZMod 13) (ha : a ≠ 0) := power_generates R hR x (mem_zpowers x) hx a ha
  have hpow (a : ZMod 13) (ha : a ≠ 0) : orderOf (x ^ a.val) = 13 := by
    rw [← Nat.card_zpowers,hspan a ha,hR]
  have hone (a : ZMod 13) (ha : a ≠ 0) : centralizer ({x^a.val} : Set G) = zpowers (x^a.val) := by
    symm
    apply eq_of_le_of_card_ge (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl))
    rw [hcent a ha,Nat.card_zpowers,hpow a ha]
  have hinv : InvertsSubgroup t R := by
    rcases involution_centralizes_or_inverts_prime_subgroup R hR (ht ▸ pow_orderOf_eq_one t) u.property with hc | hi
    · have hmem : t ∈ centralizer ({x^((1 : ZMod 13).val)} : Set G) := by
        apply mem_centralizer_iff.mpr
        intro a ha
        rw [Set.mem_singleton_iff] at ha
        exact mem_centralizer_iff.mp hc a (ha ▸ R.pow_mem (mem_zpowers x) _)
      have hd := (centralizer ({x ^ ((1 : ZMod 13).val)} : Set G)).orderOf_dvd_natCard hmem
      rw [ht,hcent 1 one_ne_zero] at hd
      exact ((by decide : ¬2 ∣ 13) hd).elim
    · exact hi
  have hk (a : ZMod 13) (ha : a ≠ 0) := classMulCoeff_square_eq_prime_of_inverts (by decide : 2 < 13)
    (x ^ a.val) t (hpow a ha) ht (hinv _ (R.pow_mem (mem_zpowers x) a.val)) (hone a ha)
  have hdisj (a : ZMod 13) (ha : a ≠ 0) : ¬IsConj t (x ^ a.val) := by
    intro h
    obtain ⟨v,hv⟩ := isConj_iff.mp h
    have hh := (MulAut.conj v).orderOf_eq t
    change (MulAut.conj v) t = _ at hv
    rw [hv,hpow a ha,ht] at hh
    contradiction
  let c := Nat.card (centralizer ({t} : Set G))
  obtain ⟨d,b,hmin,hd,hd1,hmod,hb,heq⟩ := paired_prime_class_square_edge (by decide : 2 < 13) hns
    x t hx ht hcent hfus hdisj hk
  have hsq := centralizer_sq_le_of_class_mul_coeff (x ^ (1 : ZMod 13).val) t
    ((hk 1 one_ne_zero).trans (hcent 1 one_ne_zero).symm)
  change c ^ 2 ≤ _ at hsq
  have hc := (centralizer ({t} : Set G)).card_subgroup_dvd_card
  change c ∣ _ at hc
  rw [hG] at hc hsq hd hd1 heq
  change b ^ 2 ≤ (c : ℤ) at hb
  change (9828 : ℤ) * (d - b)^2 = 13 * (c : ℤ)^2 * d * (d+1) at heq
  have hbound : c ≤ 99 := by nlinarith
  have hbnd : -10 ≤ b ∧ b ≤ 10 := by constructor <;> nlinarith
  have hfinite := order9828_edge_arithmetic
  rw [SeedThirteen.socleFactoredDivisors_eq] at hfinite
  have h28 := hfinite c (Nat.mem_divisors.mpr ⟨hc,by decide⟩) hbound d
    (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hmin hd1 b (Finset.mem_Icc.mpr hbnd) hmod hb heq
  let T : Sylow 2 G := default
  obtain ⟨hT,hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 2457) hG (by decide)
  have hst := isConj_of_orderOf_eq_two_of_noncentral_sylow_four T hT
    (noncentral_sylow_normalizer_of_simple T (by omega) (by omega)) hs ht
  have hh := congrArg (fun c : ConjClasses G => Nat.card c.carrier) (ConjClasses.mk_eq_mk_iff_isConj.mpr hst)
  have hx1 := ConjClasses.nat_card_carrier_mul_card_centralizer s
  have hx2 := ConjClasses.nat_card_carrier_mul_card_centralizer t
  rw [hh] at hx1
  let : Nonempty (ConjClasses.mk t).carrier := ⟨⟨t,ConjClasses.mem_carrier_mk⟩⟩
  exact (Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := (ConjClasses.mk t).carrier)) (hx1.trans hx2.symm)).trans h28

end Erdos1160.SeedFourteen
