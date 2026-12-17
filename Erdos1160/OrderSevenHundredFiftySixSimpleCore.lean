module

public import Erdos1160.SylowCore
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Transfer

/-!
# Sylow subgroups in the simple order-756 case

The faithful coset action excludes small subgroup indices. Distinct Sylow
three subgroups intersect in at most a subgroup of order three, and no
normalizer of an order-three subgroup contains an element of order seven.
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

/-- Every proper subgroup of a simple group of order 756 has index at least nine. -/
theorem order756_simple_index_ge_nine (hG : Nat.card G = 756)
    (H : Subgroup G) (hH : H ≠ ⊤) : 9 ≤ H.index := by
  by_contra! hi
  have hcore : H.normalCore = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    fun h => hH (top_le_iff.mp (h ▸ H.normalCore_le))
  have hd := H.index_normalCore_dvd_factorial_index
  rw [hcore, Subgroup.index_bot, hG] at hd
  have htest : ∀ i : Fin 9, ¬ 756 ∣ (i : ℕ).factorial := by decide +kernel
  exact htest ⟨H.index, hi⟩ hd

private theorem card_le_eighty_four_order756 (hG : Nat.card G = 756)
    (H : Subgroup G) (hH : H ≠ ⊤) : Nat.card H ≤ 84 := by
  have h := Nat.mul_le_mul_left (Nat.card H) (order756_simple_index_ge_nine hG H hH)
  rw [H.card_mul_index, hG] at h
  omega

omit [Finite G] in
private theorem simple_proper_normalizer_of_card_order756 (hG : Nat.card G = 756)
    (R : Subgroup G) (hR : 1 < Nat.card R) (hR' : Nat.card R < 756) :
    Subgroup.normalizer (R : Set G) ≠ ⊤ := by
  intro h
  let : R.Normal := Subgroup.normalizer_eq_top_iff.mp h
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with h | h
  · rw [h, Subgroup.card_bot] at hR
    omega
  · rw [h, Subgroup.card_top, hG] at hR'
    omega

section Three

variable [Fact (Nat.Prime 3)]

omit [IsSimpleGroup G] in
/-- A Sylow three subgroup at order 756 has cardinality 27. -/
theorem order756_sylow_three_card (hG : Nat.card G = 756) (P : Sylow 3 G) :
    Nat.card P = 27 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 28) hG (by decide)).1

/-- There are 28 Sylow three subgroups in the simple order-756 case. -/
theorem order756_card_sylow_three (hG : Nat.card G = 756) :
    Nat.card (Sylow 3 G) = 28 := by
  let P : Sylow 3 G := default
  have hd : Nat.card (Sylow 3 G) ∣ 28 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 28) hG (by decide)).2 ▸
      P.card_dvd_index
  have hneq := simple_proper_normalizer_of_card_order756 hG P
    (by rw [order756_sylow_three_card hG P]; decide)
    (by rw [order756_sylow_three_card hG P]; decide)
  have hi := order756_simple_index_ge_nine hG (Subgroup.normalizer (P : Set G)) hneq
  have hi' := hi.trans_eq P.card_eq_index_normalizer.symm
  have htest : ∀ i : Fin 29, 9 ≤ (i : ℕ) → (i : ℕ) ∣ 28 →
      (i : ℕ) ≡ 1 [MOD 3] → (i : ℕ) = 28 := by
    decide +kernel
  exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hi' hd (card_sylow_modEq_one 3 G)

/-- At order 756 a Sylow three subgroup is self-normalizing in a simple group. -/
theorem order756_three_normalizer_eq (hG : Nat.card G = 756) (P : Sylow 3 G) :
    Subgroup.normalizer (P : Set G) = (P : Subgroup G) := by
  let N := Subgroup.normalizer (P : Set G)
  have h : Nat.card N * N.index = Nat.card G := N.card_mul_index
  rw [show N.index = 28 from P.card_eq_index_normalizer.symm.trans (order756_card_sylow_three hG), hG] at h
  have hN : Nat.card N = 27 := by omega
  exact (Subgroup.eq_of_le_of_card_ge P.le_normalizer
    (hN.trans (order756_sylow_three_card hG P).symm).le).symm

private theorem order756_distinct_sylow_three_not_le_proper (hG : Nat.card G = 756)
    {M : Subgroup G} (hM : M ≠ ⊤) {P Q : Sylow 3 G}
    (hPM : (P : Subgroup G) ≤ M) (hQM : (Q : Subgroup G) ≤ M) :
    P = Q := by
  let P' := P.subtype hPM
  let Q' := Q.subtype hQM
  have hP' : Nat.card P' = 27 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPM).toEquiv).trans
      (order756_sylow_three_card hG P)
  have hupper := card_le_eighty_four_order756 hG M hM
  have hprod := P'.card_mul_index
  rw [hP'] at hprod
  have hidx : P'.index ≤ 3 := by omega
  have hpos : 0 < P'.index := Nat.pos_of_ne_zero P'.index_ne_zero_of_finite
  have hcount := (Nat.le_of_dvd hpos P'.card_dvd_index).trans hidx
  have hmod := card_sylow_modEq_one 3 M
  change Nat.card (Sylow 3 M) % 3 = 1 at hmod
  have h1 : Nat.card (Sylow 3 M) = 1 := by omega
  let : Subsingleton (Sylow 3 M) := Finite.card_le_one_iff_subsingleton.mp h1.le
  exact Sylow.subtype_injective (Subsingleton.elim P' Q')

omit [IsSimpleGroup G] in
private theorem order756_sylow_three_le_normalizer_order_nine (hG : Nat.card G = 756)
    (P : Sylow 3 G) (R : Subgroup G) (hR : Nat.card R = 9) (hRP : R ≤ P) :
    (P : Subgroup G) ≤ Subgroup.normalizer (R : Set G) := by
  let U := R.subgroupOf (P : Subgroup G)
  have hU : Nat.card U = 9 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRP).toEquiv).trans hR
  have h := U.card_mul_index
  rw [hU, order756_sylow_three_card hG P] at h
  have hindex : U.index = (Nat.card P).minFac := by
    rw [order756_sylow_three_card hG P, show Nat.minFac 27 = 3 by decide +kernel]
    omega
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer hRP).mp
    (Subgroup.normal_of_index_eq_minFac_card hindex)

/-- Distinct Sylow three subgroups in an order-756 simple group intersect
in order one or three. -/
theorem order756_sylow_three_inf_card (hG : Nat.card G = 756)
    (P Q : Sylow 3 G) (hpq : P ≠ Q) :
    Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = 1 ∨
      Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = 3 := by
  let R := (P : Subgroup G) ⊓ (Q : Subgroup G)
  have hd : Nat.card R ∣ 27 := order756_sylow_three_card hG P ▸ Subgroup.card_dvd_of_le inf_le_left
  have htest : ∀ d : Fin 28, (d : ℕ) ∣ 27 →
      (d : ℕ) = 1 ∨ (d : ℕ) = 3 ∨ (d : ℕ) = 9 ∨ (d : ℕ) = 27 := by decide +kernel
  rcases htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · change Nat.card R = 9 at h
    exact (hpq (order756_distinct_sylow_three_not_le_proper hG
      (simple_proper_normalizer_of_card_order756 hG R (by rw [h]; decide) (by rw [h]; decide))
      (order756_sylow_three_le_normalizer_order_nine hG P R h inf_le_left)
      (order756_sylow_three_le_normalizer_order_nine hG Q R h inf_le_right))).elim
  · have heP : R = (P : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_left ((order756_sylow_three_card hG P).trans h.symm).le
    have heQ : R = (Q : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_right ((order756_sylow_three_card hG Q).trans h.symm).le
    exact (hpq (Sylow.ext (heP.symm.trans heQ))).elim

end Three

section Seven

variable [Fact (Nat.Prime 7)]

omit [IsSimpleGroup G] in
/-- A Sylow seven subgroup at order 756 has cardinality seven. -/
theorem order756_sylow_seven_card (hG : Nat.card G = 756) (P : Sylow 7 G) :
    Nat.card P = 7 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 108) hG (by decide)).1

/-- There are 36 Sylow seven subgroups in the simple order-756 case. -/
theorem order756_card_sylow_seven (hG : Nat.card G = 756) :
    Nat.card (Sylow 7 G) = 36 := by
  let P : Sylow 7 G := default
  have hd : Nat.card (Sylow 7 G) ∣ 108 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 108) hG (by decide)).2 ▸
      P.card_dvd_index
  have hneq := simple_proper_normalizer_of_card_order756 hG P
    (by rw [order756_sylow_seven_card hG P]; decide)
    (by rw [order756_sylow_seven_card hG P]; decide)
  have hi := order756_simple_index_ge_nine hG (Subgroup.normalizer (P : Set G)) hneq
  have hi' := hi.trans_eq P.card_eq_index_normalizer.symm
  have htest : ∀ i : Fin 109, 9 ≤ (i : ℕ) → (i : ℕ) ∣ 108 →
      (i : ℕ) ≡ 1 [MOD 7] → (i : ℕ) = 36 := by decide +kernel
  exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩
    hi' hd (card_sylow_modEq_one 7 G)

/-- The Sylow seven subgroup of a simple order-756 group is self-centralizing. -/
theorem order756_centralizer_sylow_seven_eq (hG : Nat.card G = 756) (P : Sylow 7 G) :
    Subgroup.centralizer (P : Set G) = (P : Subgroup G) := by
  let C := Subgroup.centralizer (P : Set G)
  let N := Subgroup.normalizer (P : Set G)
  have hP := order756_sylow_seven_card hG P
  have hN : Nat.card N = 21 := by
    have h := N.card_mul_index
    rw [show N.index = 36 from P.card_eq_index_normalizer.symm.trans (order756_card_sylow_seven hG), hG] at h
    omega
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : CommGroup P := IsCyclic.commGroup
  have hPC : (P : Subgroup G) ≤ C := Subgroup.le_centralizer _
  have hCN : C ≤ N := Subgroup.centralizer_le_normalizer _
  have hCd : Nat.card C ∣ 21 := hN ▸ Subgroup.card_dvd_of_le hCN
  have hPd : 7 ∣ Nat.card C := hP ▸ Subgroup.card_dvd_of_le hPC
  have hcases : ∀ n : Fin 22, n.val ∣ 21 → 7 ∣ n.val → n.val = 7 ∨ n.val = 21 := by
    decide +kernel
  obtain hC | hC :=
    hcases ⟨Nat.card C, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hCd)⟩ hCd hPd
  · exact (Subgroup.eq_of_le_of_card_ge hPC (hC.trans hP.symm).le).symm
  · have heq : C = N := Subgroup.eq_of_le_of_card_ge hCN (hN.trans hC.symm).le
    have hNC : N ≤ C := heq.ge
    let K := (MonoidHom.transferSylow P hNC).ker
    have hindex : P.index = 108 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 108) hG (by decide)).2
    have hK : Nat.card K = 108 :=
      (MonoidHom.ker_transferSylow_isComplement' P hNC).index_eq_card.symm.trans hindex
    obtain hbot | htop := IsSimpleGroup.eq_bot_or_eq_top_of_normal K
    · rw [hbot, Subgroup.card_bot] at hK
      omega
    · rw [htop, Subgroup.card_top, hG] at hK
      omega

/-- The normalizer of any order-three subgroup has no factor seven. -/
theorem order756_not_dvd_card_normalizer_order_three (hG : Nat.card G = 756)
    (R : Subgroup G) (hR : Nat.card R = 3) :
    ¬ 7 ∣ Nat.card (Subgroup.normalizer (R : Set G)) := by
  intro h
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsCyclic R := isCyclic_of_prime_card hR
  let N := Subgroup.normalizer (R : Set G)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 7 h
  let f := R.normalizerMonoidHom
  have hAut : Nat.card (MulAut R) = 2 := by rw [IsCyclic.card_mulAut, hR]; decide
  have h7 : orderOf (f x) ∣ 7 := (orderOf_map_dvd f x).trans (dvd_of_eq hx)
  have h2 : orderOf (f x) ∣ 2 := hAut ▸ orderOf_dvd_natCard (f x)
  have hxk : x ∈ R.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr
    (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide) h7 h2))
  have hxC : (x : G) ∈ Subgroup.centralizer (R : Set G) := by
    rwa [Subgroup.normalizerMonoidHom_ker] at hxk
  have hxord : orderOf (x : G) = 7 := (Subgroup.orderOf_coe x).trans hx
  let P := Sylow.ofCard (Subgroup.zpowers (x : G)) (p := 7)
    (by rw [Nat.card_zpowers, hxord, hG]; decide +kernel)
  have hCP : Subgroup.centralizer ({(x : G)} : Set G) = (P : Subgroup G) := by
    rw [← Subgroup.centralizer_closure, ← Subgroup.zpowers_eq_closure]
    exact order756_centralizer_sylow_seven_eq hG P
  have hRP : R ≤ P := by
    rw [← hCP]
    intro y hy
    exact Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hxC y hy)
  have hdiv := Subgroup.card_dvd_of_le hRP
  rw [hR, order756_sylow_seven_card hG P] at hdiv
  exact (by decide : ¬ 3 ∣ 7) hdiv

end Seven

end Erdos1160
