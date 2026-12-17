module

public import Erdos1160.PrimeSylowElements
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

@[expose] public section

open scoped IsMulCommutative

namespace Erdos1160

/-- Elements in the Sylow centralizers with order divisible by `p`. The
coprime power separates the Sylow subgroup and its nonidentity element from the
complement element, so the products from distinct Sylows are disjoint. -/
theorem sylow_card_mul_pred_mul_le_ncard_dvd_orderOf {G : Type*} [Group G] [Finite G]
    {p m c : ℕ} [Fact p.Prime] (hG : Nat.card G = p * m) (hpm : p.Coprime m)
    (hc : ∀ P : Sylow p G, Nat.card (Subgroup.centralizer (P : Set G)) = p * c) :
    Nat.card (Sylow p G) * (p - 1) * c ≤ ({x : G | p ∣ orderOf x} : Set G).ncard := by
  classical
  have hp : p.Prime := Fact.out
  have hP (P : Sylow p G) : Nat.card (P : Subgroup G) = p := by
    simpa only [pow_one] using
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := m)
        (by simpa only [pow_one] using hG) (hp.coprime_iff_not_dvd.mp hpm)).1
  let C (P : Sylow p G) := Subgroup.centralizer (P : Set G)
  have hcm : c ∣ m := by
    let P : Sylow p G := default
    have hd := (C P).card_subgroup_dvd_card
    change Nat.card (Subgroup.centralizer (P : Set G)) ∣ Nat.card G at hd
    rw [hc P, hG] at hd
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos hd
  have hcomplement (P : Sylow p G) : ∃ K : Subgroup (C P), Nat.card K = c := by
    let : IsCyclic P := isCyclic_of_prime_card (hP P)
    have hPC : (P : Subgroup G) ≤ C P := Subgroup.le_centralizer _
    let Z := (P : Subgroup G).subgroupOf (C P)
    have hZ : Nat.card Z = p :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv).trans (hP P)
    have hZcenter : Z ≤ Subgroup.center (C P) := by
      intro z hz
      apply Subgroup.mem_center_iff.mpr
      intro y
      exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp y.property (z : G) hz).symm)
    let : Z.Normal := Subgroup.normal_of_le_center hZcenter
    have hidx : Z.index = c := by
      have h := Z.card_mul_index
      rw [hZ] at h
      exact Nat.eq_of_mul_eq_mul_left hp.pos (h.trans (hc P))
    have hcop : (Nat.card Z).Coprime Z.index := by
      rw [hZ, hidx]
      exact hpm.coprime_dvd_right hcm
    obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    exact ⟨K, hK.symm.index_eq_card.symm.trans hidx⟩
  choose K hK using hcomplement
  let kToG (P : Sylow p G) : K P →* G := (C P).subtype.comp (K P).subtype
  let A := Σ P : Sylow p G, {x : P // x ≠ 1} × K P
  have hord (P : Sylow p G) (x : {x : P // x ≠ 1}) : orderOf (x.1 : G) = p := by
    have hd := (P : Subgroup G).orderOf_dvd_natCard x.1.property
    rw [hP P] at hd
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact (x.property (Subtype.ext (orderOf_eq_one_iff.mp h))).elim
    · exact h
  have hmul_pow (P : Sylow p G) (x : {x : P // x ≠ 1}) (y : K P) :
      ((x.1 : G) * kToG P y) ^ m = (x.1 : G) ^ m := by
    have hcomm : Commute (x.1 : G) (kToG P y) :=
      Subgroup.mem_centralizer_iff.mp (y : C P).property (x.1 : G) x.1.property
    have hy : orderOf (kToG P y) ∣ m :=
      ((orderOf_map_dvd (kToG P) y).trans (orderOf_dvd_natCard y)).trans ((hK P).symm ▸ hcm)
    rw [hcomm.mul_pow, orderOf_dvd_iff_pow_eq_one.mp hy, mul_one]
  have hord_pow (P : Sylow p G) (x : {x : P // x ≠ 1}) :
      orderOf ((x.1 : G) ^ m) = p := by
    have hcop : (orderOf (x.1 : G)).Coprime m := by rwa [hord P x]
    exact hcop.orderOf_pow.trans (hord P x)
  have hzpowers (P : Sylow p G) (x : {x : P // x ≠ 1}) :
      Subgroup.zpowers ((x.1 : G) ^ m) = (P : Subgroup G) := by
    apply Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr ((P : Subgroup G).pow_mem x.1.property m))
    rw [Nat.card_zpowers, hord_pow, hP]
  let f (a : A) : {x : G // p ∣ orderOf x} := ⟨(a.2.1.1 : G) * kToG a.1 a.2.2, by
    have hd := orderOf_pow_dvd (x := (a.2.1.1 : G) * kToG a.1 a.2.2) m
    rwa [hmul_pow, hord_pow] at hd⟩
  have hinj : Function.Injective f := by
    rintro ⟨P, x, y⟩ ⟨Q, x', y'⟩ h
    have hprod : (x.1 : G) * kToG P y = (x'.1 : G) * kToG Q y' := congrArg Subtype.val h
    have he := congrArg (fun z : G => z ^ m) hprod
    rw [hmul_pow, hmul_pow] at he
    have hPQ : P = Q :=
      Sylow.ext ((hzpowers P x).symm.trans ((congrArg Subgroup.zpowers he).trans (hzpowers Q x')))
    subst Q
    have hx : x.1 = x'.1 :=
      (P.isPGroup'.powEquiv hpm).injective (Subtype.ext he)
    have hy : y = y' := by
      have hk : Function.Injective (kToG P) := (C P).subtype_injective.comp (K P).subtype_injective
      apply hk
      rw [hx] at hprod
      exact mul_left_cancel hprod
    exact congrArg (Sigma.mk P) (Prod.ext (Subtype.ext hx) hy)
  have hA : Nat.card A = Nat.card (Sylow p G) * (p - 1) * c := by
    have hlocal (P : Sylow p G) : Nat.card {x : P // x ≠ 1} = p - 1 := by
      let s : Set P := {1}
      have h := Set.ncard_compl s
      rw [Set.ncard_singleton, hP P] at h
      exact h
    let : Fintype (Sylow p G) := Fintype.ofFinite _
    change Nat.card (Σ P : Sylow p G, {x : P // x ≠ 1} × K P) = _
    rw [Nat.card_sigma]
    simp only [Nat.card_prod, hlocal, hK, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, Nat.mul_assoc]
    rfl
  rw [← hA]
  exact Nat.card_le_card_of_injective f hinj

/-- A cyclic subgroup whose order is divisible by two given numbers lies in
the centralizer of one prime Sylow subgroup when that Sylow has prime order. -/
theorem exists_sylow_centralizer_dvd_of_dvd_orderOf {G : Type*} [Group G] [Finite G]
    {p q : ℕ} [Fact p.Prime] (hP : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p)
    {a : G} (hp : p ∣ orderOf a) (hq : q ∣ orderOf a) :
    ∃ P : Sylow p G, q ∣ Nat.card (Subgroup.centralizer (P : Set G)) := by
  let Z := Subgroup.zpowers a
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Z) p
    (by simpa only [Z, Nat.card_zpowers] using hp)
  have hxcard : Nat.card (Subgroup.zpowers (x : G)) = p :=
    (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe x).trans hx)
  let P₀ : Sylow p G := default
  let P : Sylow p G :=
    Sylow.ofCard _ (hxcard.trans ((hP P₀).symm.trans P₀.card_eq_multiplicity))
  have hPZ : (P : Subgroup G) ≤ Z := Subgroup.zpowers_le.mpr x.property
  let : IsCyclic Z := Subgroup.isCyclic_zpowers a
  have hqZ : q ∣ Nat.card Z := by simpa only [Z, Nat.card_zpowers] using hq
  exact ⟨P, hqZ.trans (Subgroup.card_dvd_of_le
    ((Subgroup.le_centralizer Z).trans (Subgroup.centralizer_le hPZ)))⟩

/-- The prime-divisible element counts and involution count rule out the
Sylow-five count 21 with the stated centralizer orders. -/
theorem false_of_order1680_sylow_five_twenty_one_primary {G : Type*} [Group G] [Finite G]
    {c3 c5 : ℕ} (hG : Nat.card G = 1680) (h3 : Nat.card (Sylow 3 G) * c3 = 280)
    (h5 : Nat.card (Sylow 5 G) = 21) (h7 : Nat.card (Sylow 7 G) = 120)
    (hC3 : ∀ P : Sylow 3 G, Nat.card (Subgroup.centralizer (P : Set G)) = 3 * c3)
    (hc5 : c5 = 4 ∨ c5 = 8)
    (hC5 : ∀ P : Sylow 5 G, Nat.card (Subgroup.centralizer (P : Set G)) = 5 * c5)
    (hC7 : ∀ P : Sylow 7 G, Nat.card (Subgroup.centralizer (P : Set G)) = 7)
    (hinv : 70 ≤ Nat.card {x : G // orderOf x = 2}) : False := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let A (p : ℕ) : Set G := {x | p ∣ orderOf x}
  let I : Set G := {x | orderOf x = 2}
  have hA3 : 560 ≤ (A 3).ncard := by
    have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf
      (p := 3) (m := 560) hG (by decide) hC3
    change Nat.card (Sylow 3 G) * 2 * c3 ≤ (A 3).ncard at h
    calc
      560 = Nat.card (Sylow 3 G) * c3 * 2 := by rw [h3]
      _ = Nat.card (Sylow 3 G) * 2 * c3 := by ac_rfl
      _ ≤ (A 3).ncard := h
  have hA5 : 336 ≤ (A 5).ncard := by
    have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf
      (p := 5) (m := 336) hG (by decide) hC5
    change Nat.card (Sylow 5 G) * 4 * c5 ≤ (A 5).ncard at h
    rw [h5] at h
    rcases hc5 with rfl | rfl <;> omega
  have hA7 : 720 ≤ (A 7).ncard := by
    have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf
      (p := 7) (m := 240) (c := 1) hG (by decide) hC7
    change Nat.card (Sylow 7 G) * 6 * 1 ≤ (A 7).ncard at h
    rwa [h7] at h
  have hP5 (P : Sylow 5 G) : Nat.card (P : Subgroup G) = 5 := by
    simpa only [pow_one] using
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 336) hG (by decide)).1
  have hP7 (P : Sylow 7 G) : Nat.card (P : Subgroup G) = 7 := by
    simpa only [pow_one] using
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 240) hG (by decide)).1
  have h35 : Disjoint (A 3) (A 5) := by
    rw [Set.disjoint_left]
    intro a ha3 ha5
    obtain ⟨P, hP⟩ := exists_sylow_centralizer_dvd_of_dvd_orderOf hP5 ha5 ha3
    rw [hC5 P] at hP
    rcases hc5 with rfl | rfl
    · exact (by decide : ¬ 3 ∣ 5 * 4) hP
    · exact (by decide : ¬ 3 ∣ 5 * 8) hP
  have hd7 (q : ℕ) (hq : ¬ q ∣ 7) : Disjoint (A q) (A 7) := by
    rw [Set.disjoint_left]
    intro a haq ha7
    obtain ⟨P, hP⟩ := exists_sylow_centralizer_dvd_of_dvd_orderOf hP7 ha7 haq
    exact hq (hC7 P ▸ hP)
  have hqI (q : ℕ) (hq : ¬ q ∣ 2) : Disjoint (A q) I := by
    rw [Set.disjoint_left]
    intro a haq haI
    change q ∣ orderOf a at haq
    change orderOf a = 2 at haI
    exact hq (haI ▸ haq)
  have h7union : Disjoint (A 3 ∪ A 5) (A 7) :=
    disjoint_sup_left.mpr ⟨hd7 3 (by decide), hd7 5 (by decide)⟩
  have hIunion : Disjoint ((A 3 ∪ A 5) ∪ A 7) I :=
    disjoint_sup_left.mpr
      ⟨disjoint_sup_left.mpr ⟨hqI 3 (by decide), hqI 5 (by decide)⟩, hqI 7 (by decide)⟩
  have hI : 70 ≤ I.ncard := hinv
  have hsum := Set.ncard_le_card (((A 3 ∪ A 5) ∪ A 7) ∪ I)
  rw [Set.ncard_union_eq hIunion, Set.ncard_union_eq h7union, Set.ncard_union_eq h35, hG] at hsum
  omega

end Erdos1160

/-- info: 'Erdos1160.false_of_order1680_sylow_five_twenty_one_primary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.false_of_order1680_sylow_five_twenty_one_primary
