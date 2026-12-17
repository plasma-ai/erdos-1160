module

public import Erdos1160.PrimeCycleInversion
public import Erdos1160.PrimeNormalizerAction
public import Mathlib.GroupTheory.Transfer
import Mathlib.Algebra.GroupWithZero.Units.Fintype

@[expose] public section

open Subgroup Equiv.Perm

namespace Erdos1160

private theorem sign_eq_one_of_odd_order {A : Type*} [Group A] [Finite A]
    (hA : Odd (Nat.card A)) (f : A →* ℤˣ) (x : A) : f x = 1 := by
  have hU : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
  have h₂ : orderOf (f x) ∣ 2 := hU ▸ orderOf_dvd_natCard (f x)
  have hd : orderOf (f x) ∣ Nat.card A := (orderOf_map_dvd f x).trans (orderOf_dvd_natCard x)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (Nat.coprime_two_right.mpr hA) hd h₂)

private theorem normalizer_even_le_centralizer {G : Type*} [Group G] [Finite G]
    {p a : ℕ} [Fact p.Prime] (hG : Nat.card G = 2 ^ a * p) (hp4 : p % 4 = 3)
    (P : Sylow p G) (H : Sylow 2 G) [Fintype (G ⧸ (H : Subgroup G))]
    [DecidableEq (G ⧸ (H : Subgroup G))] :
    ∀ x : Subgroup.normalizer ((P : Subgroup G) : Set G),
      Equiv.Perm.sign (MulAction.toPermHom G (G ⧸ (H : Subgroup G)) x) = 1 →
        (x : G) ∈ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hpodd := hp.odd_of_ne_two hp2
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Ω := G ⧸ (H : Subgroup G)
  let ρ := MulAction.toPermHom G Ω
  have hcardΩ : Fintype.card Ω = p := by
    rw [← Nat.card_eq_fintype_card]
    exact (sylow_card_index_of_card_eq_prime_pow_mul H hG hpodd.not_two_dvd_nat).2
  have hP := (sylow_card_index_of_card_eq_two_pow_mul_prime P hp2 hG).1
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [hP])
  let τ := ρ (y : G)
  have hτord : orderOf τ = p := by
    have hd : orderOf τ ∣ p := hy ▸ orderOf_map_dvd (ρ.comp (P : Subgroup G).subtype) y
    rcases (Nat.dvd_prime hp).mp hd with he | he
    · have hτ : τ = 1 := orderOf_eq_one_iff.mp he
      have hcoset := DFunLike.congr_fun hτ (QuotientGroup.mk (1 : G) : Ω)
      have hcos : (QuotientGroup.mk (y : G) : Ω) = QuotientGroup.mk (1 : G) := by
        change QuotientGroup.mk ((y : G) * 1) = QuotientGroup.mk (1 : G) at hcoset
        simpa only [mul_one] using hcoset
      have hyH : (y : G) ∈ (H : Subgroup G) := by simpa using QuotientGroup.eq.mp hcos.symm
      have hdisj := IsPGroup.disjoint_of_ne p 2 hp2 _ _ P.isPGroup' H.isPGroup'
      have hy1 : (y : G) = 1 :=
        (Subgroup.disjoint_def.mp hdisj) y.property hyH
      have heq : y = 1 := Subtype.ext hy1
      rw [heq, orderOf_one] at hy
      omega
    · exact he
  have hτcycle := Equiv.Perm.isCycle_of_prime_order'' (hcardΩ.symm ▸ hp) (hτord.trans hcardΩ.symm)
  have hsupp := Finset.eq_univ_of_card τ.support (hτcycle.orderOf.symm.trans (hτord.trans hcardΩ.symm))
  have hτ : τ.IsCycleOn (Set.univ : Set Ω) := by
    have hset : {x : Ω | τ x ≠ x} = Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, ← Equiv.Perm.mem_support, hsupp,
        Finset.mem_univ, Set.mem_univ]
    exact hset ▸ hτcycle.isCycleOn
  intro x hx
  rcases prime_sylow_normalizer_action_eq_one_or_inv hG hp4 P x with h | h
  · have he : x ∈ (P : Subgroup G).normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr h
    rwa [Subgroup.normalizerMonoidHom_ker] at he
  · have hc : (x : G) * (y : G) * (x : G)⁻¹ = (y : G)⁻¹ := congrArg Subtype.val (h y)
    have hρ : ρ (x : G) * τ * (ρ (x : G))⁻¹ = τ⁻¹ := by
      simpa only [map_mul, map_inv] using congrArg ρ hc
    have hn := sign_eq_neg_one_of_inverts_prime_cycle hp hcardΩ hp4 hτ hρ
    exfalso
    exact (by decide : (1 : ℤˣ) ≠ -1) (hx.symm.trans hn)

/-- If the odd part is prime and congruent to three modulo four, there is a
normal 2-subgroup with quotient of order p or 2p. -/
theorem exists_normal_two_subgroup_quotient_prime_or_twice_of_three_mod_four
    {G : Type*} [Group G] [Finite G] {p a : ℕ} [Fact p.Prime]
    (hG : Nat.card G = 2 ^ a * p) (hp4 : p % 4 = 3) :
    ∃ K : Subgroup G, ∃ _hK : K.Normal, IsPGroup 2 K ∧
      (Nat.card (G ⧸ K) = p ∨ Nat.card (G ⧸ K) = 2 * p) := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow p G := default
  let H : Sylow 2 G := default
  let Ω := G ⧸ (H : Subgroup G)
  let : Fintype Ω := Fintype.ofFinite _
  let ρ := MulAction.toPermHom G Ω
  let f := Equiv.Perm.sign.comp ρ
  let K := f.ker
  have hP := (sylow_card_index_of_card_eq_two_pow_mul_prime P hp2 hG).1
  have hodd : Odd (Nat.card P) := hP.symm ▸ hp.odd_of_ne_two hp2
  have hPK : (P : Subgroup G) ≤ K := by
    intro x hx
    exact MonoidHom.mem_ker.mpr (sign_eq_one_of_odd_order hodd
      (f.comp (P : Subgroup G).subtype) ⟨x, hx⟩)
  let P₀ := (P : Subgroup G).subgroupOf K
  have hP₀card : Nat.card P₀ = p :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPK).toEquiv).trans hP
  have hidx : ¬ p ∣ P₀.index := fun h =>
    P.not_dvd_index (h.trans (Subgroup.relIndex_dvd_index_of_le hPK))
  let P₁ : Sylow p K := (IsPGroup.of_card (by rw [hP₀card, pow_one])).toSylow hidx
  have hn : Subgroup.normalizer ((P₁ : Subgroup K) : Set K) ≤ Subgroup.centralizer (P₁ : Set K) := by
    intro x hx
    have hx₀ : (x : G) ∈ Subgroup.normalizer ((P : Subgroup G) : Set G) := by
      change x ∈ (Subgroup.normalizer ((P : Subgroup G) : Set G)).subgroupOf K
      rwa [Subgroup.subgroupOf_normalizer_eq hPK]
    have hc := normalizer_even_le_centralizer hG hp4 P H ⟨x, hx₀⟩
      (MonoidHom.mem_ker.mp x.property)
    exact Subgroup.mem_centralizer_iff.mpr (fun y hy => Subtype.ext
      (Subgroup.mem_centralizer_iff.mp hc y hy))
  let L := (MonoidHom.transferSylow P₁ hn).ker
  have hL := MonoidHom.ker_transferSylow_isComplement' P₁ hn
  have hLindex : L.index = p := hL.symm.index_eq_card.trans hP₀card
  have hLK : Nat.card L * p = Nat.card K := by
    rw [← hLindex, L.card_mul_index]
  have hLd : Nat.card L ∣ 2 ^ a := by
    have hd : Nat.card L * p ∣ 2 ^ a * p := by rw [hLK, ← hG]; exact K.card_subgroup_dvd_card
    exact Nat.dvd_of_mul_dvd_mul_right hp.pos hd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hLd
  have hL2 := IsPGroup.of_card hj
  let P₂ : Sylow 2 K := hL2.toSylow (hLindex.symm ▸ (hp.odd_of_ne_two hp2).not_two_dvd_nat)
  let : (P₂ : Subgroup K).Normal := by
    change L.Normal
    infer_instance
  let : L.Characteristic := P₂.characteristic_of_normal inferInstance
  let J := L.map K.subtype
  let hJ : J.Normal := inferInstanceAs ((L.map K.subtype).Normal)
  have hKindex : K.index ∣ 2 := by
    rw [Subgroup.index_ker, ← Fintype.card_units_int, ← Nat.card_eq_fintype_card]
    exact f.range.card_subgroup_dvd_card
  refine ⟨J, hJ, hL2.map K.subtype, ?_⟩
  have hJindex : J.index = p * K.index := by rw [Subgroup.index_map_subtype, hLindex]
  rcases (Nat.dvd_prime Nat.prime_two).mp hKindex with hi | hi
  · exact Or.inl (by rw [← J.index_eq_card, hJindex, hi, mul_one])
  · exact Or.inr (by rw [← J.index_eq_card, hJindex, hi, mul_comm])

/-- In the nonnormal Sylow-two branch the transfer quotient has order `2*p`,
and the resulting normal kernel has half the order of a Sylow two-subgroup. -/
theorem exists_normal_two_subgroup_quotient_twice_prime_of_three_mod_four
    {G : Type*} [Group G] [Finite G] {p a : ℕ} [Fact p.Prime]
    (hG : Nat.card G = 2 ^ a * p) (hp4 : p % 4 = 3)
    (hTwo : ¬ ∃ P : Sylow 2 G, (P : Subgroup G).Normal) :
    ∃ K : Subgroup G, ∃ _hK : K.Normal,
      Nat.card K = 2 ^ (a - 1) ∧ Nat.card (G ⧸ K) = 2 * p := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K, hK, hKP, hd | hd⟩ :=
    exists_normal_two_subgroup_quotient_prime_or_twice_of_three_mod_four hG hp4
  · have hidx : K.index = p := K.index_eq_card.trans hd
    have hnd : ¬ 2 ∣ K.index := by
      rw [hidx]
      exact ((Fact.out : p.Prime).odd_of_ne_two (by omega)).not_two_dvd_nat
    exact False.elim (hTwo ⟨hKP.toSylow hnd, hK⟩)
  · obtain ⟨j, hj⟩ := hKP.exists_card_eq
    have hprod := K.card_mul_index
    rw [K.index_eq_card, hd, hj, ← mul_assoc, ← pow_succ, hG] at hprod
    have hpow := Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos hprod
    have haj := (Nat.pow_right_injective (by decide : 1 < 2)) hpow
    exact ⟨K, hK, by rwa [show a - 1 = j by omega], hd⟩

end Erdos1160

/-- info: 'Erdos1160.exists_normal_two_subgroup_quotient_prime_or_twice_of_three_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_two_subgroup_quotient_prime_or_twice_of_three_mod_four

/-- info: 'Erdos1160.exists_normal_two_subgroup_quotient_twice_prime_of_three_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_two_subgroup_quotient_twice_prime_of_three_mod_four
