module

public import Erdos1160.NormalPrime
public import Erdos1160.SolvableOddCoreQuotient
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Faithful split models for solvable prime odd part
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

local instance solvablePrimeCoreSplitPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem card_cyclic_prime (n : ℕ) : Nat.card (CyclicPrime n) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem isCyclic_mulAut_of_prime_card {H : Type*} [Group H] {p : ℕ}
    [Fact p.Prime] (h : Nat.card H = p) : IsCyclic (MulAut H) := by
  let : IsCyclic H := isCyclic_of_prime_card h
  let : IsCyclic (ZMod (Nat.card H))ˣ := by
    rw [h]
    exact ZMod.isCyclic_units_prime Fact.out
  let e := IsCyclic.mulAutMulEquiv H
  exact isCyclic_of_injective e.toMonoidHom e.injective

/-- In the Sylow two-core quotient of a solvable group of order `2^a * p`, the
Sylow `p` subgroup is characteristic and self-centralizing. -/
theorem exists_selfCentralizing_sylow_of_solvable_prime_core_quotient
    [Group.IsSolvable G] {p a : ℕ} [Fact p.Prime] (P : Sylow 2 G)
    (hp2 : p ≠ 2) (hG : Nat.card G = 2 ^ a * p) :
    ∃ b ≤ a, Nat.card (G ⧸ P.normalCore) = 2 ^ b * p ∧
      ∃ R : Sylow p (G ⧸ P.normalCore), R.toSubgroup.Characteristic ∧
        Nat.card R = p ∧ Subgroup.centralizer (R.toSubgroup : Set (G ⧸ P.normalCore)) = R.toSubgroup := by
  have hp : p.Prime := Fact.out
  let Q := G ⧸ P.normalCore
  let : Group.IsSolvable Q := (isSolvable_iff_sylow_core_quotient P).1 inferInstance
  obtain ⟨b, hb, hQ, _⟩ :=
    exists_card_sylow_core_quotient P hG (hp.odd_of_ne_two hp2).not_two_dvd_nat
  have hcore (N : Subgroup Q) (hN : N.Normal) (hNtwo : IsPGroup 2 N) : N = ⊥ :=
    normal_pgroup_eq_bot_sylowCore_quotient P N hNtwo
  have hdiv (N : Subgroup Q) (hodd : Odd (Nat.card N)) : Nat.card N ∣ p := by
    have hcop : (Nat.card N).Coprime 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).symm
    exact (hcop.pow_right b).dvd_of_dvd_mul_left (hQ ▸ N.card_subgroup_dvd_card)
  have hcomm (N : Subgroup Q) (_ : N.Normal) (hodd : Odd (Nat.card N)) : IsMulCommutative N := by
    rcases (Nat.dvd_prime hp).mp (hdiv N hodd) with hone | hprime
    · let : Subsingleton N := (Nat.card_eq_one_iff_unique.mp hone).1
      exact ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
    · let : IsCyclic N := isCyclic_of_prime_card hprime
      infer_instance
  obtain ⟨N, hN, hodd, hcentral⟩ := exists_normal_odd_selfCentralizing_of_solvable hcore hcomm
  have hNne : Nat.card N ≠ 1 := by
    intro hone
    have hn : N = ⊥ := N.eq_bot_of_card_eq hone
    have hbot : Subgroup.centralizer ((⊥ : Subgroup Q) : Set Q) = ⊤ :=
      Subgroup.centralizer_eq_top_iff_subset.mpr
        (show (⊥ : Subgroup Q) ≤ Subgroup.center Q from bot_le)
    have htop : (⊤ : Subgroup Q) = ⊥ := hbot.symm.trans (hn ▸ hcentral)
    have hQone : Nat.card Q = 1 := by
      rw [← Subgroup.card_top, htop, Subgroup.card_bot]
    have hpdiv : p ∣ Nat.card Q := by rw [hQ]; exact dvd_mul_left p _
    exact hp.ne_one (Nat.dvd_one.mp (hQone ▸ hpdiv))
  have hNcard := ((Nat.dvd_prime hp).mp (hdiv N hodd)).resolve_left hNne
  have hNp : IsPGroup p N := IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hNcard)
  let R : Sylow p Q := Classical.choice inferInstance
  have hRcard := (sylow_card_index_of_card_eq_two_pow_mul_prime R hp2 hQ).1
  let : N.Normal := hN
  have hNR : N ≤ R.toSubgroup := hNp.le_sylow_of_normal R
  have hEq : N = R.toSubgroup :=
    Subgroup.eq_of_le_of_card_ge hNR (hRcard.trans hNcard.symm).le
  let : R.toSubgroup.Normal := hEq ▸ hN
  exact ⟨b, hb, hQ, R, R.characteristic_of_normal inferInstance, hRcard, hEq ▸ hcentral⟩

/-- The core quotient splits as a faithful action of a cyclic binary group on
the standard cyclic group of order `p`. -/
theorem solvable_prime_sylow_two_core_split [Group.IsSolvable G]
    {p a : ℕ} [Fact p.Prime] (P : Sylow 2 G) (hp2 : p ≠ 2)
    (hG : Nat.card G = 2 ^ a * p) :
    ∃ b ≤ a, Nat.card (G ⧸ P.normalCore) = 2 ^ b * p ∧ 2 ^ b ∣ p - 1 ∧
      ∃ φ : CyclicPrime (2 ^ b) →* MulAut (CyclicPrime p),
        Function.Injective φ ∧ Nonempty ((G ⧸ P.normalCore) ≃* CyclicPrime p ⋊[φ] CyclicPrime (2 ^ b)) := by
  have hp : p.Prime := Fact.out
  let Q := G ⧸ P.normalCore
  obtain ⟨b, hb, hQ, R, hchar, hRcard, hcentral⟩ :=
    exists_selfCentralizing_sylow_of_solvable_prime_core_quotient P hp2 hG
  let N : Subgroup Q := R.toSubgroup
  let : N.Characteristic := hchar
  let : IsCyclic N := isCyclic_of_prime_card hRcard
  have hNindex := (sylow_card_index_of_card_eq_two_pow_mul_prime R hp2 hQ).2
  have hcop : Nat.Coprime (Nat.card N) N.index := by
    change Nat.Coprime (Nat.card R) R.index
    rw [hRcard, hNindex]
    exact (hp.coprime_iff_not_dvd.mpr fun hd =>
      hp2 (((Nat.dvd_prime Nat.prime_two).1 hd).resolve_left hp.ne_one)).pow_right b
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hKcard : Nat.card K = 2 ^ b := hK.symm.index_eq_card.symm.trans hNindex
  have hnormalizes : K ≤ Subgroup.normalizer (N : Set Q) := N.normalizer_eq_top ▸ le_top
  let ψ := N.normalizerMonoidHom.comp (Subgroup.inclusion hnormalizes)
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hcentralizes : (x : Q) ∈ Subgroup.centralizer (N : Set Q) := by
      rw [Subgroup.mem_centralizer_iff]
      intro n hn
      have heq := congrArg Subtype.val (DFunLike.congr_fun hx (⟨n, hn⟩ : N))
      change (x : Q) * n * (x : Q)⁻¹ = n at heq
      exact (mul_inv_eq_iff_eq_mul.mp heq).symm
    have hcentral' : Subgroup.centralizer (N : Set Q) = N := hcentral
    have hmem : (x : Q) ∈ N := hcentral' ▸ hcentralizes
    exact Subtype.ext (show (x : Q) ∈ (⊥ : Subgroup Q) from
      (disjoint_iff_inf_le.mp hK.disjoint) ⟨hmem, x.property⟩)
  have hAut : Nat.card (MulAut N) = p - 1 := by
    rw [IsCyclic.card_mulAut, hRcard, Nat.totient_prime hp]
  have hdiv := Subgroup.card_dvd_of_injective ψ hψ
  rw [hKcard, hAut] at hdiv
  let : IsCyclic (MulAut N) := isCyclic_mulAut_of_prime_card hRcard
  let : IsCyclic K := isCyclic_of_injective ψ hψ
  let eN : N ≃* CyclicPrime p := mulEquivOfPrimeCardEq hRcard (card_cyclic_prime p)
  let eK : K ≃* CyclicPrime (2 ^ b) := mulEquivOfCyclicCardEq (hKcard.trans (card_cyclic_prime _).symm)
  let φ := (MulAut.congr eN).toMonoidHom.comp (ψ.comp eK.symm.toMonoidHom)
  let e := (SemidirectProduct.mulEquivSubgroup hK).symm.trans
    (SemidirectProduct.congr' (φ₁ := ψ) eN eK)
  exact ⟨b, hb, hQ, hdiv, φ, (MulAut.congr eN).injective.comp (hψ.comp eK.symm.injective), ⟨e⟩⟩

/-- Faithful actions of a fixed finite group on a cyclic group of prime order
give isomorphic semidirect products. -/
theorem semidirectProduct_mulEquiv_of_injective_actions {p : ℕ} [Fact p.Prime]
    {K : Type*} [Group K] [Finite K] (φ ψ : K →* MulAut (CyclicPrime p))
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) :
    Nonempty ((CyclicPrime p ⋊[φ] K) ≃* (CyclicPrime p ⋊[ψ] K)) := by
  let : IsCyclic (MulAut (CyclicPrime p)) := isCyclic_mulAut_of_prime_card (card_cyclic_prime p)
  let eφ := MulEquiv.ofBijective φ.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr hφ, φ.rangeRestrict_surjective⟩
  let eψ := MulEquiv.ofBijective ψ.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr hψ, ψ.rangeRestrict_surjective⟩
  have hRange : φ.range = ψ.range := IsCyclic.subgroup_eq_iff_card_eq.mpr
    ((Nat.card_congr eφ.toEquiv).symm.trans (Nat.card_congr eψ.toEquiv))
  let e := eφ.trans ((MulEquiv.subgroupCongr hRange).trans eψ.symm)
  have he (x : K) : ψ (e x) = φ x :=
    congrArg Subtype.val (eψ.apply_symm_apply (MulEquiv.subgroupCongr hRange (eφ x)))
  refine ⟨SemidirectProduct.congr (MulEquiv.refl _) e fun x => ?_⟩
  ext n
  change φ x n = ψ (e x) n
  rw [he]

end Erdos1160

/-- info: 'Erdos1160.exists_selfCentralizing_sylow_of_solvable_prime_core_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_selfCentralizing_sylow_of_solvable_prime_core_quotient

/-- info: 'Erdos1160.solvable_prime_sylow_two_core_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.solvable_prime_sylow_two_core_split

/-- info: 'Erdos1160.semidirectProduct_mulEquiv_of_injective_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.semidirectProduct_mulEquiv_of_injective_actions
