module

public import Erdos1160.EvenPrimeSuccessorSylowNormalizer
public import Erdos1160.SylowMarkedTwoGenerators
public import Erdos1160.PrimeOrderPermutationInventory
import all Erdos1160.SimplePrimeGenerationRank
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup Equiv Finset

namespace Erdos1160.SeedFifteen

/-- A proper subgroup containing a Sylow subgroup of prime order normalizes it
when the group's order is below the indicated cubic bound. -/
theorem le_normalizer_of_prime_order_cubic {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p)
    (hsmall : Nat.card G < (p * (p+1)) * p)
    (L : Subgroup G) (hne : L ≠ ⊤) (hPL : P.toSubgroup ≤ L) : L ≤ normalizer (P : Set G) := by
  have hp : p.Prime := Fact.out
  have hpG : p ∣ Nat.card G := hP ▸ P.toSubgroup.card_subgroup_dvd_card
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal L.normalCore).resolve_right
    (fun he => hne (top_le_iff.mp (he ▸ L.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial L
  rw [← L.normalCore.index_eq_card, hcore, Subgroup.index_bot] at hf
  have hidx : p ≤ L.index := hp.dvd_factorial.mp (hpG.trans hf)
  let R := P.subtype hPL
  have hR : Nat.card R = p := (Nat.card_congr (subgroupOfEquivOfLe hPL).toEquiv).trans hP
  have hcount := Nat.le_of_dvd (Nat.pos_of_ne_zero R.toSubgroup.index_ne_zero_of_finite) R.card_dvd_index
  have hbound : Nat.card (Sylow p L) ≤ p := by
    by_contra! hlarge
    have hle := Nat.mul_le_mul (Nat.mul_le_mul_left p (hlarge.trans_le hcount)) hidx
    have he := R.toSubgroup.card_mul_index
    rw [hR] at he
    rw [he,L.card_mul_index] at hle
    exact hsmall.not_ge hle
  have hmod := card_sylow_modEq_one p L
  have hpos := Nat.card_pos (α := Sylow p L)
  have hone : Nat.card (Sylow p L) = 1 := by
    change Nat.card (Sylow p L) % p = 1 % p at hmod
    rw [Nat.mod_eq_of_lt hp.one_lt] at hmod
    rcases hbound.lt_or_eq with hlt | he
    · rwa [Nat.mod_eq_of_lt hlt] at hmod
    · rw [he,Nat.mod_self] at hmod
      omega
  let : Subsingleton (Sylow p L) := Finite.card_le_one_iff_subsingleton.mp hone.le
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer hPL).mp R.normal_of_subsingleton

/-- Marking a prime cycle leaves only the involution to specify in the Sylow action. -/
theorem simple_le_involutions_of_prime_successor_cubic {n p a : ℕ} (hp : p.Prime)
    (hn : 2 < n) (h2 : 2 ∣ n) (he : n = p * a) (hna : ¬ p ∣ a)
    (hfac : (p + 1).factorial.factorization p = 1) (hsmall : n < (p*(p+1))*p)
    (ht : ∀ r ∈ a.divisors, primeSylowIncidenceConditions 3 n p r → r = p + 1) :
    gWith (fun G => IsSimpleGroup G) n ≤ Nat.card {z : Perm (Fin (p + 1)) // orderOf z = 2} := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let D := Fin (p + 1)
  let : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp (by change 1 < Nat.card (Fin _); rw [Nat.card_fin]; have := hp.pos; omega)
  let A := Perm D
  let Q : Sylow p A := default
  let X := {z : A // orderOf z = 2}
  let model (z : X) := cls (FiniteGrp.of ↥(Q.toSubgroup ⊔ zpowers z.val))
  have hsub : classesWith (fun G => IsSimpleGroup G) n ⊆ Set.range model := by
    rintro _ ⟨G,⟨hG,hs⟩,rfl⟩
    let : IsSimpleGroup G := hs
    have hns : ¬ Group.IsSolvable G := by
      intro hv
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hv)
      have hv := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ h2)
      rw [hG] at hv
      omega
    let P : Sylow p G := default
    obtain ⟨hP,_,hr,hcond⟩ := actual_incidence_conditions 3 hn hG he hna hns P
    have hc := ht _ hr hcond
    let H := normalizer (P : Set G)
    have hi : H.index = p + 1 := P.card_eq_index_normalizer.symm.trans hc
    have hne : H ≠ ⊤ := by intro htop; rw [htop,index_top] at hi; have := hp.pos; omega
    obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index H hne hi
    let C := P.toSubgroup.map f
    have hC : Nat.card C = p := (card_map_of_injective hf).trans hP
    let U : Sylow p A := Sylow.ofCard C (by rw [Nat.card_perm,Nat.card_fin,hfac,pow_one,hC])
    obtain ⟨v,hv⟩ := MulAction.exists_smul_eq A U Q
    let j := (MulAut.conj v).toMonoidHom.comp f
    have hj : Function.Injective j := (MulAut.conj v).injective.comp hf
    have hm : P.toSubgroup.map j = Q.toSubgroup := by
      rw [← hv]
      change P.toSubgroup.map ((MulAut.conj v).toMonoidHom.comp f) = C.map (MulAut.conj v).toMonoidHom
      exact (Subgroup.map_map _ _ _).symm
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ h2)
    obtain ⟨y,hy,hyH⟩ := prime_order_outside Nat.prime_two u hu H hne
    let L := P.toSubgroup ⊔ zpowers y
    have htop : L = ⊤ := by
      by_contra hL
      exact hyH (le_normalizer_of_prime_order_cubic P hP (hG ▸ hsmall) L hL le_sup_left
        ((show zpowers y ≤ L from le_sup_right) (mem_zpowers y)))
    let z : X := ⟨j y,(orderOf_injective j hj y).trans hy⟩
    have he := congrArg (fun K : Subgroup G => K.map j) htop
    change (P.toSubgroup ⊔ zpowers y).map j = (⊤ : Subgroup G).map j at he
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,← MonoidHom.range_eq_map,hm] at he
    exact ⟨z,((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr he.symm)⟩).symm⟩
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ Nat.card X := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem gWith_order17220_simple_le :
    gWith (fun G => IsSimpleGroup G) 17220 ≤ 3480079846565745816554739711 := by
  apply (simple_le_involutions_of_prime_successor_cubic (n := 17220) (p := 41) (a := 420)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel)).trans
  have h := card_prime_order_permutations_le_type_sum (d := 42) Nat.prime_two
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
  exact h.trans (by decide +kernel)

end Erdos1160.SeedFifteen

/-- info: 'Erdos1160.SeedFifteen.gWith_order17220_simple_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order17220_simple_le
