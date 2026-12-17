module

public import Erdos1160.Order25920SmallDegree
import all Erdos1160.SimplePrimeGenerationRank
import all Erdos1160.TwiceOddOrderCount
import Erdos1160.SylowCore

/-! # A Sylow 3-subgroup and prime-order generating partners -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order25920

variable {G : Type*} [Group G] [Finite G]

local instance order25920GeneratorsPrime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance order25920GeneratorsPrime5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem odd_subgroup_le_half {K : Type*} [Group K] [Finite K] {T : Subgroup K}
    (idx : T.index = 2) (R : Subgroup K) (odd : (Nat.card R).Coprime 2) : R ≤ T := by
  let : T.Normal := normal_of_index_eq_two idx
  apply relIndex_eq_one.mp
  exact Nat.eq_one_of_dvd_coprimes odd (T.relIndex_dvd_card R) (idx ▸ T.relIndex_dvd_index_of_normal R)

/-- A Sylow 3-subgroup and a mover outside its normalizer cannot generate
a group of order 405 or 810. The latter has an index-two subgroup containing both marks. -/
private theorem small_index_of_proper_join (hG : Nat.card G = 25920) (P : Sylow 3 G)
    {x : G} (hx : orderOf x = 5) (out : x ∉ normalizer (P : Set G)) :
    (P.toSubgroup ⊔ zpowers x).index ≤ 16 := by
  let K := P.toSubgroup ⊔ zpowers x
  have hp : Nat.card P = 81 := by rw [P.card_eq_multiplicity,hG]; decide +kernel
  have hP : P.toSubgroup ≤ K := le_sup_left
  have hX : zpowers x ≤ K := le_sup_right
  have cardX : Nat.card (zpowers x) = 5 := (Nat.card_zpowers x).trans hx
  have divisor : 405 ∣ Nat.card K := (by decide : Nat.Coprime 81 5).mul_dvd_of_dvd_of_dvd
    (hp ▸ card_dvd_of_le hP) (cardX ▸ card_dvd_of_le hX)
  obtain ⟨m,hm⟩ := divisor
  have prod := K.card_mul_index
  rw [hm,hG,Nat.mul_assoc] at prod
  have inner : m * K.index = 64 := by omega
  change K.index ≤ 16
  by_contra! high
  have test : ∀ i ∈ (64 : ℕ).divisors, 16 < i → i = 32 ∨ i = 64 := by decide +kernel
  have cases := test _ (Nat.mem_divisors.mpr ⟨⟨m,by rw [Nat.mul_comm]; exact inner.symm⟩,by decide⟩) high
  rcases cases with h | h
  · rw [h] at inner
    have card : Nat.card K = 810 := by omega
    obtain ⟨T,hT,_⟩ := Erdos1160.twice_odd_split (G := K) (k := 405) (by decide) card
    have idx : T.index = 2 := by rw [index_eq_card_div,card,hT]
    have take (R : Subgroup G) (hR : R ≤ K) (odd : (Nat.card R).Coprime 2) :
        R ≤ T.map K.subtype := by
      have size := Nat.card_congr (subgroupOfEquivOfLe hR).toEquiv
      have hle := odd_subgroup_le_half idx (R.subgroupOf K) (size.symm ▸ odd)
      exact fun g hg => ⟨⟨g,hR hg⟩,hle (show (⟨g,hR hg⟩ : K) ∈ R.subgroupOf K from hg),rfl⟩
    have le : K ≤ T.map K.subtype := sup_le (take _ hP (by rw [hp]; decide))
      (take _ hX (by rw [cardX]; decide))
    have bound := card_le_of_le le
    rw [card_map_of_injective K.subtype_injective,card,hT] at bound
    omega
  · rw [h] at inner
    have card : Nat.card K = 405 := by omega
    let T := P.subtype hP
    have idx : T.index = 5 := by rw [T.toSubgroup.index_eq_card_div,T.card_eq_multiplicity,card]; decide +kernel
    have dvd := T.card_dvd_index
    rw [idx] at dvd
    have cert : ∀ d ∈ (5 : ℕ).divisors, d ≡ 1 [MOD 3] → d = 1 := by decide
    have c := cert _ (Nat.mem_divisors.mpr ⟨dvd,by decide⟩) (card_sylow_modEq_one 3 K)
    let : Subsingleton (Sylow 3 K) := Finite.card_le_one_iff_subsingleton.mp c.le
    have hn := (normal_subgroupOf_iff_le_normalizer hP).mp T.normal_of_subsingleton
    exact out (hn (hX (mem_zpowers x)))

/-- A single five-element partner suffices unless there is a coset action
of degree at most 16. In this case two five-elements suffice. -/
theorem sylow_five_generation [IsSimpleGroup G] (hG : Nat.card G = 25920) (P : Sylow 3 G) :
    ∃ x : G, orderOf x = 5 ∧ (P.toSubgroup ⊔ zpowers x = ⊤ ∨
      ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≤ 16 ∧
        ∃ y : G, orderOf y = 5 ∧ (P.toSubgroup ⊔ zpowers x) ⊔ zpowers y = ⊤) := by
  let N := normalizer (P : Set G)
  have hp : Nat.card P = 81 := by rw [P.card_eq_multiplicity,hG]; decide +kernel
  have proper : N ≠ ⊤ := by
    intro h
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp h
    rcases Subgroup.Normal.eq_bot_or_eq_top P.toSubgroup with b | t
    · rw [b,card_bot] at hp; contradiction
    · rw [t,card_top,hG] at hp; contradiction
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [hG]; decide)
  obtain ⟨x,hx,out⟩ := Erdos1160.prime_order_outside Nat.prime_five a ha N proper
  let K := P.toSubgroup ⊔ zpowers x
  refine ⟨x,hx,?_⟩
  by_cases top : K = ⊤
  · exact Or.inl top
  have idx := small_index_of_proper_join hG P hx out
  obtain ⟨y,hy,notin⟩ := Erdos1160.prime_order_outside Nat.prime_five x hx K top
  let L := K ⊔ zpowers y
  refine Or.inr ⟨K,top,idx,y,hy,?_⟩
  by_contra properL
  have bound := Erdos1160.card_mul_prime_le_of_adjoin Nat.prime_five
    (show K ≤ L from le_sup_left) hy notin ((show zpowers y ≤ L from le_sup_right) (mem_zpowers y))
  have idxK := K.card_mul_index
  have idxL := L.card_mul_index
  change K.index ≤ 16 at idx
  have kmin : 25920 ≤ Nat.card K * 16 := (idxK.trans hG) ▸ Nat.mul_le_mul_left _ idx
  have low : 1620 ≤ Nat.card K := by rw [hG] at idxK; omega
  have cap := (Nat.mul_le_mul_right L.index ((Nat.mul_le_mul_right 5 low).trans bound)).trans_eq
    (idxL.trans hG)
  have core := (Subgroup.Normal.eq_bot_or_eq_top L.normalCore).resolve_right
    (fun he => properL (top_le_iff.mp (he ▸ L.normalCore_le)))
  have dvd := Erdos1160.card_core_quotient_dvd_factorial L
  rw [← index_eq_card,core,index_bot,hG] at dvd
  exact (by decide : ¬ 25920 ∣ Nat.factorial 3)
    (dvd.trans (Nat.factorial_dvd_factorial (by omega)))

end Erdos1160.Order25920
