module

public import Erdos1160.SimpleSylowDivisorSolvability
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1040InvolutionCentralizers
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import Erdos1160.Order1232Count
import Erdos1160.Order1716Count
import Erdos1160.Order264SharpFor792

/-!
# Solvability at orders 2464 and 3432

A centralizing involution fixes 12 or 34 Sylow eleven subgroups. In either case
the fixed Sylows are precisely those in its centralizer, and their number
cannot divide the group order.
-/

@[expose] public section

open Finset Subgroup Equiv MulAction

namespace Erdos1160

section

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

omit [Finite G] in
private theorem simple_involution_card_fixedBy_modEq_four {X : Type*}
    [Finite X] [MulAction G X] (hG : 2 < Nat.card G) {t : G} (ht : t ^ 2 = 1) :
    Nat.card (fixedBy X t) ≡ Nat.card X [MOD 4] := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  let s := (Perm.sign (α := X)).comp f
  have hs : s.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal s.ker with hbot | htop
    · have hle := Nat.card_le_card_of_injective s ((MonoidHom.ker_eq_bot_iff s).mp hbot)
      rw [Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int] at hle
      omega
    · exact htop
  have htker : t ∈ s.ker := hs.symm ▸ Subgroup.mem_top t
  have hsign : Perm.sign (f t) = 1 := MonoidHom.mem_ker.mp htker
  have hsq : f t ^ 2 = 1 := by rw [← map_pow, ht, map_one]
  have hm := card_fixedPoints_modEq_four_of_sign_eq_one (f t) hsq hsign
  change Nat.card (Function.fixedPoints (f t)) ≡ Nat.card X [MOD 4]
  simpa only [Nat.card_eq_fintype_card] using hm

private theorem exists_centralizing_involution_eleven {G : Type*}
    [Group G] [Finite G] [Fact (Nat.Prime 11)] (Q : Sylow 11 G) (hQ : Nat.card Q = 11)
    (hN : Nat.card (Subgroup.normalizer (Q : Set G)) = 44) :
    ∃ x : G, orderOf x = 2 ∧ x ∈ Subgroup.centralizer (Q : Set G) := by
  let C := Subgroup.centralizer (Q : Set G)
  let f := (Q : Subgroup G).normalizerMonoidHom
  let : IsCyclic Q := isCyclic_of_prime_card hQ
  have hA : Nat.card (MulAut Q) = 10 := by rw [IsCyclic.card_mulAut, hQ]; decide
  have hrange : Nat.card f.range ∣ 10 := hA ▸ f.range.card_subgroup_dvd_card
  have hker : Nat.card f.ker = Nat.card C := by
    change Nat.card (Q : Subgroup G).normalizerMonoidHom.ker = Nat.card C
    rw [Subgroup.normalizerMonoidHom_ker]
    exact Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (Q : Set G))).toEquiv
  have hprod := Subgroup.card_ker_mul_card_range f
  change Nat.card f.ker * Nat.card f.range = Nat.card (Subgroup.normalizer (Q : Set G)) at hprod
  rw [hker, hN] at hprod
  have hchecked : ∀ i : Fin 11, i.val ∣ 10 → i.val = 1 ∨ i.val = 2 ∨ i.val = 5 ∨ i.val = 10 := by
    decide +kernel
  have heven : 2 ∣ Nat.card C := by
    rcases hchecked ⟨Nat.card f.range, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hrange)⟩
      hrange with h | h | h | h <;>
      change Nat.card f.range = _ at h <;> rw [h] at hprod <;> omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 heven
  exact ⟨x, (Subgroup.orderOf_coe x).trans hx, x.property⟩

omit [IsSimpleGroup G] in
private theorem card_fixedBy_dvd_card_of_centralizes {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) {t : G} (hP : t ∈ centralizer (P : Set G))
    (hall : ∀ Q : Sylow p G, Q ∈ fixedBy (Sylow p G) t → t ∈ centralizer (Q : Set G)) :
    Nat.card (fixedBy (Sylow p G) t) ∣ Nat.card G := by
  let C := centralizer ({t} : Set G)
  let X := fixedBy (Sylow p G) t
  have hle (Q : X) : (Q.val : Subgroup G) ≤ C :=
    (sylow_le_involution_centralizer_iff Q.val t).mpr (hall Q.val Q.property)
  let toSylow (Q : X) : Sylow p C := Q.val.subtype (hle Q)
  have hinj : Function.Injective toSylow := by
    intro Q R he
    exact Subtype.ext (Sylow.subtype_injective he)
  have hPC : (P : Subgroup G) ≤ C := (sylow_le_involution_centralizer_iff P t).mpr hP
  have hsurj : Function.Surjective toSylow := by
    intro R
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq C (P.subtype hPC) R
    have hle' := Sylow.smul_le hPC g
    have hfix : g • P ∈ X := mem_fixedBy.mpr (Sylow.smul_eq_iff_mem_normalizer.mpr
      (centralizer_le_normalizer _ ((sylow_le_involution_centralizer_iff (g • P) t).mp hle')))
    exact ⟨⟨g • P, hfix⟩, (Sylow.smul_subtype hPC g).symm.trans hg⟩
  have he := Nat.card_congr (Equiv.ofBijective toSylow ⟨hinj, hsurj⟩)
  change Nat.card X ∣ Nat.card G
  rw [he]
  exact ((P.subtype hPC).card_dvd_index.trans (P.subtype hPC).toSubgroup.index_dvd_card).trans
    C.card_subgroup_dvd_card

private theorem simple_sylow_eleven_false
    (hG : Nat.card G = 2464 ∨ Nat.card G = 3432) : False := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  let X := Sylow 11 G
  let d := Nat.card X
  let N := normalizer (P : Set G)
  have hP (Q : Sylow 11 G) : Nat.card Q = 11 := by
    rcases hG with hn | hn <;> rw [Q.card_eq_multiplicity, hn] <;> decide +kernel
  have hproper : N ≠ ⊤ := by
    intro ht
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp ht
    have hh := hP P
    change Nat.card P.toSubgroup = 11 at hh
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | hb
    · rw [hb, card_bot] at hh
      omega
    · rw [hb, card_top] at hh
      rcases hG with h | h <;> omega
  have hd : 1 < d := by
    rw [show d = N.index from P.card_eq_index_normalizer]
    exact one_lt_index_of_ne_top hproper
  let f := MulAction.toPermHom G X
  have hker : f.ker ≤ N := by
    intro x hx
    exact Sylow.smul_eq_iff_mem_normalizer.mp
      (congrArg (fun v : Perm X => v P) (MonoidHom.mem_ker.mp hx))
  have hf : Function.Injective f := f.ker_eq_bot_iff.mp
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker).resolve_right
      fun ht => hproper (top_unique (ht ▸ hker)))
  have hfac : Nat.card G ∣ d.factorial := by
    have hh := card_dvd_of_injective f hf
    rwa [Nat.card_perm] at hh
  have hidx : d ∣ Nat.card G / 11 := by
    rw [← hP P, ← P.toSubgroup.index_eq_card_div]
    exact P.card_dvd_index
  have hm := card_sylow_modEq_one 11 G
  change d ≡ 1 [MOD 11] at hm
  have hcases : (Nat.card G = 2464 ∧ d = 56) ∨ (Nat.card G = 3432 ∧ d = 78) := by
    rcases hG with h | h
    · left
      refine ⟨h, ?_⟩
      rw [h] at hidx
      have hcheck : ∀ i ∈ (224 : ℕ).divisors, 1 < i → i ≡ 1 [MOD 11] → i = 56 := by decide +kernel
      exact hcheck d (Nat.mem_divisors.mpr ⟨hidx, by decide⟩) hd hm
    · right
      refine ⟨h, ?_⟩
      rw [h] at hidx hfac
      have hcheck : ∀ i ∈ (312 : ℕ).divisors, 1 < i → i ≡ 1 [MOD 11] →
          i = 12 ∨ i = 78 := by decide +kernel
      rcases hcheck d (Nat.mem_divisors.mpr ⟨hidx, by decide⟩) hd hm with he | he
      · exact ((by decide +kernel : ¬ 3432 ∣ (12 : ℕ).factorial) (he ▸ hfac)).elim
      · exact he
  have hN : Nat.card N = 44 := by
    have hh : Nat.card N * d = Nat.card G := by
      rw [show d = N.index from P.card_eq_index_normalizer, card_mul_index]
    rcases hcases with ⟨hn, hc⟩ | ⟨hn, hc⟩ <;> rw [hn, hc] at hh <;> omega
  obtain ⟨t, ht, htP⟩ := exists_centralizing_involution_eleven P (hP P) hN
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hne : t ≠ 1 := by intro he; simp [he] at ht
  let k := Nat.card (fixedBy X t)
  have hlt : k < d := order1040_simple_fixedBy_sylow_lt hne hd
  have h4 := simple_involution_card_fixedBy_modEq_four (X := X)
    (G := G) (by rcases hG with h | h <;> omega) hsq
  have h11 := card_fixedBy_sylow_modEq_one_of_centralizes P (hP P) htP
  change k % 4 = d % 4 at h4
  change k % 11 = 1 % 11 at h11
  have hk : (Nat.card G = 2464 ∧ d = 56 ∧ k = 12) ∨
      (Nat.card G = 3432 ∧ d = 78 ∧ k = 34) := by
    rcases hcases with ⟨hn, hc⟩ | ⟨hn, hc⟩
    · exact Or.inl ⟨hn, hc, by omega⟩
    · exact Or.inr ⟨hn, hc, by omega⟩
  have hall (Q : Sylow 11 G) (hQ : Q ∈ fixedBy X t) : t ∈ centralizer (Q : Set G) := by
    apply (involution_centralizes_or_inverts_prime_subgroup (Q : Subgroup G) (hP Q) hsq
      (Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp hQ))).resolve_right
    intro hi
    have hbound : k ≤ 1 + (d - 1) / 11 :=
      card_fixedBy_sylow_le_of_inverts Q (hP Q) (by decide) hi
    rcases hk with ⟨_, hc, h⟩ | ⟨_, hc, h⟩ <;> omega
  have hdiv : k ∣ Nat.card G := card_fixedBy_dvd_card_of_centralizes P htP hall
  rcases hk with ⟨hn, _, he⟩ | ⟨hn, _, he⟩ <;> rw [hn, he] at hdiv <;> omega

end

/-- The two orders excluded by the centralizing involution argument. -/
def cumulativeTwelveElevenFixedOrders : Finset ℕ := {2464, 3432}

private def elevenWitnessPrime (m : ℕ) : ℕ :=
  match m with
  | 66 | 132 | 154 | 308 | 616 => 11
  | 78 | 156 | 286 | 312 | 429 | 572 | 858 | 1144 => 13
  | _ => 0

private abbrev elevenDivisorCertificate (m : ℕ) : Prop :=
  let p := elevenWitnessPrime m
  p ∈ m.primeFactors ∧
    ∀ d ∈ (m / p ^ m.factorization p).divisors, d ≡ 1 [MOD p] →
      (d = 1 ∨ (d ≤ 32 ∧ ¬ m ∣ d.factorial) ∨ (m.factorization p = 1 ∧
        ((m / d).Coprime (p - 1) ∨ (d = p + 1 ∧ ¬ m / d ∣ p * (p - 1)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem eleven_divisor_cases : ∀ n ∈ cumulativeTwelveElevenFixedOrders, ∀ m ∈ n.divisors,
    m.primeFactors.card ≤ 2 ∨ m ∈ ({264, 1232, 1716, 2464, 3432} : Finset ℕ) ∨ elevenDivisorCertificate m := by
  decide +kernel

private theorem false_of_eleven_exception (G : FiniteGrp.{0}) [IsSimpleGroup G]
    {m : ℕ} (hG : Nat.card G = m) (hm : m ∈ ({264, 1232, 1716, 2464, 3432} : Finset ℕ)) : False := by
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact false_of_proper_normal_size (order_two_hundred_sixty_four_has_normal_eleven G hG)
      (by decide) (by rw [hG]; decide)
  · exact false_of_proper_normal_size (order1232_has_normal_eleven G hG)
      (by decide) (by rw [hG]; decide)
  · exact false_of_proper_normal_size (order1716_normal_thirteen G hG)
      (by decide) (by rw [hG]; decide)
  · exact simple_sylow_eleven_false (Or.inl hG)
  · exact simple_sylow_eleven_false (Or.inr hG)

/-- All groups of divisor orders of 2464 and 3432 are solvable. -/
theorem isSolvable_of_dvd_cumulativeTwelveElevenFixedOrder {n : ℕ}
    (hn : n ∈ cumulativeTwelveElevenFixedOrders) (G : FiniteGrp.{0}) (hG : Nat.card G ∣ n) :
    Group.IsSolvable G := by
  refine isSolvable_of_simple_divisor_orders (n := Nat.card G) ?_ G rfl
  intro H hH hsimple
  let : IsSimpleGroup H := hsimple
  have hpos : ∀ i ∈ cumulativeTwelveElevenFixedOrders, 0 < i := by decide +kernel
  rcases eleven_divisor_cases n hn _ (Nat.mem_divisors.mpr ⟨hH.trans hG, (hpos n hn).ne'⟩)
    with htwo | hexc | ⟨hp, hcert⟩
  · exact isSolvable_of_primeFactors_card_le_two H htwo
  · exact (false_of_eleven_exception H rfl hexc).elim
  · by_contra hns
    obtain ⟨d, hd, hmod, hgt, hfac, hprime⟩ := exists_simple_sylow_count hns rfl hp
    rcases hcert d hd hmod with h | ⟨_, h⟩ | ⟨he, hc | ⟨hs, hdiv⟩⟩
    · omega
    · exact h hfac
    · exact (hprime he).1 hc
    · exact hdiv ((hprime he).2 hs)

end Erdos1160

/-- info: 'Erdos1160.isSolvable_of_dvd_cumulativeTwelveElevenFixedOrder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isSolvable_of_dvd_cumulativeTwelveElevenFixedOrder
