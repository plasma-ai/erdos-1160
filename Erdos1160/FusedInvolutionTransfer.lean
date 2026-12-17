module

public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Transfer

import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SelfCentralizingOddHall
import Mathlib.Tactic.IntervalCases

/-!
# Transfer of an involution fused in a Sylow subgroup

When the involution's conjugates in a Sylow two subgroup are all conjugate
there, every transfer factor has the same image as the corresponding
power of the involution. At Sylow order sixteen, a centralizer of order
four places the involution outside the Frattini subgroup.
-/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160

private theorem isCyclic_of_frattini_quotient {P : Type*} [Group P] [Finite P]
    (h : IsCyclic (P ⧸ frattini P)) : IsCyclic P := by
  let q := QuotientGroup.mk' (frattini P)
  obtain ⟨y, hy⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (frattini P) y
  have hmap : (zpowers x).map q = ⊤ := by
    rw [MonoidHom.map_zpowers, show q x = y from hx, hy]
  have hsup := congrArg (Subgroup.comap q) hmap
  rw [Subgroup.comap_map_eq, Subgroup.comap_top, QuotientGroup.ker_mk'] at hsup
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, frattini_nongenerating hsup⟩

private theorem not_mem_frattini_of_centralizer_card_four {P : Type} [Group P] [Finite P]
    (hP : Nat.card P = 16) (t : P)
    (hcent : Nat.card (centralizer ({t} : Set P)) = 4) : t ∉ frattini P := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := frattini P
  have hnotcyclic : ¬ IsCyclic P := by
    intro hcyclic
    have he : centralizer ({t} : Set P) = ⊤ :=
      top_unique fun x _ => mem_centralizer_singleton_iff.mpr (hcyclic.isMulCommutative.is_comm.comm x t)
    rw [he, Subgroup.card_top, hP] at hcent
    omega
  have hlarge (h : Nat.card F = 8 ∨ Nat.card F = 16) : False := by
    have hmul := F.card_mul_index
    rw [F.index_eq_card, hP] at hmul
    have hd : Nat.card (P ⧸ F) ∣ 2 := by
      rcases h with h | h
      · have hQ : Nat.card (P ⧸ F) = 2 := by rw [h] at hmul; omega
        rw [hQ]
      · have hQ : Nat.card (P ⧸ F) = 1 := by rw [h] at hmul; omega
        rw [hQ]
        exact one_dvd 2
    exact hnotcyclic (isCyclic_of_frattini_quotient (isCyclic_of_card_dvd_prime hd))
  have hF : Nat.card F ∣ 2 ∨ Nat.card F = 4 := by
    have hd := F.card_subgroup_dvd_card
    rw [hP] at hd
    change Nat.card F ∣ 2 ^ 4 at hd
    obtain ⟨a, ha, hcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hcases : Nat.card F ∣ 2 ∨ Nat.card F = 4 ∨ Nat.card F = 8 ∨ Nat.card F = 16 := by
      rw [hcard]
      interval_cases a <;> decide
    rcases hcases with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hlarge (Or.inl h)).elim
    · exact (hlarge (Or.inr h)).elim
  have hAut : Nat.card (MulAut F) ∣ 6 := by
    rcases hF with h | h
    · let : IsCyclic F := isCyclic_of_card_dvd_prime h
      rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
      · rw [IsCyclic.card_mulAut, h]
        decide
      · rw [IsCyclic.card_mulAut, h]
        decide
    · exact card_mulAut_prime_square_dvd Nat.prime_two h
  intro ht
  let f := MulAut.conjNormal (H := F)
  have hker : f.ker ≤ centralizer ({t} : Set P) := by
    rw [conjNormal_ker_eq_centralizer F]
    exact centralizer_le (Set.singleton_subset_iff.mpr ht)
  have hk : Nat.card f.ker ≤ 4 :=
    (Nat.card_le_card_of_injective (Subgroup.inclusion hker)
      (Subgroup.inclusion_injective hker)).trans_eq hcent
  have hprod := Subgroup.card_ker_mul_card_range f
  rw [hP] at hprod
  have hR16 : Nat.card f.range ∣ 16 := ⟨Nat.card f.ker, hprod.symm.trans (mul_comm _ _)⟩
  have hR6 : Nat.card f.range ∣ 6 := f.range.card_subgroup_dvd_card.trans hAut
  have hr : Nat.card f.range ≤ 2 := Nat.le_of_dvd (by decide : 0 < Nat.gcd 16 6)
    (Nat.dvd_gcd hR16 hR6)
  have h := Nat.mul_le_mul hk hr
  omega

private theorem transfer_involution_eq_pow_of_fusion {G A : Type*} [Group G] [Finite G]
    [CommGroup A] (S : Subgroup G) (φ : S →* A) (t : S) (ht : t ^ 2 = 1)
    (hf : ∀ (a : G) (ha : a⁻¹ * (t : G) * a ∈ S), φ ⟨a⁻¹ * (t : G) * a, ha⟩ = φ t) :
    MonoidHom.transfer φ (t : G) = φ t ^ S.index := by
  classical
  let x := (t : G)
  let : Fintype (Quotient (orbitRel (zpowers x) (G ⧸ S))) := Fintype.ofFinite _
  have hx : x ^ 2 = 1 := congrArg Subtype.val ht
  have hφ : φ t ^ 2 = 1 := by rw [← map_pow, ht, map_one]
  change MonoidHom.transfer φ x = φ t ^ S.index
  rw [S.index_eq_sum_minimalPeriod x, ← Finset.prod_pow_eq_pow_sum,
    MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  apply Finset.prod_congr rfl
  intro q _
  have hd : Function.minimalPeriod (x • ·) q.out ∣ 2 := by
    rw [← pow_smul_eq_iff_minimalPeriod_dvd, hx, one_smul]
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · simp only [h, pow_one]
    exact hf q.out.out _
  · simp only [h, hx, mul_one, inv_mul_cancel]
    change φ (1 : S) = φ t ^ 2
    rw [map_one, hφ]

/-- If an involution with centralizer of order four in a Sylow subgroup
of order sixteen has no further fusion there, a normal subgroup of
index two excludes it. -/
theorem exists_normal_index_two_of_fused_sylow_sixteen_involution
    {G : Type} [Group G] [Finite G] [Fact (Nat.Prime 2)]
    (S : Sylow 2 G) (hS : Nat.card S = 16) (t : S) (ht : t ^ 2 = 1)
    (hcent : Nat.card (centralizer ({t} : Set S)) = 4)
    (hfuse : ∀ (a : G) (ha : a⁻¹ * (t : G) * a ∈ (S : Subgroup G)),
      ∃ s : S, (⟨a⁻¹ * (t : G) * a, ha⟩ : S) = s⁻¹ * t * s) :
    ∃ N : Subgroup G, N.Normal ∧ N.index = 2 ∧ (t : G) ∉ N := by
  classical
  have htF := not_mem_frattini_of_centralizer_card_four hS t hcent
  have hM : ∃ M : Subgroup S, IsCoatom M ∧ t ∉ M := by
    by_contra! h
    apply htF
    rw [frattini, Order.radical, Subgroup.mem_iInf]
    intro M
    rw [Subgroup.mem_iInf]
    exact h M
  obtain ⟨M, hM, htM⟩ := hM
  let : Group.IsNilpotent S := S.isPGroup'.isNilpotent
  let : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
  have hQ : Nat.card (S ⧸ M) = 2 := S.isPGroup'.isCoatom_iff_index_eq_prime.mp hM
  let : IsCyclic (S ⧸ M) := isCyclic_of_prime_card hQ
  let : CommGroup (S ⧸ M) := IsCyclic.commGroup
  let φ := QuotientGroup.mk' M
  let f := MonoidHom.transfer φ
  have hφ : ∀ (a : G) (ha : a⁻¹ * (t : G) * a ∈ (S : Subgroup G)),
      φ ⟨a⁻¹ * (t : G) * a, ha⟩ = φ t := by
    intro a ha
    obtain ⟨s, hs⟩ := hfuse a ha
    change φ (⟨a⁻¹ * (t : G) * a, ha⟩ : S) = φ t
    rw [hs]
    simp [mul_comm, mul_left_comm]
  have htransfer := transfer_involution_eq_pow_of_fusion (S : Subgroup G) φ t ht hφ
  have hφsq : φ t ^ 2 = 1 := by rw [← map_pow, ht, map_one]
  have hind : (S : Subgroup G).index = 2 * ((S : Subgroup G).index / 2) + 1 := by
    have h := S.not_dvd_index
    omega
  have hf : f (t : G) = φ t := by
    change MonoidHom.transfer φ (t : G) = φ t
    rw [htransfer, hind, pow_add, pow_mul, hφsq, one_pow, pow_one, one_mul]
  have hnt : f (t : G) ≠ 1 := by
    rw [hf]
    exact fun h => htM ((QuotientGroup.eq_one_iff t).mp h)
  have hcard : Nat.card f.range = 2 := by
    have hd := f.range.card_subgroup_dvd_card
    change Nat.card f.range ∣ Nat.card (S ⧸ M) at hd
    rw [hQ] at hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · have he := f.range.eq_bot_of_card_eq h
      have hm : f (t : G) ∈ f.range := ⟨(t : G), rfl⟩
      exact (hnt (Subgroup.mem_bot.mp (he ▸ hm))).elim
    · exact h
  exact ⟨f.ker, inferInstance, (Subgroup.index_ker f).trans hcard,
    fun h => hnt (MonoidHom.mem_ker.mp h)⟩

end Erdos1160

/-- info: 'Erdos1160.exists_normal_index_two_of_fused_sylow_sixteen_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_index_two_of_fused_sylow_sixteen_involution
