module

public import Erdos1160.Order5040SevenOvergroups
public import Erdos1160.Order5616Involutions
import Mathlib.GroupTheory.Perm.Centralizer

/-! # Counting order 5040 groups with an index-fifteen subgroup -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order5040

local instance order5040DegreePrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance order5040DegreePrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance order5040DegreePrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance order5040DegreePrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

def HasCycleAction (d k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ Nat.card (Sylow 7 G) = 120 ∧ ∃ (f : G →* Perm (Fin d)) (z : G),
    Function.Injective f ∧ orderOf z = 7 ∧ (f z).cycleType = Multiset.replicate k 7

theorem actions_of_fifteen (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 5040)
    (hcount : Nat.card (Sylow 7 G) = 120) (f : G →* Perm (Fin 15)) (hf : Function.Injective f) :
    HasCycleAction 15 1 G ∨ HasCycleAction 15 2 G := by
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 (by rw [hG]; decide)
  have ho := (orderOf_injective f hf z).trans hz
  have ht := Perm.cycleType_of_pow_prime_eq_one (ho ▸ pow_orderOf_eq_one (f z))
  have hs := (f z).sum_cycleType_le
  rw [Fintype.card_fin, ht, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hs
  have hn : (f z).cycleType.card ≠ 0 := fun h => by
    rw [Perm.card_cycleType_eq_zero.mp h, orderOf_one] at ho; contradiction
  have h : (f z).cycleType.card = 1 ∨ (f z).cycleType.card = 2 := by omega
  rcases h with h | h
  · exact Or.inl ⟨inferInstance, hcount, f, z, hf, hz, h ▸ ht⟩
  · exact Or.inr ⟨inferInstance, hcount, f, z, hf, hz, h ▸ ht⟩

private abbrev N {d : ℕ} (v : Perm (Fin d)) := normalizer (zpowers v : Set (Perm (Fin d)))

def normalizerBudget (d k : ℕ) := (d - k * 7).factorial * 7 ^ k * k.factorial * 6

private theorem mark_card_dvd {d k : ℕ} (hk : 0 < k) (v : Perm (Fin d))
    (hv : v.cycleType = Multiset.replicate k 7) : Nat.card (N v) ∣ normalizerBudget d k := by
  let C := zpowers v
  have hp : orderOf v = 7 := by
    rw [← Perm.lcm_cycleType, hv]
    exact Nat.dvd_antisymm (Multiset.lcm_dvd.mpr (fun a ha => by rw [(Multiset.mem_replicate.mp ha).2]))
      (Multiset.dvd_lcm (Multiset.mem_replicate.mpr ⟨hk.ne', rfl⟩))
  have hC : Nat.card C = 7 := (Nat.card_zpowers v).trans hp
  have hs : (Multiset.replicate k 7 : Multiset ℕ).toFinset = {7} := by ext a; simp [hk.ne']
  have hc : Nat.card (centralizer ({v} : Set (Perm (Fin d)))) = (d - k * 7).factorial * 7 ^ k * k.factorial := by
    rw [Perm.nat_card_centralizer, hv, hs, Finset.prod_singleton, Multiset.prod_replicate,
      Multiset.count_replicate_self, Fintype.card_fin, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  let f := C.normalizerMonoidHom
  have hker : Nat.card f.ker = (d - k * 7).factorial * 7 ^ k * k.factorial := by
    change Nat.card C.normalizerMonoidHom.ker = _
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set (Perm (Fin d))))).toEquiv]
    change Nat.card (centralizer ((zpowers v : Subgroup (Perm (Fin d))) : Set (Perm (Fin d)))) = _
    rw [zpowers_eq_closure, centralizer_closure, hc]
  have haut : Nat.card (MulAut C) = 6 := by
    let : IsCyclic C := isCyclic_of_prime_card (p := 7) hC
    rw [IsCyclic.card_mulAut, hC]; decide +kernel
  change Nat.card (normalizer (C : Set (Perm (Fin d)))) ∣ _
  rw [← Subgroup.card_ker_mul_card_range f, hker]
  exact Nat.mul_dvd_mul_left _ (haut ▸ f.range.card_subgroup_dvd_card)


private def model {d : ℕ} (v : Perm (Fin d)) (a b : N v) (w : Perm (Fin d)) :=
  ((zpowers v ⊔ zpowers (a : Perm (Fin d))) ⊔ zpowers (b : Perm (Fin d))) ⊔ zpowers w

private theorem mark_cover {d k : ℕ} (G : FiniteGrp.{0}) (hG : Nat.card G = 5040)
    (hc : HasCycleAction d k G) (v : Perm (Fin d)) (hv : v.cycleType = Multiset.replicate k 7) :
    ∃ (a b : N v) (w : Perm (Fin d)), Nonempty (G ≃* ↥(model v a b w)) := by
  classical
  obtain ⟨hs, hcount, f, z, hf, hz, ht⟩ := hc
  let : IsSimpleGroup G := hs
  let P : Sylow 7 G := Sylow.ofCard (zpowers z) (by rw [Nat.card_zpowers, hz, hG]; decide +kernel)
  let H := normalizer (P : Set G)
  have hcH := H.card_mul_index
  rw [← P.card_eq_index_normalizer, hcount, hG] at hcH
  have hH : Nat.card H = 42 := by omega
  obtain ⟨b, hb⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq (ht.trans hv.symm))
  let F := (MulAut.conj b).toMonoidHom.comp f
  have hF : Function.Injective F := (MulAut.conj b).injective.comp hf
  have hPF : P.toSubgroup.map F = zpowers v := by
    change (zpowers z).map F = _
    rw [MonoidHom.map_zpowers]; change zpowers (b * f z * b⁻¹) = _; rw [hb]
  have hHM : H.map F ≤ N v := by
    change H.map F ≤ normalizer (zpowers v : Set (Perm (Fin d)))
    rw [← hPF]; exact Subgroup.le_normalizer_map F
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [hH]; decide)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [hH]; decide)
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [hG]; decide)
  let J := (P.toSubgroup ⊔ zpowers (a : G)) ⊔ zpowers (b : G)
  have h7 : 7 ∣ Nat.card J := (Nat.card_zpowers _).trans hz ▸
    card_dvd_of_le (show P.toSubgroup ≤ J from le_sup_left.trans le_sup_left)
  have h2 : 2 ∣ Nat.card J := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe a).trans ha) ▸
    card_dvd_of_le (show zpowers (a : G) ≤ J from le_sup_right.trans le_sup_left)
  have h3 : 3 ∣ Nat.card J := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe b).trans hb) ▸
    card_dvd_of_le (show zpowers (b : G) ≤ J from le_sup_right)
  have h42 : 42 ∣ Nat.card J := by
    have h6 : 6 ∣ Nat.card J := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
    exact (by decide : Nat.Coprime 6 7).mul_dvd_of_dvd_of_dvd h6 h7
  have hJ : J = H := eq_of_le_of_card_ge (sup_le
    (sup_le P.le_normalizer (zpowers_le.mpr a.property)) (zpowers_le.mpr b.property))
    (hH ▸ Nat.le_of_dvd Nat.card_pos h42)
  let L := H ⊔ zpowers w
  have h5 : 5 ∣ Nat.card L := (Nat.card_zpowers _).trans hw ▸
    card_dvd_of_le (show zpowers w ≤ L from le_sup_right)
  have hgen : L = ⊤ := by
    by_contra hproper
    have hlt : H < L := lt_of_le_of_ne le_sup_left (fun h => by rw [← h, hH] at h5; contradiction)
    have hi := seven_overgroup_index hG hcount P L hlt hproper
    have hh := L.card_mul_index
    rw [hi, hG] at hh
    have h336 : Nat.card L = 336 := by omega
    rw [h336] at h5; contradiction
  let A : N v := ⟨F a, hHM ⟨a, a.property, rfl⟩⟩
  let B : N v := ⟨F b, hHM ⟨b, b.property, rfl⟩⟩
  have hr : F.range = model v A B (F w) := by
    rw [← Subgroup.map_top, ← hgen]; change (H ⊔ zpowers w).map F = _
    rw [← hJ]; change (((P.toSubgroup ⊔ zpowers (a : G)) ⊔ zpowers (b : G)) ⊔ zpowers w).map F = _
    rw [Subgroup.map_sup, Subgroup.map_sup, Subgroup.map_sup, hPF,
      MonoidHom.map_zpowers, MonoidHom.map_zpowers, MonoidHom.map_zpowers]; rfl
  exact ⟨A, B, F w, ⟨(MonoidHom.ofInjective hF).trans (MulEquiv.subgroupCongr hr)⟩⟩

theorem cycle_action_count {d k : ℕ} (hk : 0 < k) (hkd : k * 7 ≤ d) :
    gWith (HasCycleAction d k) 5040 ≤ normalizerBudget d k ^ 2 * d.factorial := by
  classical
  obtain ⟨v, hv⟩ := (Perm.exists_with_cycleType_iff (Fin d) (m := Multiset.replicate k 7)).mpr
    ⟨by simpa [Multiset.sum_replicate] using hkd, fun a ha => by rw [(Multiset.mem_replicate.mp ha).2]; decide⟩
  let code (x : (N v × N v) × Perm (Fin d)) := cls (FiniteGrp.of ↥(model v x.1.1 x.1.2 x.2))
  have hcov : classesWith (HasCycleAction d k) 5040 ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hc⟩, rfl⟩
    obtain ⟨a, b, t, he⟩ := mark_cover G hG hc v hv
    exact ⟨⟨⟨a, b⟩, t⟩, ((cls_eq_iff G _).mpr he).symm⟩
  have hp : 0 < normalizerBudget d k := by unfold normalizerBudget; positivity
  have hb := Nat.le_of_dvd hp (mark_card_dvd hk v hv)
  have hcard : Nat.card ((N v × N v) × Perm (Fin d)) ≤ normalizerBudget d k ^ 2 * d.factorial := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_perm, Nat.card_fin, pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hb hb)
  exact (Set.ncard_le_ncard hcov (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hcard)

end Erdos1160.Order5040
