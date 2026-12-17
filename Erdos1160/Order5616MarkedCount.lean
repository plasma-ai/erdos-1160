module

public import Erdos1160.Order5616SylowActions
public import Erdos1160.Order5616Involutions
import all Erdos1160.Order2520MoverGeneration
import Mathlib.GroupTheory.Perm.Centralizer

/-! # Counting the marked normalizer of order 39 and an outside involution -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order5616

local instance order5616MarkPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance order5616MarkPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev N {d : ℕ} (v : Perm (Fin d)) := normalizer (zpowers v : Set (Perm (Fin d)))
private noncomputable abbrev T {d : ℕ} (v : Perm (Fin d)) : Sylow 3 (N v) := default

def normalizerBudget (d k : ℕ) := (d - k * 13).factorial * 13 ^ k * k.factorial * 12

private theorem mark_card_dvd {d k : ℕ} (hk : 0 < k) (v : Perm (Fin d))
    (hv : v.cycleType = Multiset.replicate k 13) : Nat.card (N v) ∣ normalizerBudget d k := by
  let C := zpowers v
  have hp : orderOf v = 13 := by
    rw [← Perm.lcm_cycleType, hv]
    exact Nat.dvd_antisymm (Multiset.lcm_dvd.mpr (fun a ha => by rw [(Multiset.mem_replicate.mp ha).2]))
      (Multiset.dvd_lcm (Multiset.mem_replicate.mpr ⟨hk.ne', rfl⟩))
  have hC : Nat.card C = 13 := (Nat.card_zpowers v).trans hp
  have hs : (Multiset.replicate k 13 : Multiset ℕ).toFinset = {13} := by ext a; simp [hk.ne']
  have hc : Nat.card (centralizer ({v} : Set (Perm (Fin d)))) = (d - k * 13).factorial * 13 ^ k * k.factorial := by
    rw [Perm.nat_card_centralizer, hv, hs, Finset.prod_singleton, Multiset.prod_replicate,
      Multiset.count_replicate_self, Fintype.card_fin, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  let f := C.normalizerMonoidHom
  have hker : Nat.card f.ker = (d - k * 13).factorial * 13 ^ k * k.factorial := by
    change Nat.card C.normalizerMonoidHom.ker = _
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set (Perm (Fin d))))).toEquiv]
    change Nat.card (centralizer ((zpowers v : Subgroup (Perm (Fin d))) : Set (Perm (Fin d)))) = _
    rw [zpowers_eq_closure, centralizer_closure, hc]
  have haut : Nat.card (MulAut C) = 12 := by
    let : IsCyclic C := isCyclic_of_prime_card (p := 13) hC
    rw [IsCyclic.card_mulAut, hC]; decide +kernel
  change Nat.card (normalizer (C : Set (Perm (Fin d)))) ∣ _
  rw [← Subgroup.card_ker_mul_card_range f, hker]
  exact Nat.mul_dvd_mul_left _ (haut ▸ f.range.card_subgroup_dvd_card)

private def model {d : ℕ} (v : Perm (Fin d)) (a : T v) (t : Involution d) :=
  (zpowers v ⊔ zpowers ((a : N v) : Perm (Fin d))) ⊔ zpowers t.val

private theorem mark_cover {d k : ℕ} (G : FiniteGrp.{0}) (hG : Nat.card G = 5616)
    (hc : HasCycleAction d k G) (v : Perm (Fin d)) (hv : v.cycleType = Multiset.replicate k 13) :
    ∃ (a : T v) (t : Involution d), Nonempty (G ≃* ↥(model v a t)) := by
  classical
  obtain ⟨hs, hn, f, z, hf, hz, ht⟩ := hc
  let : IsSimpleGroup G := hs
  let P : Sylow 13 G := Sylow.ofCard (zpowers z) (by rw [Nat.card_zpowers, hz, hG]; decide +kernel)
  let H := normalizer (P : Set G)
  obtain ⟨hp, hH, hmax⟩ := thirteen_structure hG hn P
  change IsCoatom H at hmax
  obtain ⟨b, hb⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq (ht.trans hv.symm))
  let F := (MulAut.conj b).toMonoidHom.comp f
  have hF : Function.Injective F := (MulAut.conj b).injective.comp hf
  have hPF : P.toSubgroup.map F = zpowers v := by
    change (zpowers z).map F = _
    rw [MonoidHom.map_zpowers]; change zpowers (b * f z * b⁻¹) = _; rw [hb]
  have hHM : H.map F ≤ N v := by
    change H.map F ≤ normalizer (zpowers v : Set (Perm (Fin d)))
    rw [← hPF]; exact Subgroup.le_normalizer_map F
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [hH]; decide)
  have hx' : orderOf (x : G) = 3 := (Subgroup.orderOf_coe x).trans hx
  let J := P.toSubgroup ⊔ zpowers (x : G)
  have hJP : 13 ∣ Nat.card J := hp ▸ card_dvd_of_le (show P.toSubgroup ≤ J from le_sup_left)
  have hJx : 3 ∣ Nat.card J := (Nat.card_zpowers _).trans hx' ▸ card_dvd_of_le (show zpowers (x : G) ≤ J from le_sup_right)
  have h39 : 39 ∣ Nat.card J := (by decide : Nat.Coprime 13 3).mul_dvd_of_dvd_of_dvd hJP hJx
  have hJ : J = H := eq_of_le_of_card_ge (sup_le P.le_normalizer (zpowers_le.mpr x.property))
    (hH ▸ Nat.le_of_dvd Nat.card_pos h39)
  let y : N v := ⟨F x, hHM ⟨x, x.property, rfl⟩⟩
  have hy : Nat.card (zpowers y) = 3 ^ 1 := (Nat.card_zpowers y).trans
    ((Subgroup.orderOf_coe y).symm.trans ((orderOf_injective F hF _).trans hx'))
  obtain ⟨S, hS⟩ := (IsPGroup.of_card hy).exists_le_sylow
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq (N v) S (T v)
  let Y := MulAut.conj m y
  let a : T v := ⟨Y, hm ▸ (show Y ∈ m • S from ⟨y, hS (mem_zpowers _), rfl⟩)⟩
  let F' := (MulAut.conj (m : Perm (Fin d))).toMonoidHom.comp F
  have hf' : Function.Injective F' := (MulAut.conj (m : Perm (Fin d))).injective.comp hF
  have hpf' : P.toSubgroup.map F' = zpowers v := by
    rw [show P.toSubgroup.map F' = (P.toSubgroup.map F).map _ from (Subgroup.map_map _ _ _).symm, hPF]
    exact mem_normalizer_iff_map_conj_eq.mp m.property
  have hmodel : H.map F' = zpowers v ⊔ zpowers ((a : N v) : Perm (Fin d)) := by
    rw [← hJ]; change (P.toSubgroup ⊔ zpowers (x : G)).map F' = _
    rw [Subgroup.map_sup, hpf', MonoidHom.map_zpowers]; rfl
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨i, hi⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; decide)
  obtain ⟨u, hu, hout⟩ := Order2520.exists_involution_outside H hmax.1 i hi
  have hgen : H ⊔ zpowers u = ⊤ := hmax.2 _ (lt_of_le_of_ne le_sup_left fun h => hout (by
    rw [h]; exact (show zpowers u ≤ H ⊔ zpowers u from le_sup_right) (mem_zpowers u)))
  let t : Involution d := ⟨F' u, by rw [← map_pow, ← hu, pow_orderOf_eq_one, map_one]⟩
  have hr : F'.range = model v a t := by
    rw [← Subgroup.map_top, ← hgen, Subgroup.map_sup, hmodel, MonoidHom.map_zpowers]; rfl
  exact ⟨a, t, ⟨(MonoidHom.ofInjective hf').trans (MulEquiv.subgroupCongr hr)⟩⟩

theorem cycle_action_count {d k : ℕ} (hk : 0 < k) (hkd : k * 13 ≤ d) :
    gWith (HasCycleAction d k) 5616 ≤ 3 ^ (normalizerBudget d k).factorization 3 * involutionBudget d := by
  classical
  obtain ⟨v, hv⟩ := (Perm.exists_with_cycleType_iff (Fin d) (m := Multiset.replicate k 13)).mpr
    ⟨by simpa [Multiset.sum_replicate] using hkd, fun a ha => by rw [(Multiset.mem_replicate.mp ha).2]; decide⟩
  let code (x : T v × Involution d) := cls (FiniteGrp.of ↥(model v x.1 x.2))
  have hcov : classesWith (HasCycleAction d k) 5616 ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hc⟩, rfl⟩
    obtain ⟨a, t, he⟩ := mark_cover G hG hc v hv
    exact ⟨⟨a, t⟩, ((cls_eq_iff G _).mpr he).symm⟩
  have hpos : normalizerBudget d k ≠ 0 := by unfold normalizerBudget; positivity
  have hb : Nat.card (T v) ≤ 3 ^ (normalizerBudget d k).factorization 3 := by
    rw [(T v).card_eq_multiplicity]
    exact Nat.pow_le_pow_right (by decide) (((Nat.factorization_le_iff_dvd Nat.card_pos.ne' hpos).mpr
      (mark_card_dvd hk v hv)) 3)
  have hcard : Nat.card (T v × Involution d) ≤ 3 ^ (normalizerBudget d k).factorization 3 * involutionBudget d := by rw [Nat.card_prod]; exact Nat.mul_le_mul hb (card_involution_le d)
  exact (Set.ncard_le_ncard hcov (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hcard)

end Erdos1160.Order5616
