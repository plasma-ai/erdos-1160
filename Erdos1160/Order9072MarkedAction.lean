module

public import Erdos1160.Order4536NormalizerMarks
public import Erdos1160.SharedSylowDegreeBound
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1260SimpleDivisors

@[expose] public section

open Equiv Subgroup
namespace Erdos1160.Order9072

local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem seven_structure (hG : Nat.card G = 9072) (hns : ¬ Group.IsSolvable G) (P : Sylow 7 G) :
    Nat.card P = 7 ∧ (Nat.card (normalizer (P : Set G)) = 252 ∨ Nat.card (normalizer (P : Set G)) = 56) ∧
    IsCoatom (normalizer (P : Set G)) := by
  obtain ⟨hp, hn, hd, htest⟩ := actual_incidence_conditions (a := 1296) 2 (by decide : 2 < 9072)
    hG (by decide) (by decide) hns P
  have test : ∀ r ∈ (1296 : ℕ).divisors, primeSylowIncidenceConditions 2 9072 7 r →
      r = 36 ∨ r = 162 := by decide +kernel
  have hr := test _ hd htest
  let N := normalizer (P : Set G)
  have hc : Nat.card N = 252 ∨ Nat.card N = 56 := hr.imp (fun h => by simpa only [h] using hn)
    (fun h => by simpa only [h] using hn)
  refine ⟨hp, hc, ?_⟩
  change IsCoatom N
  refine ⟨?_, ?_⟩
  · intro h
    rw [h, card_top, hG] at hc; omega
  intro M hlt
  by_contra hproper
  have hNM : N ≤ M := hlt.le
  have hPM := P.le_normalizer.trans hNM
  let R := P.subtype hPM
  have hRN : normalizer (R : Set M) = N.subgroupOf M := (subgroupOf_normalizer_eq hPM).symm
  have hNc : Nat.card (normalizer (R : Set M)) = Nat.card N := by
    rw [hRN, Nat.card_congr (subgroupOfEquivOfLe hNM).toEquiv]
  have hprod := (normalizer (R : Set M)).card_mul_index
  rw [hNc, ← R.card_eq_index_normalizer] at hprod
  have hMprod := M.card_mul_index
  rw [hG, ← hprod, Nat.mul_assoc] at hMprod
  have hgt := card_lt_of_lt hlt
  rw [← hprod] at hgt
  have hi := one_lt_index_of_ne_top hproper
  have hmod := card_sylow_modEq_one 7 M
  rcases hc with hc | hc
  · rw [hc] at hMprod hgt
    have he : Nat.card (Sylow 7 M) * M.index = 36 := by omega
    have ht : ∀ d ∈ (36 : ℕ).divisors, d ≡ 1 [MOD 7] → d = 1 ∨ d = 36 := by decide
    rcases ht _ (Nat.mem_divisors.mpr ⟨⟨_, he.symm⟩, by decide⟩) hmod with h | h <;> rw [h] at he hgt <;> omega
  · rw [hc] at hMprod hgt
    have he : Nat.card (Sylow 7 M) * M.index = 162 := by omega
    have ht : ∀ d ∈ (162 : ℕ).divisors, d ≡ 1 [MOD 7] → d = 1 ∨ d = 162 := by decide
    rcases ht _ (Nat.mem_divisors.mpr ⟨⟨_, he.symm⟩, by decide⟩) hmod with h | h <;> rw [h] at he hgt <;> omega

theorem exists_free_action (hG : Nat.card G = 9072)
    (hns : ¬ Group.IsSolvable G) :
    ∃ ρ : G →* Perm (Fin 28), Function.Injective ρ ∧
      ∀ z : G, orderOf z = 7 → ∀ x, ρ z x ≠ x := by
  classical
  obtain ⟨K, hK, h81, h28⟩ := exists_subgroup_of_shared_sylow_bound
    (p := 3) (a := 4) (m := 112) (u := 81) (v := 27) (D := 28)
    Nat.prime_three hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  let X := G ⧸ K
  let f := MulAction.toPermHom G X
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore).resolve_right
    (fun he => hK (top_le_iff.mp (he ▸ K.normalCore_le)))
  have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (K.normalCore_eq_ker.symm.trans hcore)
  have hd := card_dvd_of_injective f hf
  rw [Nat.card_perm, hG, ← K.index_eq_card] at hd
  have hind := K.card_mul_index
  rw [hG] at hind
  have h112 : K.index ∣ 112 := by
    obtain ⟨u, hu⟩ := h81
    rw [hu, Nat.mul_assoc] at hind
    exact ⟨u, (show u * K.index = 112 by omega).symm.trans (Nat.mul_comm _ _)⟩
  have ht : ∀ d ∈ (112 : ℕ).divisors, d ≤ 28 → (9 ≤ d ∨ 9072 ∣ d.factorial) →
      d = 14 ∨ d = 16 ∨ d = 28 := by decide +kernel
  have hcases := ht _ (Nat.mem_divisors.mpr ⟨h112, by decide⟩) h28 (Or.inr hd)
  have h16 : K.index ≠ 16 := by
    intro h
    have h567 : Nat.card K = 567 := by rw [h] at hind; omega
    let V : Sylow 7 K := default
    have hv := sylow_card_index_of_card_eq_prime_pow_mul V (a := 1) (k := 81) h567 (by decide)
    have hvc := V.card_dvd_index
    rw [hv.2] at hvc
    have hmod := card_sylow_modEq_one 7 K
    have htest : ∀ c ∈ (81 : ℕ).divisors, c ≡ 1 [MOD 7] → c = 1 := by decide
    have hone := htest _ (Nat.mem_divisors.mpr ⟨hvc, by decide⟩) hmod
    let : Subsingleton (Sylow 7 K) := Finite.card_le_one_iff_subsingleton.mp hone.le
    let : V.toSubgroup.Normal := V.normal_of_subsingleton
    let S := V.toSubgroup.map K.subtype
    have hS : Nat.card S = 7 := (card_map_of_injective K.subtype_injective).trans hv.1
    let P : Sylow 7 G := Sylow.ofCard S (by rw [hS,hG]; decide +kernel)
    have hle : K ≤ normalizer (P : Set G) := by
      change K ≤ normalizer (S : Set G)
      have hi := le_normalizer_map (H := V.toSubgroup) K.subtype
      rw [normalizer_eq_top_iff.mpr (inferInstance : V.toSubgroup.Normal), ← MonoidHom.range_eq_map,
        K.range_subtype] at hi
      exact hi
    have hh := card_le_of_le hle
    obtain ⟨_,hN,_⟩ := seven_structure hG hns P
    rcases hN with hN | hN <;> rw [hN,h567] at hh <;> contradiction
  have hcases := hcases.imp_right (fun h => h.resolve_left h16)
  have hfree : ¬ 7 ∣ Nat.card K := by
    rcases hcases with h | h <;> rw [h] at hind
    · have hh : Nat.card K = 648 := by omega
      rw [hh]; decide
    · have hh : Nat.card K = 324 := by omega
      rw [hh]; decide
  let d := if K.index = 14 then 2 else 1
  let Y := X × Fin d
  have hY : Nat.card Y = 28 := by
    rw [Nat.card_prod, Nat.card_fin, ← K.index_eq_card]
    rcases hcases with h | h <;> simp [d, h]
  let e := (Finite.equivFin Y).trans (finCongr hY)
  let F : G →* Perm Y := {
    toFun := fun g => (f g).prodCongr (Equiv.refl (Fin d))
    map_one' := by rw [map_one]; rfl
    map_mul' := by intro a b; rw [map_mul]; rfl }
  let i : Fin d := ⟨0, by dsimp [d]; split <;> decide⟩
  have hF : Function.Injective F := by
    intro a b he
    exact hf (Equiv.ext fun x => congrArg Prod.fst (congrArg (fun s : Perm Y => s (x,i)) he))
  refine ⟨e.permCongrHom.toMonoidHom.comp F, e.permCongrHom.injective.comp hF, ?_⟩
  intro z hz y he
  have he' : F z (e.symm y) = e.symm y := e.injective (by simpa using he)
  have hx : f z (e.symm y).1 = (e.symm y).1 := congrArg Prod.fst he'
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e.symm y).1
  rw [← hg] at hx
  have hx' := hx.symm
  change (QuotientGroup.mk g : X) = QuotientGroup.mk (z * g) at hx'
  have hm : MulAut.conj g⁻¹ z ∈ K := by
    simpa only [MulAut.conj_apply, inv_inv, mul_assoc] using QuotientGroup.eq.mp hx'
  have ho := ((MulAut.conj g⁻¹).orderOf_eq z).trans hz
  exact hfree (ho ▸ K.orderOf_dvd_natCard hm)

theorem normalized_action (hG : Nat.card G = 9072) (hns : ¬ Group.IsSolvable G) (P : Sylow 7 G)
    (v : Perm (Fin 28)) (hv : v.cycleType = Multiset.replicate 4 7) :
    ∃ f : G →* Perm (Fin 28), Function.Injective f ∧ P.toSubgroup.map f = zpowers v := by
  classical
  obtain ⟨f, hf, hfree⟩ := exists_free_action hG hns
  obtain ⟨hp, _, _⟩ := seven_structure hG hns P
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hp])
  let z : G := a
  have hz : orderOf z = 7 := (Subgroup.orderOf_coe a).trans ha
  have hzp : zpowers z = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr a.property)
    (by rw [Nat.card_zpowers, hz, hp])
  have hfix : Function.fixedPoints (f z) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hfree z hz i hi
  have hord : orderOf (f z) = 7 := (orderOf_injective f hf z).trans hz
  have ht := Perm.cycleType_of_pow_prime_eq_one (hord ▸ pow_orderOf_eq_one (f z))
  have hzero : Fintype.card (Function.fixedPoints (f z)) = 0 := by
    rw [← Nat.card_eq_fintype_card, hfix]; simp
  rw [Perm.card_fixedPoints, Fintype.card_fin] at hzero
  have hle := (f z).sum_cycleType_le
  rw [Fintype.card_fin] at hle
  have hm : (f z).cycleType.sum = 28 := by omega
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul] at hm
  have hs : (f z).cycleType.card = 4 := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 7) hm
  obtain ⟨b, hb⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq ((hs ▸ ht).trans hv.symm))
  let F := (MulAut.conj b).toMonoidHom.comp f
  exact ⟨F, (MulAut.conj b).injective.comp hf, by
    rw [← hzp, MonoidHom.map_zpowers]; change zpowers (b * f z * b⁻¹) = _; rw [hb]⟩

end Erdos1160.Order9072

#print axioms Erdos1160.Order9072.normalized_action
