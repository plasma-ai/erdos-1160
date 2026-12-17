module

public import Erdos1160.Order4536SylowAction
import Mathlib.GroupTheory.Perm.Centralizer

/-! # Sylow markings inside the four-cycle-block normalizer -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order4536

abbrev Ambient := Perm (Fin 28)
abbrev MarkNormalizer (v : Ambient) := normalizer (zpowers v : Set Ambient)

noncomputable def ambientSylow (v : Ambient) (p : ℕ) : Subgroup Ambient :=
  (default : Sylow p (MarkNormalizer v)).toSubgroup.map (MarkNormalizer v).subtype

theorem normalizer_card_dvd (v : Ambient) (hv : v.cycleType = Multiset.replicate 4 7) :
    Nat.card (MarkNormalizer v) ∣ 345744 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let C := zpowers v
  have hp : orderOf v = 7 := by rw [← Perm.lcm_cycleType, hv]; decide
  have hC : Nat.card C = 7 := (Nat.card_zpowers v).trans hp
  have hs : (Multiset.replicate 4 7 : Multiset ℕ).toFinset = {7} := by decide
  have hc : Nat.card (centralizer ({v} : Set Ambient)) = 7 ^ 4 * (4 : ℕ).factorial := by
    rw [Perm.nat_card_centralizer, hv, hs, Finset.prod_singleton, Multiset.prod_replicate,
      Multiset.count_replicate_self, Fintype.card_fin, Multiset.sum_replicate]
    decide
  let f := C.normalizerMonoidHom
  have hk : Nat.card f.ker = 7 ^ 4 * (4 : ℕ).factorial := by
    change Nat.card C.normalizerMonoidHom.ker = _
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set Ambient))).toEquiv]
    change Nat.card (centralizer ((zpowers v : Subgroup Ambient) : Set Ambient)) = _
    rw [zpowers_eq_closure, centralizer_closure, hc]
  have haut : Nat.card (MulAut C) = 6 := by
    let : IsCyclic C := isCyclic_of_prime_card (p := 7) hC
    rw [IsCyclic.card_mulAut, hC]; decide
  change Nat.card (normalizer (C : Set Ambient)) ∣ _
  rw [← Subgroup.card_ker_mul_card_range f, hk]
  exact Nat.mul_dvd_mul_left _ (haut ▸ f.range.card_subgroup_dvd_card)

theorem ambientSylow_bounds (v : Ambient) (hv : v.cycleType = Multiset.replicate 4 7) :
    Nat.card (ambientSylow v 2) ≤ 16 ∧ Nat.card (ambientSylow v 3) ≤ 9 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have aux {p : ℕ} [Fact p.Prime] :
      Nat.card (ambientSylow v p) ≤ p ^ (345744 : ℕ).factorization p := by
    let S : Sylow p (MarkNormalizer v) := default
    rw [show Nat.card (ambientSylow v p) = Nat.card S from Subgroup.card_map_of_injective (MarkNormalizer v).subtype_injective,
      S.card_eq_multiplicity]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (((Nat.factorization_le_iff_dvd (Nat.card_pos : 0 < Nat.card (MarkNormalizer v)).ne' (by decide : 345744 ≠ 0)).mpr
      (normalizer_card_dvd v hv)) p)
  exact ⟨(aux (p := 2)).trans (by decide +kernel), (aux (p := 3)).trans (by decide +kernel)⟩

theorem normalize_sylow_mark {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Subgroup G) (H : Subgroup G) (hH : H ≤ normalizer (P : Set G)) (v : Ambient)
    (f : G →* Ambient) (hf : Function.Injective f) (hP : P.map f = zpowers v)
    (U : Sylow p H) :
    ∃ F : G →* Ambient, Function.Injective F ∧ P.map F = zpowers v ∧
      (U.toSubgroup.map H.subtype).map F ≤ ambientSylow v p := by
  let M := MarkNormalizer v
  have hfM : H.map f ≤ M := by
    change H.map f ≤ normalizer (zpowers v : Set Ambient)
    rw [← hP]
    exact (Subgroup.map_mono hH).trans (Subgroup.le_normalizer_map f)
  let j : H →* M :=
    { toFun := fun h => ⟨f h, hfM ⟨h, h.property, rfl⟩⟩
      map_one' := Subtype.ext f.map_one
      map_mul' := fun a b => Subtype.ext (f.map_mul a b) }
  obtain ⟨V, hV⟩ := (U.isPGroup'.map j).exists_le_sylow
  let S : Sylow p M := default
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M V S
  let F := (MulAut.conj (m : Ambient)).toMonoidHom.comp f
  refine ⟨F, (MulAut.conj (m : Ambient)).injective.comp hf, ?_, ?_⟩
  · rw [show P.map F = (P.map f).map (MulAut.conj (m : Ambient)).toMonoidHom from (Subgroup.map_map _ _ _).symm,
      hP]
    exact mem_normalizer_iff_map_conj_eq.mp m.property
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    let y := MulAut.conj m (j u)
    have hy : y ∈ S := hm ▸ (show y ∈ m • V from ⟨j u, hV ⟨u, hu, rfl⟩, rfl⟩)
    exact ⟨y, hy, rfl⟩

theorem card_subgroup_le_powerset (G : Type) [Group G] [Finite G] :
    Nat.card (Subgroup G) ≤ 2 ^ Nat.card G := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have h := Nat.card_le_card_of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  simpa only [Nat.card_eq_fintype_card, Fintype.card_set] using h

end Erdos1160.Order4536
