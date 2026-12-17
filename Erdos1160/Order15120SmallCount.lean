module

public import Erdos1160.Order15120Generation
public import Erdos1160.Order15120SevenAction
public import Erdos1160.PrimeOrderPermutationInventory

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.Order15120

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev SmallAction (G : FiniteGrp.{0}) := ∃ f : G →* Perm (Fin 36), Function.Injective f

private abbrev Mark (d p : ℕ) := {x : Perm (Fin d) // orderOf x = p}
private abbrev Code := (Fin 5 × Mark 36 5) ⊕ (Mark 16 5 × Mark 16 7 × Mark 16 2)

noncomputable def representative (k : Fin 5) : Perm (Fin 36) := by
  classical
  exact if h : ∃ s : Perm (Fin 36), s.cycleType = Multiset.replicate (k.val + 1) 7 then h.choose else 1

theorem representative_conj (s : Perm (Fin 36)) (hs : orderOf s = 7) :
    ∃ k : Fin 5, IsConj s (representative k) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ht := Perm.cycleType_of_pow_prime_eq_one (hs ▸ pow_orderOf_eq_one s)
  have hle := s.sum_cycleType_le
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin] at hle
  have hpos := Perm.card_cycleType_pos.mpr (show s ≠ 1 by rintro rfl; simp at hs)
  let k : Fin 5 := ⟨s.cycleType.card - 1, by omega⟩
  have hk : k.val + 1 = s.cycleType.card := by change s.cycleType.card - 1 + 1 = _; omega
  have h : ∃ g : Perm (Fin 36), g.cycleType = Multiset.replicate (k.val + 1) 7 := ⟨s, hk ▸ ht⟩
  refine ⟨k, Perm.isConj_iff_cycleType_eq.mpr ?_⟩
  rw [representative, dite_eq_left h, h.choose_spec, hk]
  exact ht

private noncomputable def decode : Code → Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
  | .inl (k, a) => cls (FiniteGrp.of ↥(zpowers a.val ⊔ zpowers (representative k)))
  | .inr (a, b, u) => cls (FiniteGrp.of ↥(zpowers a.val ⊔ zpowers b.val ⊔ zpowers u.val))

private theorem exists_code (c : classesWith (fun G => IsSimpleGroup G ∧ SmallAction G) 15120) :
    ∃ v : Code, decode v = c.val := by
  obtain ⟨G, ⟨hg, hs, f, hf⟩, hcls⟩ := c.property
  let : IsSimpleGroup G := hs
  obtain ⟨a, b, ha, hb, hn⟩ := exists_noncommuting_pair G hg
  rcases pair_generates_or_small_triple G hg a b ha hb hn with hgen | ⟨⟨j, hj⟩, u, hu, hgen⟩
  · obtain ⟨k, hk⟩ := representative_conj (f b) ((orderOf_injective f hf b).trans hb)
    obtain ⟨e, he⟩ := isConj_iff.mp hk
    let j := (MulAut.conj e).toMonoidHom.comp f
    have hj : Function.Injective j := (MulAut.conj e).injective.comp hf
    have hjb : j b = representative k := he
    refine ⟨.inl (k, ⟨j a, (orderOf_injective j hj a).trans ha⟩), ?_⟩
    have hm := congrArg (Subgroup.map j) hgen
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers, ← MonoidHom.range_eq_map, hjb] at hm
    exact ((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr hm.symm)⟩).symm.trans hcls
  · refine ⟨.inr (⟨j a, (orderOf_injective j hj a).trans ha⟩, ⟨j b, (orderOf_injective j hj b).trans hb⟩,
      ⟨j u, (orderOf_injective j hj u).trans hu⟩), ?_⟩
    have hm := congrArg (Subgroup.map j) hgen
    simp only [Subgroup.map_sup, MonoidHom.map_zpowers, ← MonoidHom.range_eq_map] at hm
    exact ((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr hm.symm)⟩).symm.trans hcls

theorem small_action_count : gWith (fun G => IsSimpleGroup G ∧ SmallAction G) 15120 ≤
    4953615037989573023204058327525120 := by
  classical
  choose v hv using exists_code
  have hinj : Function.Injective v := fun a b h => Subtype.ext ((hv a).symm.trans ((congrArg decode h).trans (hv b)))
  have h := Nat.card_le_card_of_injective v hinj
  have h36 := card_prime_order_permutations_le_type_sum (d := 36) Nat.prime_five
  have h5 := card_prime_order_permutations_le_type_sum (d := 16) Nat.prime_five
  have h7 := card_prime_order_permutations_le_type_sum (d := 16) Nat.prime_seven
  have h2 := card_prime_order_permutations_le_type_sum (d := 16) Nat.prime_two
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h36 h5 h7 h2
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_prod, Nat.card_prod] at h
  apply (show gWith _ 15120 ≤ _ from (Nat.card_coe_set_eq _).symm ▸ h).trans
  exact (Nat.add_le_add (Nat.mul_le_mul_left 5 h36) (Nat.mul_le_mul h5 (Nat.mul_le_mul h7 h2))).trans (by decide +kernel)

end Erdos1160.Order15120
