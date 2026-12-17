module

public import Erdos1160.Order20160Generation
public import Erdos1160.PrimeOrderPermutationImages

/-!
# Simple groups of order 20160 with a small permutation action

When a noncommuting pair generates, normalize the cycles of the
element of order seven. Otherwise record the three generators in
the coset action on at most eighteen points.
-/

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.Order20160

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev SmallAction (G : FiniteGrp.{0}) := ∃ f : G →* Perm (Fin 45), Function.Injective f

private abbrev Mark (d p : ℕ) := {x : Perm (Fin d) // orderOf x = p}
private abbrev Code := (Fin 6 × Mark 45 5) ⊕ (Mark 18 5 × Mark 18 7 × Mark 18 7)

noncomputable def representative (k : Fin 6) : Perm (Fin 45) := by
  classical
  exact if h : ∃ s : Perm (Fin 45), s.cycleType = Multiset.replicate (k.val + 1) 7 then
    h.choose else 1

theorem representative_conj (s : Perm (Fin 45)) (hs : orderOf s = 7) :
    ∃ k : Fin 6, IsConj s (representative k) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ht := Perm.cycleType_of_pow_prime_eq_one (hs ▸ pow_orderOf_eq_one s)
  have hle := s.sum_cycleType_le
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin] at hle
  have hpos := Perm.card_cycleType_pos.mpr (show s ≠ 1 by rintro rfl; simp at hs)
  let k : Fin 6 := ⟨s.cycleType.card - 1, by omega⟩
  have hk : k.val + 1 = s.cycleType.card := by change s.cycleType.card - 1 + 1 = _; omega
  have h : ∃ g : Perm (Fin 45), g.cycleType = Multiset.replicate (k.val + 1) 7 := ⟨s, hk ▸ ht⟩
  refine ⟨k, Perm.isConj_iff_cycleType_eq.mpr ?_⟩
  rw [representative, dite_eq_left h, h.choose_spec, hk]
  exact ht

private noncomputable def decode : Code → Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
  | .inl (k, a) => cls (FiniteGrp.of ↥(zpowers a.val ⊔ zpowers (representative k)))
  | .inr (a, b, u) => cls (FiniteGrp.of ↥(zpowers a.val ⊔ zpowers b.val ⊔ zpowers u.val))

private theorem exists_code (c : classesWith (fun G => IsSimpleGroup G ∧ SmallAction G) 20160) :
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
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers,
      ← MonoidHom.range_eq_map, hjb] at hm
    exact ((cls_eq_iff G _).mpr
      ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr hm.symm)⟩).symm.trans hcls
  · refine ⟨.inr (⟨j a, (orderOf_injective j hj a).trans ha⟩,
      ⟨j b, (orderOf_injective j hj b).trans hb⟩,
      ⟨j u, (orderOf_injective j hj u).trans hu⟩), ?_⟩
    have hm := congrArg (Subgroup.map j) hgen
    simp only [Subgroup.map_sup, MonoidHom.map_zpowers, ← MonoidHom.range_eq_map] at hm
    exact ((cls_eq_iff G _).mpr
      ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr hm.symm)⟩).symm.trans hcls

theorem small_action_count : gWith (fun G => IsSimpleGroup G ∧ SmallAction G) 20160 ≤
    2 ^ 150 := by
  classical
  choose v hv using exists_code
  have hinj : Function.Injective v := fun a b h =>
    Subtype.ext ((hv a).symm.trans ((congrArg decode h).trans (hv b)))
  have h := Nat.card_le_card_of_injective v hinj
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_prod, Nat.card_prod] at h
  apply (show gWith _ 20160 ≤ _ from (Nat.card_coe_set_eq _).symm ▸ h).trans
  have h5 := card_prime_order_permutations_le 18 Nat.prime_five
  have h7 := card_prime_order_permutations_le 18 Nat.prime_seven
  have h45 := card_prime_order_permutations_le 45 Nat.prime_five
  exact (Nat.add_le_add (Nat.mul_le_mul_left 6 h45)
    (Nat.mul_le_mul h5 (Nat.mul_le_mul h7 h7))).trans (by decide +kernel)

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.small_action_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.small_action_count
