module

public import Erdos1160.RelativeHallExtensionCount
public import Erdos1160.OrderOneHundredSixtyEightGeneration

public import Erdos1160.GroupExtensionRank

/-!
# Relative Hall transition counts at quotient order 168
-/

@[expose] public section

namespace Erdos1160

local instance oddTwentyOneRelativeCountPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Every group of order twenty-one has a cyclic normal subgroup of
order seven and cyclic quotient of order three, so two generators suffice. -/
theorem rank_le_two_of_card_twenty_one {H : Type*} [Group H] [Finite H]
    (hH : Nat.card H = 21) : Group.rank H ≤ 2 := by
  let P : Sylow 7 H := Classical.choice inferInstance
  have horder : Nat.card P = 7 ∧ P.index = 3 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 3) hH (by decide)
  have hdvd : Nat.card (Sylow 7 H) ∣ 3 := horder.2 ▸ P.card_dvd_index
  have hcount : Nat.card (Sylow 7 H) = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hdvd
    have hmod := card_sylow_modEq_one 7 H
    change Nat.card (Sylow 7 H) % 7 = 1 at hmod
    omega
  let : Subsingleton (Sylow 7 H) := Finite.card_le_one_iff_subsingleton.mp hcount.le
  let T := P.toSubgroup
  let : T.Normal := P.normal_of_subsingleton
  let f := QuotientGroup.mk' T
  have hker : IsCyclic f.ker := by
    change IsCyclic (QuotientGroup.mk' T).ker
    rw [QuotientGroup.ker_mk' T]
    exact isCyclic_of_prime_card horder.1
  let : IsCyclic f.ker := hker
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsCyclic (H ⧸ T) := isCyclic_of_prime_card (T.index_eq_card.symm.trans horder.2)
  let : IsCyclic f.range := isCyclic_of_injective f.range.subtype f.range.subtype_injective
  exact (rank_le_rank_ker_add_rank_range f).trans
    (Nat.add_le_add rank_le_one_of_isCyclic rank_le_one_of_isCyclic)

/-- At order 168 with eight Sylow seven subgroups, the Hall normalizer
and one outside generator give at most twenty-four kernel transitions. -/
theorem gWith_extension_168_relativeHall_le_of_action_cover
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q] (hQ : Nat.card Q = 168)
    (P : Sylow 7 Q) (h8 : Nat.card (Sylow 7 Q) = 8)
    (hcop : (Nat.card N).Coprime 21)
    (B : (Subgroup.normalizer (P : Set Q) →* MulAut N) → Prop)
    (hB : ∀ a : Subgroup.normalizer (P : Set Q) →* MulAut N,
      ∃ e : MulAut N, B ((MulAut.conj e).toMonoidHom.comp a)) :
    gWith (fun E => Nonempty (_root_.GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      Nat.card {a // B a} * Nat.card (MulAut N) * Nat.card N ^ 24 := by
  classical
  let H := Subgroup.normalizer (P : Set Q)
  have hidx : H.index = 8 := P.card_eq_index_normalizer.symm.trans h8
  have hH : Nat.card H = 21 := by
    have h := H.card_mul_index
    rw [hidx, hQ] at h
    omega
  have hne : H ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hidx; contradiction
  obtain ⟨t, ht⟩ : ∃ t : Q, t ∉ H := not_forall.mp fun hall =>
    hne ((Subgroup.eq_top_iff' H).2 hall)
  obtain ⟨Z, hZcard, hZgen⟩ := Group.rank_spec H
  let z : Z → H := Subtype.val
  let q : Unit → Q := fun _ => t
  have hz : Subgroup.closure (Set.range z) = ⊤ := by
    rw [show Set.range z = (Z : Set H) from Subtype.range_val, hZgen]
  have hq : Subgroup.closure (Set.range (Sum.elim (H.subtype ∘ z) q)) = ⊤ := by
    have hset : Set.range (Sum.elim (H.subtype ∘ z) q) =
        Set.range (H.subtype ∘ z) ∪ {t} := by
      ext x
      constructor
      · rintro ⟨(j | i), rfl⟩
        · exact Or.inl ⟨j, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨j, rfl⟩ | hx)
        · exact ⟨Sum.inl j, rfl⟩
        · exact ⟨Sum.inr (), hx.symm⟩
    have hleft : Subgroup.closure (Set.range (H.subtype ∘ z)) = H := by
      rw [Set.range_comp, ← MonoidHom.map_closure, hz, Subgroup.map_top, Subgroup.range_subtype]
    have hgen := closure_union_normalizer_sylow_seven_eq_top hQ P h8 t ht
    rw [hset, Subgroup.closure_union, hleft]
    simpa only [H, Subgroup.closure_union, Subgroup.closure_eq] using hgen
  have hJ : Nat.card Z ≤ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hZcard]
    exact rank_le_two_of_card_twenty_one hH
  have hbound := gWith_extension_relativeHall_le_of_coprime_and_actions N Q Z Unit H z q hz hq
    (hH.symm ▸ hcop) B hB
  have hUnit : Nat.card Unit = 1 := by simp
  rw [hUnit, pow_one, hidx] at hbound
  exact hbound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.card_pos (by omega)))

end Erdos1160

/-- info: 'Erdos1160.gWith_extension_168_relativeHall_le_of_action_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_168_relativeHall_le_of_action_cover
