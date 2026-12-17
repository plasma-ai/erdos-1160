module

public import Erdos1160.Order7920Models
public import Erdos1160.Order7920MarkedSmall

public section

open Equiv Subgroup MulAction

namespace Erdos1160

theorem gWith_order7920_simple_le :
    gWith (fun G => IsSimpleGroup G) 7920 ≤ 7817067140941934611391250 := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let C := classesWith (fun G => IsSimpleGroup G) 7920
  change C.ncard ≤ _
  by_cases hn : C.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.ncard_empty]
    exact Nat.zero_le _
  obtain ⟨_,G₀,⟨hg₀,hi₀⟩,rfl⟩ := hn
  let : IsSimpleGroup G₀ := hi₀
  let P₀ : Sylow 11 G₀ := default
  obtain ⟨m₀⟩ := Order7920.normalizer_model G₀ hg₀ P₀
  let A := ↥Order7920.FrobeniusModel
  have hA : Nat.card A = 55 := (Nat.card_congr m₀.toEquiv).trans (Order7920.eleven G₀ hg₀ P₀).2.2.1
  let Q : Sylow 5 A := default
  have hq : Nat.card Q = 5 := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 11) hA (by decide)).1
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := Q) 5 (by rw [hq])
  have hz' := (Subgroup.orderOf_coe z).trans hz
  have hQ : zpowers (z : A) = Q.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr z.property) (by rw [Nat.card_zpowers,hz',hq])
  let I := Order7920.Partner Q (z : A)
  let large (i : I) := FiniteGrp.of ↥((toPermHom A (Order7920.MarkedSpace Q)).range ⊔ zpowers i.val.val.val)
  let model : I ⊕ Order7920.CompactCode → FiniteGrp.{0} := Sum.elim large (fun c => FiniteGrp.of ↥(Order7920.compactGroup c))
  have hsub : C ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G,⟨hg,hi⟩,rfl⟩
    let : IsSimpleGroup G := hi
    let P : Sylow 11 G := default
    obtain ⟨m⟩ := Order7920.normalizer_model G hg P
    rcases Order7920.model_or_small G hg P m Q (z : A) hz' hQ with ⟨t,ht⟩ | ⟨v,⟨hv⟩⟩
    · exact ⟨.inl t,((cls_eq_iff G _).mpr ht).symm⟩
    · obtain ⟨c,⟨he⟩⟩ := Order7920.compact_cover v
      exact ⟨.inr c,((cls_eq_iff G _).mpr ⟨hv.trans he⟩).symm⟩
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ Nat.card (I ⊕ Order7920.CompactCode) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ 7817067139045715332031250 + 43545600^2 := by
      rw [Nat.card_sum]
      exact Nat.add_le_add (Order7920.partner_card Q _) Order7920.compact_card
    _ = _ := by decide

end Erdos1160

/-- info: 'Erdos1160.gWith_order7920_simple_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order7920_simple_le
