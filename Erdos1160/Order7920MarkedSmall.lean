module

public import Erdos1160.Order7920FrobeniusModel
public import Erdos1160.Order7920SmallIndex

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order7920

abbrev CompactCode := Eleven × Eleven

noncomputable def compactGroup (v : CompactCode) := (zpowers cycle ⊔ zpowers v.1.val) ⊔ zpowers v.2.val

theorem compact_cover (c : SmallCode) : ∃ v : CompactCode, Nonempty (smallGroup c ≃* compactGroup v) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨a,ha⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr
    ((cycleType_order_prime_on_succ c.1.val c.1.property).trans (cycleType_order_prime_on_succ cycle cycle_order).symm))
  let f := MulAut.conj a
  let v : CompactCode := (⟨f c.2.1.val,(f.orderOf_eq _).trans c.2.1.property⟩,
    ⟨f c.2.2.val,(f.orderOf_eq _).trans c.2.2.property⟩)
  have h : (smallGroup c).map f.toMonoidHom = compactGroup v := by
    change ((zpowers c.1.val ⊔ zpowers c.2.1.val) ⊔ zpowers c.2.2.val).map f.toMonoidHom = _
    rw [Subgroup.map_sup,Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers,MonoidHom.map_zpowers,
      show f.toMonoidHom c.1.val = cycle from ha]
    rfl
  exact ⟨v,⟨((smallGroup c).equivMapOfInjective f.toMonoidHom f.injective).trans (MulEquiv.subgroupCongr h)⟩⟩

theorem compact_card : Nat.card CompactCode ≤ 43545600^2 := by
  have h := card_prime_order_permutations_le_type_sum (d := 12) (by decide : Nat.Prime 11)
  simp_rw [Perm.card_of_cycleType,Fintype.card_fin] at h
  have hh : Nat.card Eleven ≤ 43545600 := h.trans (by decide +kernel)
  change Nat.card (Eleven × Eleven) ≤ _
  rw [Nat.card_prod,pow_two]
  exact Nat.mul_le_mul hh hh

end Erdos1160.Order7920
