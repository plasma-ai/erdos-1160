module

public import Erdos1160.SylowIntersectionNormalizer
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Centralizers of order-five subgroups in the 64-Sylow branch -/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.Order25920

variable {G : Type*} [Group G] [Finite G]

/-- The centralizer inside an invariant subgroup counts the fixed points
of conjugation by a p-group. -/
theorem card_modEq_card_centralizer_inf {p : ℕ} [Fact p.Prime]
    (A K : Subgroup G) (hA : IsPGroup p A) (hn : A ≤ normalizer (K : Set G)) :
    Nat.card K ≡ Nat.card (K ⊓ centralizer (A : Set G) : Subgroup G) [MOD p] := by
  let := MulDistribMulAction.compHom K (K.normalizerMonoidHom.comp (Subgroup.inclusion hn))
  let e : fixedPoints A K ≃ (K ⊓ centralizer (A : Set G) : Subgroup G) :=
    { toFun := fun x => ⟨x.val.val,x.val.property,mem_centralizer_iff.mpr (fun a ha => by
        have h := congrArg Subtype.val (x.property (⟨a,ha⟩ : A))
        change a * x.val.val * a⁻¹ = x.val.val at h
        exact mul_inv_eq_iff_eq_mul.mp h)⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,fun a => Subtype.ext (by
        change a.val * x.val * a.val⁻¹ = x.val
        exact mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp x.property.2 _ a.property))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e) ▸ hA.card_modEq_card_fixedPoints K

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem no_sylow_five_centralizes [IsSimpleGroup G] (hG : Nat.card G = 25920)
    (large : ∀ H : Subgroup G, H ≠ ⊤ → 40 < H.index)
    (P : Sylow 3 G) (A : Sylow 5 G) : ¬ P.toSubgroup ≤ centralizer (A : Set G) := by
  intro h
  let L := normalizer (A : Set G)
  have hin : P.toSubgroup ≤ L := h.trans (centralizer_le_normalizer _)
  have ha : Nat.card A = 5 := by rw [A.card_eq_multiplicity,hG]; decide +kernel
  have proper : L ≠ ⊤ := by
    intro eq
    let : A.toSubgroup.Normal := normalizer_eq_top_iff.mp eq
    rcases Subgroup.Normal.eq_bot_or_eq_top A.toSubgroup with hb | ht
    · rw [hb,card_bot] at ha; contradiction
    · rw [ht,card_top,hG] at ha; contradiction
  have ht := large L proper
  have hdiv := index_dvd_of_le hin
  have hi : P.index = 320 := by
    rw [P.toSubgroup.index_eq_card_div,P.card_eq_multiplicity,hG]
    decide +kernel
  rw [hi] at hdiv
  have hm := card_sylow_modEq_one 5 G
  rw [A.card_eq_index_normalizer] at hm
  have cert : ∀ n ∈ (320 : ℕ).divisors, n ≡ 1 [MOD 5] → n ≤ 16 := by decide +kernel
  exact ht.not_ge ((cert _ (Nat.mem_divisors.mpr ⟨hdiv,by decide⟩) hm).trans (by decide))

end Erdos1160.Order25920
