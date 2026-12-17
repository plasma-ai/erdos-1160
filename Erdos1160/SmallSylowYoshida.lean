module

public import Erdos1160.SylowCore
public import OddOrder.Isaacs.Ch10_MoreTransfer.Yoshida
import Mathlib.GroupTheory.Solvable

public section
open Subgroup
open OddOrder.GroupTheory

namespace Erdos1160

theorem normalizer_ne_self_of_small_sylow {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : 1 < Nat.card P)
    (hproper : P.toSubgroup ≠ ⊤) (hsmall : Nat.card P < p ^ p * p) :
    normalizer (P : Set G) ≠ P.toSubgroup := by
  classical
  intro he
  let N := normalizer (P : Set G)
  let : Finite (Abelianization P) := Finite.of_surjective _ (QuotientGroup.mk'_surjective (commutator P))
  let V := MonoidHom.transfer (Abelianization.of (G := P))
  let β := transferRes (show P.toSubgroup ≤ N from le_normalizer) (Abelianization.of (G := P))
  let W := MonoidHom.transfer β
  have hker : V.ker = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal V.ker).resolve_left (fun h => by
    have hc := (Nat.card_le_card_of_injective V ((MonoidHom.ker_eq_bot_iff V).mp h)).trans
      (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (commutator P)))
    exact hproper (P.toSubgroup.eq_top_of_card_eq (Nat.le_antisymm (card_le_card_group P.toSubgroup) hc)))
  have hV : V.range = ⊥ := MonoidHom.range_eq_bot_iff.mpr (MonoidHom.ker_eq_top_iff.mp hker)
  let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hP
  obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial P)
  have hne : Abelianization.of x ≠ 1 := by
    intro hh
    apply hx
    rw [← Abelianization.ker_of]
    exact hh
  let u : N := ⟨x,le_normalizer x.property⟩
  have hi : (P.toSubgroup.subgroupOf N).index = 1 :=
    index_eq_one.mpr (subgroupOf_eq_top.mpr he.le)
  obtain ⟨r,hr⟩ := exists_transfer_eq_conj_of_index_eq_one hi β u
  let r' : P := ⟨r,he.le r.property⟩
  change W u = Abelianization.of (r'⁻¹ * x * r') at hr
  have hr' : W u = Abelianization.of x := by simpa [mul_comm, mul_left_comm] using hr
  have hW : W.range ≠ ⊥ := by
    intro hh
    have hmem : W u ∈ W.range := ⟨u,rfl⟩
    have h1 := Subgroup.mem_bot.mp (hh ▸ hmem)
    exact hne (hr'.symm.trans h1)
  have hlt : V.range < W.range := hV ▸ bot_lt_iff_ne_bot.mpr hW
  obtain ⟨f,hf⟩ := OddOrder.Isaacs.Ch10.exists_surjective_wreath_of_transfer_range_lt P hlt
  have hc := Nat.card_le_card_of_surjective f hf
  rw [RegularWreathProduct.card,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod] at hc
  exact (not_le_of_gt hsmall) hc

end Erdos1160
