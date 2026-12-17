module

public import Erdos1160.OddSylowCentralizingInvolution
import all Erdos1160.Order2464And3432Solvable

@[expose] public section

open Subgroup MulAction

namespace Erdos1160

/-- An involution commuting with a subgroup of prime order has a multiple
of that prime as its fixed coset count when the stabilizer has coprime order. -/
theorem false_of_centralizing_involution_coset_degree {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p : ℕ} [Fact p.Prime] (hG : 2 < Nat.card G) (P : Sylow p G) (hP : Nat.card P = p)
    (t : G) (ht : orderOf t = 2) (hc : t ∈ centralizer (P : Set G)) (H : Subgroup G)
    (hH : H ≠ ⊤) (hnd : ¬p ∣ Nat.card H)
    (htest : ∀ f ∈ Finset.range H.index, p ∣ f → ¬f ≡ H.index [MOD 4]) : False := by
  let X := G ⧸ H
  let F := fixedBy X t
  let : MulAction P F :=
    { smul := fun a z => ⟨(a.val : G) • z.val,mem_fixedBy.mpr (by
        have he := mem_centralizer_iff.mp hc a.val a.property
        change t • (a.val • z.val) = a.val • z.val
        rw [← mul_smul,← he,mul_smul,mem_fixedBy.mp z.property])⟩
      one_smul := fun z => Subtype.ext (one_smul G z.val)
      mul_smul := fun a b z => Subtype.ext (mul_smul a.val b.val z.val) }
  have hd : p ∣ Nat.card F := by
    by_contra h
    obtain ⟨z,hz⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card F h
    have hle : P.toSubgroup ≤ stabilizer G z.val := by
      intro x hx
      exact mem_stabilizer_iff.mpr (congrArg (fun z : F => z.val) (hz (⟨x,hx⟩ : P)))
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G ((1 : G) : X) z.val
    have hs := Nat.card_congr (stabilizerEquivStabilizer hg.symm).toEquiv
    rw [stabilizer_quotient] at hs
    exact hnd (hs ▸ (hP ▸ card_dvd_of_le hle))
  have htne : t ≠ 1 := by rintro rfl; simp at ht
  let f := MulAction.toPermHom G X
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hH (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hlt : Nat.card F < H.index := by
    have hprop : fixedBy X t ⊂ Set.univ := by
      apply Set.ssubset_univ_iff.mpr
      intro he
      have h₁ : f t = 1 := Equiv.ext (fun x => mem_fixedBy.mp (he.symm ▸ Set.mem_univ x))
      exact htne (Subgroup.mem_bot.mp (hcore ▸ H.normalCore_eq_ker.symm ▸ MonoidHom.mem_ker.mpr h₁))
    rw [H.index_eq_card]
    change Nat.card (fixedBy X t) < Nat.card X
    rw [Nat.card_coe_set_eq,← Set.ncard_univ]
    exact Set.ncard_lt_ncard hprop
  have heven := simple_involution_card_fixedBy_modEq_four (X := X) hG (ht ▸ pow_orderOf_eq_one t)
  exact htest _ (Finset.mem_range.mpr hlt) hd (H.index_eq_card.symm ▸ heven)

end Erdos1160
