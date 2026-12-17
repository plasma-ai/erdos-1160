module

public import Erdos1160.AbelianExtensionSylowCount
public import Erdos1160.SplitActionCount
import Erdos1160.DihedralBinaryKernelCount

/-! # The cost of lifting a fixed abelian centralizer kernel -/

public section

namespace Erdos1160

/-- A Sylow restriction bounds the extension cost for a fixed abelian kernel and a fixed quotient. -/
theorem gWith_abelian_kernel_extension_le_rank_and_sylow (N Q : Type)
    [CommGroup N] [Finite N] [Group Q] [Finite Q] {p u : ℕ} [Fact p.Prime]
    (P : Subgroup Q) (hP : Nat.card P = p ^ u) (hc : (Nat.card N).Coprime P.index) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      Nat.card N ^ (Group.rank N * Group.rank Q + (u + 1).choose 2) := by
  let : Finite (MulAut N) := Finite.of_injective (fun j : MulAut N => (j : N → N)) DFunLike.coe_injective
  have h := gWith_abelian_extension_le_of_action_cover N Q P hP hc Set.univ
    (fun _ _ => ⟨1,Set.mem_univ _⟩)
  rw [Nat.card_congr (Equiv.Set.univ _)] at h
  have hb : Nat.card (Q →* MulAut N) ≤ Nat.card N ^ (Group.rank N * Group.rank Q) := by
    rw [pow_mul]
    exact card_monoidHom_le_card_pow_rank.trans (Nat.pow_le_pow_left (card_mulAut_le_card_pow_rank N) _)
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul_right _ hb)

end Erdos1160

/-- info: 'Erdos1160.gWith_abelian_kernel_extension_le_rank_and_sylow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_abelian_kernel_extension_le_rank_and_sylow
