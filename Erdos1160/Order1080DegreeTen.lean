module

public import Erdos1160.Order1080DegreeTenCount

import Erdos1160.Order1080BlockModels
import Erdos1160.Order1080IntransitiveChart
import Erdos1160.Order1080TransitiveStabilizerCount

/-! # The degree-ten count at order 1080 -/

@[expose] public section

open Equiv MulAction

namespace Erdos1160

private theorem order1080_block_cover (H : Subgroup (Perm (Fin 9)))
    (hH : Nat.card H = 108) (hn : ¬ IsPretransitive H (Fin 9)) :
    ∃ z : Perm (Fin 9), H.map (MulAut.conj z).toMonoidHom ≤ order1080_block_range := by
  have hf : Function.Injective (MulAction.toPermHom H (Fin 9)) := by
    intro p q h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact DFunLike.congr_fun h x
  obtain ⟨z, hz⟩ := order1080_relabel_intransitive_to_blocks hH (Nat.card_fin 9) hf hn
  refine ⟨z, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hz ⟨p, hp⟩

/-- The degree-ten family at order 1080 has at most 4,817,362,636,800 classes. -/
theorem gWith_order1080_degree_ten_chart_le :
    gWith HasOrder1080DegreeTenChart 1080 ≤ 4817362636800 := by
  classical
  obtain ⟨I, hI, J, hcardI, htrans, hJ⟩ := exists_order1080_transitive_stabilizer_models
  obtain ⟨L, hL, K, hcardL, hK, hintrans⟩ := exists_order1080_intransitive_models order1080_block_cover
  let : Finite I := hI
  let : Finite L := hL
  let M : I ⊕ L → Subgroup (Perm (Fin 9)) := Sum.elim J K
  have hM : ∀ i, Nat.card (M i) = 108 := by
    rintro (i | i)
    · exact hJ i
    · exact hK i
  have hcover (H : Subgroup (Perm (Fin 9))) (hH : Nat.card H = 108) :
      ∃ (i : I ⊕ L) (z : Perm (Fin 9)), H.map (MulAut.conj z).toMonoidHom = M i := by
    by_cases ht : IsPretransitive H (Fin 9)
    · obtain ⟨i, z, hz⟩ := htrans H hH ht.exists_smul_eq
      exact ⟨Sum.inl i, z, hz⟩
    · obtain ⟨i, z, hz⟩ := hintrans H hH ht
      exact ⟨Sum.inr i, z, hz⟩
  have hcard : Nat.card (I ⊕ L) ≤ 99 * 108 ^ 3 + 4320 ^ 2 := by
    rw [Nat.card_sum]
    exact Nat.add_le_add hcardI hcardL
  exact (gWith_order1080_degree_ten_chart_le_of_models _ M hM hcover).trans
    ((Nat.mul_le_mul_left 33600 hcard).trans (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.gWith_order1080_degree_ten_chart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1080_degree_ten_chart_le
