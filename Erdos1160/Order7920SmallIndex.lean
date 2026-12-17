module

public import Erdos1160.Order7920Sylows
public import Erdos1160.PrimeOrderPermutationInventory
import all Erdos1160.SimplePrimeGenerationRank
import all Erdos1160.SmallProperSylowFiveSquare
import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order7920

abbrev Eleven := {v : Perm (Fin 12) // orderOf v = 11}
abbrev SmallCode := Eleven × Eleven × Eleven

def smallGroup (c : SmallCode) := (zpowers c.1.val ⊔ zpowers c.2.1.val) ⊔ zpowers c.2.2.val

theorem small_cover (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 7920)
    (H : Subgroup G) (hH : H ≠ ⊤) (hi : H.index ≤ 12) :
    ∃ c : SmallCode, Nonempty (G ≃* ↥(smallGroup c)) := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨f₀,hf₀⟩ := exists_embedding_of_simple_subgroup_index H hH rfl
  let f := (Perm.viaEmbeddingHom (Fin.castLEEmb hi)).comp f₀
  have hf := (Perm.viaEmbeddingHom_injective (Fin.castLEEmb hi)).comp hf₀
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := G) 11 (by rw [hg]; decide)
  have step (K : Subgroup G) : ∃ y : G, orderOf y = 11 ∧
      (K ⊔ zpowers y = ⊤ ∨ Nat.card K * 11 ≤ Nat.card ↥(K ⊔ zpowers y)) := by
    by_cases he : K = ⊤
    · exact ⟨z,hz,Or.inl (by rw [he,top_sup_eq])⟩
    obtain ⟨y,hy,hn⟩ := prime_order_outside (by decide : Nat.Prime 11) z hz K he
    exact ⟨y,hy,Or.inr (card_mul_prime_le_of_adjoin (by decide : Nat.Prime 11) le_sup_left hy hn
      ((show zpowers y ≤ K ⊔ zpowers y from le_sup_right) (mem_zpowers y)))⟩
  obtain ⟨y,hy,h₁⟩ := step (zpowers z)
  let K := zpowers z ⊔ zpowers y
  obtain ⟨v,hv,h₂⟩ := step K
  let L := K ⊔ zpowers v
  have htop : L = ⊤ := by
    by_contra hn
    have hK : K ≠ ⊤ := fun he => hn (by simp [L,he])
    have hb := (Nat.mul_le_mul_right 11 (h₁.resolve_left hK)).trans (h₂.resolve_left hn)
    rw [Nat.card_zpowers,hz] at hb
    exact (card_lt_of_factorial_index_bound (k := 6) (b := 1331)
      (by rw [hg]; decide) (by rw [hg]; decide) L hn).not_ge hb
  let c : SmallCode := (⟨f z,(orderOf_injective f hf z).trans hz⟩,
    ⟨f y,(orderOf_injective f hf y).trans hy⟩,⟨f v,(orderOf_injective f hf v).trans hv⟩)
  have hmap : f.range = smallGroup c := by
    rw [← Subgroup.map_top,← htop]
    change ((zpowers z ⊔ zpowers y) ⊔ zpowers v).map f = _
    rw [Subgroup.map_sup,Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers,MonoidHom.map_zpowers]
    rfl
  exact ⟨c,⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hmap)⟩⟩

theorem small_card : Nat.card SmallCode ≤ 43545600^3 := by
  have h := card_prime_order_permutations_le_type_sum (d := 12) (by decide : Nat.Prime 11)
  simp_rw [Perm.card_of_cycleType,Fintype.card_fin] at h
  have hh : Nat.card Eleven ≤ 43545600 := h.trans (by decide +kernel)
  change Nat.card (Eleven × Eleven × Eleven) ≤ _
  rw [Nat.card_prod,Nat.card_prod]
  exact (Nat.mul_le_mul hh (Nat.mul_le_mul hh hh)).trans_eq (by decide)

end Erdos1160.Order7920
