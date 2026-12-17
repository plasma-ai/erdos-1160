module

public import Erdos1160.SylowMarkedTwoGenerators
public import Erdos1160.SylowTwoOrbit
import Mathlib.GroupTheory.Perm.ViaEmbedding
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.SmallProperSylowFiveSquare

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order8064

theorem nine_lt_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 8064) (H : Subgroup G) (hH : H ≠ ⊤) : 9 < H.index := by
  by_contra! h
  obtain ⟨u, hu⟩ := exists_embedding_of_simple_subgroup_index H hH rfl
  let v₀ := Fin.castLEEmb h
  let f := (Perm.viaEmbeddingHom v₀).comp u
  have hf := (Perm.viaEmbeddingHom_injective v₀).comp hu
  let v := f.codRestrict (alternatingGroup (Fin 9)) (fun x =>
    Perm.mem_alternatingGroup.mpr (sign_eq_one_of_simple_of_two_lt_card (by rw [hg]; decide) f x))
  have hv : Function.Injective v := fun x y he => hf (congrArg Subtype.val he)
  have hd := Subgroup.card_dvd_of_injective v hv
  rw [hg, nat_card_alternatingGroup, Nat.card_fin] at hd
  exact (by decide : ¬8064 ∣ (9 : ℕ).factorial / 2) hd

theorem exists_index_twenty_one {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 8064) : ∃ H : Subgroup G, H.index = 21 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  obtain ⟨hp, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 7) (k := 63) hg (by decide)
  have proper {S : Subgroup G} (hs : 1 < Nat.card S) (hst : Nat.card S < 8064) :
      normalizer (S : Set G) ≠ ⊤ := by
    intro he
    let : S.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal S with hb | ht
    · rw [hb, card_bot] at hs
      omega
    · rw [ht, card_top, hg] at hst
      omega
  have small (M : Subgroup G) (hm : M ≠ ⊤) (hd : M.index ∣ 63) :
      M.index = 21 ∨ M.index = 63 := by
    have htest : ∀ i ∈ (63 : ℕ).divisors, 9 < i → i = 21 ∨ i = 63 := by decide +kernel
    exact htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (nine_lt_index hg M hm)
  have hmp := proper (S := P) (by rw [hp]; decide) (by rw [hp]; decide)
  have hnum := small _ hmp (P.card_eq_index_normalizer ▸ hi ▸ P.card_dvd_index)
  obtain hh | hh := hnum
  · exact ⟨_, hh⟩
  have hm : Nat.card (Sylow 2 G) ≡ 3 [MOD 4] := by rw [P.card_eq_index_normalizer.trans hh]; decide
  obtain ⟨Q, hP, hQ⟩ := exists_sylow_inf_relIndex_eq_two_of_card_modEq_three P hm
  let R := (P : Subgroup G) ⊓ (Q : Subgroup G)
  let N := normalizer (R : Set G)
  have hRP : R ≤ P.toSubgroup := inf_le_left
  have hRQ : R ≤ Q.toSubgroup := inf_le_right
  have hPN : P.toSubgroup ≤ N := (normal_subgroupOf_iff_le_normalizer hRP).mp (normal_of_index_eq_two hP)
  have hQN : Q.toSubgroup ≤ N := (normal_subgroupOf_iff_le_normalizer hRQ).mp (normal_of_index_eq_two hQ)
  have hR := (R.subgroupOf P.toSubgroup).card_mul_index
  change (R.subgroupOf P.toSubgroup).index = 2 at hP
  rw [Nat.card_congr (subgroupOfEquivOfLe hRP).toEquiv, hP, hp] at hR
  have hn := small N (proper (by omega) (by omega)) (hi ▸ index_dvd_of_le hPN)
  refine ⟨N, hn.resolve_right ?_⟩
  intro he
  have hPN' : P.toSubgroup = N := eq_of_index_dvd_index hPN (by rw [hi, he])
  have hQP : Q.toSubgroup ≤ P.toSubgroup := hPN'.symm ▸ hQN
  have heq : P.toSubgroup = Q := Q.is_maximal' P.isPGroup' hQP
  change R.relIndex P.toSubgroup = 2 at hP
  rw [show R = P.toSubgroup from inf_eq_left.mpr heq.le, relIndex_self] at hP
  contradiction

end Erdos1160.Order8064
