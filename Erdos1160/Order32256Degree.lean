module

public import Erdos1160.Order8064Normalizer
public import Erdos1160.SylowMarkedTwoGenerators
public import Erdos1160.SylowTwoOrbit
import Mathlib.GroupTheory.Perm.ViaEmbedding
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.SmallProperSylowFiveSquare

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order32256

theorem nine_lt_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 32256) (H : Subgroup G) (hH : H ≠ ⊤) : 9 < H.index := by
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
  exact (by decide : ¬32256 ∣ (9 : ℕ).factorial / 2) hd

theorem exists_index_twenty_one {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 32256) : ∃ H : Subgroup G, H.index = 21 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  obtain ⟨hp, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 9) (k := 63) hg (by decide)
  have proper {S : Subgroup G} (hs : 1 < Nat.card S) (hst : Nat.card S < 32256) :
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

theorem exists_action {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 32256) : ∃ f : G →* Order8064.Ambient, Function.Injective f ∧
    ∀ z, orderOf z = 7 → (f z).cycleType = Multiset.replicate 3 7 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨H, hi⟩ := exists_index_twenty_one hg
  let X := G ⧸ H
  let e := (Finite.equivFin X).trans (finCongr (H.index_eq_card.symm.trans hi))
  let u := MulAction.toPermHom G X
  let f := e.permCongrHom.toMonoidHom.comp u
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right (fun he => by
    have ht := top_le_iff.mp (he ▸ H.normalCore_le)
    rw [ht, index_top] at hi
    contradiction)
  have hf : Function.Injective f := e.permCongrHom.injective.comp
    ((MonoidHom.ker_eq_bot_iff u).mp (H.normalCore_eq_ker.symm.trans hcore))
  refine ⟨f, hf, ?_⟩
  intro z hz
  have hcard := H.card_mul_index
  rw [hi, hg] at hcard
  have hnone (i : Fin 21) : f z i ≠ i := by
    intro he
    let x := e.symm i
    have hx : z • x = x := by
      apply e.injective
      simpa only [x, Equiv.apply_symm_apply] using (show e (z • e.symm i) = i from he)
    let o : X := (1 : G)
    obtain ⟨g, h⟩ := MulAction.exists_smul_eq G o x
    have hst := Nat.card_congr (MulAction.stabilizerEquivStabilizer h.symm).toEquiv
    change Nat.card (stabilizer G ((1 : G) : G ⧸ H)) = _ at hst
    rw [stabilizer_quotient] at hst
    have hd := (stabilizer G x).orderOf_dvd_natCard (show z ∈ stabilizer G x from hx)
    rw [hz, ← hst, show Nat.card H = 1536 by omega] at hd
    exact (by decide : ¬ 7 ∣ 1536) hd
  have hsup : (f z).support = Finset.univ := Finset.eq_univ_of_forall (fun i => Perm.mem_support.mpr (hnone i))
  have horder := (orderOf_injective f hf z).trans hz
  have ht := Perm.cycleType_of_pow_prime_eq_one (horder ▸ pow_orderOf_eq_one (f z))
  have hsum := (f z).sum_cycleType
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul, hsup, Finset.card_univ, Fintype.card_fin] at hsum
  change (f z).cycleType.card * 7 = 21 at hsum
  simpa only [show (f z).cycleType.card = 3 by omega] using ht

theorem normalizer_card {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 32256) (P : Sylow 7 G) (f : G →* Order8064.Ambient) (hf : Function.Injective f)
    (s : Order8064.Ambient) (hs : orderOf s = 7) (htype : s.cycleType = Multiset.replicate 3 7)
    (hmap : P.toSubgroup.map f = zpowers s) : Nat.card (normalizer (P : Set G)) = 14 ∨ Nat.card (normalizer (P : Set G)) = 63 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let C := zpowers s
  let N := normalizer (C : Set Order8064.Ambient)
  let M := normalizer (P : Set G)
  let S := M.map f
  have hsub : S ≤ N := by
    change M.map f ≤ normalizer (zpowers s : Set Order8064.Ambient)
    rw [← hmap]
    exact Subgroup.le_normalizer_map f
  let u := Perm.sign.comp N.subtype
  have hle : S.subgroupOf N ≤ u.ker := by
    intro y hy
    obtain ⟨x, _, he⟩ := (show (y : Order8064.Ambient) ∈ S from hy)
    apply MonoidHom.mem_ker.mpr
    change Perm.sign (y : Order8064.Ambient) = 1
    rw [← he]
    exact sign_eq_one_of_simple_of_two_lt_card (by rw [hg]; decide) f x
  have hd := Subgroup.card_dvd_of_le hle
  rw [Nat.card_congr (subgroupOfEquivOfLe hsub).toEquiv,
    show Nat.card S = Nat.card M from card_map_of_injective hf] at hd
  have heven := (Nat.mul_dvd_mul hd (dvd_refl 2)).trans (Order8064.normalizer_bounds s hs htype).2
  obtain ⟨_, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 4608) hg (by decide)
  let r := Nat.card (Sylow 7 G)
  have hdiv : r ∣ 4608 := hidx ▸ P.card_dvd_index
  have hprod : Nat.card M * r = 32256 := by rw [show r = M.index from P.card_eq_index_normalizer, card_mul_index, hg]
  have hr : Nat.card M = 32256 / r := by rw [← hprod, Nat.mul_div_cancel _ (Nat.card_pos (α := Sylow 7 G))]
  have htest : ∀ i ∈ (4608 : ℕ).divisors, i ≡ 1 [MOD 7] → (32256 / i) * 2 ∣ 12348 → 32256 / i = 14 ∨ 32256 / i = 63 := by decide +kernel
  rw [hr] at heven ⊢
  exact htest _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) (card_sylow_modEq_one 7 G) heven

end Erdos1160.Order32256
