module

public import Erdos1160.Order8064Degree
public import Erdos1160.Order8064Normalizer
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.SimplePrimeGenerationRank

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order8064

theorem exists_action {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 8064) : ∃ f : G →* Ambient, Function.Injective f ∧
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
    rw [hz, ← hst, show Nat.card H = 384 by omega] at hd
    exact (by decide : ¬ 7 ∣ 384) hd
  have hsup : (f z).support = Finset.univ := Finset.eq_univ_of_forall (fun i => Perm.mem_support.mpr (hnone i))
  have horder := (orderOf_injective f hf z).trans hz
  have ht := Perm.cycleType_of_pow_prime_eq_one (horder ▸ pow_orderOf_eq_one (f z))
  have hsum := (f z).sum_cycleType
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul, hsup, Finset.card_univ, Fintype.card_fin] at hsum
  change (f z).cycleType.card * 7 = 21 at hsum
  simpa only [show (f z).cycleType.card = 3 by omega] using ht

theorem normalizer_card {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 8064) (P : Sylow 7 G) (f : G →* Ambient) (hf : Function.Injective f)
    (s : Ambient) (hs : orderOf s = 7) (htype : s.cycleType = Multiset.replicate 3 7)
    (hmap : P.toSubgroup.map f = zpowers s) : Nat.card (normalizer (P : Set G)) = 126 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let C := zpowers s
  let N := normalizer (C : Set Ambient)
  let M := normalizer (P : Set G)
  let S := M.map f
  have hsub : S ≤ N := by
    change M.map f ≤ normalizer (zpowers s : Set Ambient)
    rw [← hmap]
    exact Subgroup.le_normalizer_map f
  let u := Perm.sign.comp N.subtype
  have hle : S.subgroupOf N ≤ u.ker := by
    intro y hy
    obtain ⟨x, _, he⟩ := (show (y : Ambient) ∈ S from hy)
    apply MonoidHom.mem_ker.mpr
    change Perm.sign (y : Ambient) = 1
    rw [← he]
    exact sign_eq_one_of_simple_of_two_lt_card (by rw [hg]; decide) f x
  have hd := Subgroup.card_dvd_of_le hle
  rw [Nat.card_congr (subgroupOfEquivOfLe hsub).toEquiv,
    show Nat.card S = Nat.card M from card_map_of_injective hf] at hd
  have heven := (Nat.mul_dvd_mul hd (dvd_refl 2)).trans (normalizer_bounds s hs htype).2
  obtain ⟨_, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1152) hg (by decide)
  let r := Nat.card (Sylow 7 G)
  have hdiv : r ∣ 1152 := hidx ▸ P.card_dvd_index
  have hprod : Nat.card M * r = 8064 := by rw [show r = M.index from P.card_eq_index_normalizer, card_mul_index, hg]
  have hr : Nat.card M = 8064 / r := by rw [← hprod, Nat.mul_div_cancel _ (Nat.card_pos (α := Sylow 7 G))]
  have htest : ∀ i ∈ (1152 : ℕ).divisors, i ≡ 1 [MOD 7] → (8064 / i) * 2 ∣ 12348 → 8064 / i = 126 := by decide +kernel
  rw [hr] at heven ⊢
  exact htest _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) (card_sylow_modEq_one 7 G) heven

end Erdos1160.Order8064
