module

public import Erdos1160.Order6720SmallDegree
public import Erdos1160.Order8064Normalizer
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.SimplePrimeGenerationRank

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order6720

theorem fixed_free_seven_action {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {d : ℕ} (H : Subgroup G) (hi : H.index = d) (hd : 1 < d) (h7 : ¬7 ∣ Nat.card H) :
    ∃ f : G →* Perm (Fin d), Function.Injective f ∧
      ∀ z, orderOf z = 7 → (f z).cycleType = Multiset.replicate (d/7) 7 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let X := G ⧸ H
  let e := (Finite.equivFin X).trans (finCongr (H.index_eq_card.symm.trans hi))
  let u := MulAction.toPermHom G X
  let f := e.permCongrHom.toMonoidHom.comp u
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right (fun he => by
    have ht := top_le_iff.mp (he ▸ H.normalCore_le)
    rw [ht, index_top] at hi
    omega)
  have hf : Function.Injective f := e.permCongrHom.injective.comp
    ((MonoidHom.ker_eq_bot_iff u).mp (H.normalCore_eq_ker.symm.trans hcore))
  refine ⟨f, hf, ?_⟩
  intro z hz
  have hnone (i : Fin d) : f z i ≠ i := by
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
    rw [hz, ← hst] at hd
    exact h7 hd
  have hsup : (f z).support = Finset.univ := Finset.eq_univ_of_forall (fun i => Perm.mem_support.mpr (hnone i))
  have horder := (orderOf_injective f hf z).trans hz
  have ht := Perm.cycleType_of_pow_prime_eq_one (horder ▸ pow_orderOf_eq_one (f z))
  have hsum := (f z).sum_cycleType
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul, hsup, Finset.card_univ, Fintype.card_fin] at hsum
  change (f z).cycleType.card * 7 = d at hsum
  simpa only [show (f z).cycleType.card = d/7 by omega] using ht

theorem no_index_twenty_one {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 6720) (H : Subgroup G) (hi : H.index = 21) : False := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard := H.card_mul_index
  rw [hi,hg] at hcard
  obtain ⟨f,hf,hcycle⟩ := fixed_free_seven_action H hi (by decide) (by
    rw [show Nat.card H = 320 by omega]; decide)
  let P : Sylow 7 G := default
  have hp : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 960) hg (by decide)).1
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hp])
  have hz' : orderOf (z : G) = 7 := (Subgroup.orderOf_coe z).trans hz
  have hzP : zpowers (z : G) = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    (by rw [Nat.card_zpowers,hz',hp])
  have hmap : P.toSubgroup.map f = zpowers (f z) := (congrArg (Subgroup.map f) hzP.symm).trans (MonoidHom.map_zpowers f _)
  have hh := Subgroup.card_dvd_of_le (Subgroup.le_normalizer_map f (H := P.toSubgroup))
  rw [card_map_of_injective hf,hmap] at hh
  have hN := (odd_normalizers hg).2.1 P
  change Nat.card (normalizer (P : Set G)) = 56 at hN
  change Nat.card (normalizer (P : Set G)) ∣ _ at hh
  rw [hN] at hh
  have hnd := (Order8064.normalizer_bounds (f z) ((orderOf_injective f hf _).trans hz') (hcycle _ hz')).1
  exact (by decide : ¬56 ∣ 12348) (hh.trans hnd)

theorem index_fifteen_or_thirty_five {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 6720) : ∃ H : Subgroup G, H.index = 15 ∨ H.index = 35 := by
  obtain ⟨H,h⟩ := exists_small_index hg
  simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
  exact ⟨H,h.imp_right (fun hh => hh.resolve_left (no_index_twenty_one hg H))⟩

end Erdos1160.Order6720

/-- info: 'Erdos1160.Order6720.index_fifteen_or_thirty_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order6720.index_fifteen_or_thirty_five
