module

public import Erdos1160.Order13440MarkedClass
public import Erdos1160.Order13440SecondMoment
public import Erdos1160.SylowMarkedTwoGenerators
public import Erdos1160.SylowTwoOrbit
import all Erdos1160.SmallProperSylowFiveSquare
import all Erdos1160.Order1040InvolutionIncidence
import all Erdos1160.Order2464And3432Solvable
import Erdos1160.Order3648Cosets
import Erdos1160.IndexPrimeTwoGeneratorCount

@[expose] public section

open Subgroup Equiv MulAction

namespace Erdos1160.Order13440

variable (G : FiniteGrp.{0}) [IsSimpleGroup G]

private theorem shared_half (hg : Nat.card G = 13440) (hns : ¬ Group.IsSolvable G) (hn : Nat.card (Sylow 2 G) = 105)
    {t : G} (ht : orderOf t = 2) (hV : Nat.card (ConjClasses.mk t).carrier = 56) :
    ∃ P Q : Sylow 2 G, P ≠ Q ∧ Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 64 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Sylow 2 G) := Fintype.ofFinite _
  let E : Set G := {x | orderOf x ∣ 128}
  let U := E.toFinset.erase 1
  let S (P : Sylow 2 G) := (P : Set G).toFinset.erase 1
  have hp (P : Sylow 2 G) : Nat.card P = 128 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 7) (k := 105) hg (by decide)).1
  have he : E.ncard ≤ 512 := (primary_elements G hg hns).1
  have hU : U.card ≤ 511 := by
    have h1 : (1 : G) ∈ E := by change orderOf (1:G) ∣ 128; simp
    dsimp only [U]
    rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr h1), ← Set.ncard_eq_toFinset_card']
    omega
  have hS (P : Sylow 2 G) : (S P).card = 127 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr (show (1:G) ∈ (P : Set G) from P.one_mem)), ← Set.ncard_eq_toFinset_card']
    change Nat.card P - 1 = 127
    rw [hp]
  have hsub (P : Sylow 2 G) : S P ⊆ U := by
    intro x hx
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
    apply Finset.mem_erase.mpr ⟨hne,Set.mem_toFinset.mpr ?_⟩
    change orderOf x ∣ 128
    exact (hp P) ▸ (P.toSubgroup.orderOf_dvd_natCard (Set.mem_toFinset.mp hm))
  let V := (ConjClasses.mk t).carrier.toFinset
  have hc (x : G) (hx : x ∈ V) : IsConj t x := by
    have hh := Set.mem_toFinset.mp hx
    change x ∈ (ConjClasses.mk t).carrier at hh
    exact (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hh)).symm
  have hVsub : V ⊆ U := by
    intro x hx
    have h2 := (order1040_conj_orderOf (hc x hx)).trans ht
    refine Finset.mem_erase.mpr ⟨?_,Set.mem_toFinset.mpr ?_⟩
    · rintro rfl; simp at h2
    · change orderOf x ∣ 128
      rw [h2]; decide
  have hVc : V.card = 56 := (Set.ncard_eq_toFinset_card' _).symm.trans hV
  have hself (P : Sylow 2 G) : normalizer (P : Set G) = P.toSubgroup := by
    have hh := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer,hn,hg] at hh
    have hcard : Nat.card (normalizer (P : Set G)) = 128 := by omega
    exact (eq_of_le_of_card_ge P.le_normalizer (hcard.trans (hp P).symm).le).symm
  have mark (x : G) (hx : x ∈ V) : (Finset.univ.filter fun i => x ∈ S i).card ≤ 15 ∨
      45 ≤ (Finset.univ.filter fun i => x ∈ S i).card := by
    have htx := hc x hx
    have h2 := (order1040_conj_orderOf htx).trans ht
    have hx1 : x ≠ 1 := by rintro rfl; simp at h2
    have hclass : ConjClasses.mk t = ConjClasses.mk x := ConjClasses.mk_eq_mk_iff_isConj.mpr htx
    have hc' := ConjClasses.nat_card_carrier_mul_card_centralizer x
    rw [← hclass,hV,hg] at hc'
    have hcx : Nat.card (centralizer ({x} : Set G)) = 240 := by omega
    let F := fixedBy (Sylow 2 G) x
    have hf : (Finset.univ.filter fun i => x ∈ S i) = F.toFinset := by
      ext R
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_toFinset,S,Finset.mem_erase]
      change (x ≠ 1 ∧ x ∈ R.toSubgroup) ↔ x • R = R
      rw [and_iff_right hx1,Sylow.smul_eq_iff_mem_normalizer,hself]
    have hcard : (Finset.univ.filter fun i => x ∈ S i).card = Nat.card F := by rw [hf,← Set.ncard_eq_toFinset_card']; rfl
    let P : Sylow 2 G := default
    have hi := card_sylow_fixedBy_mul_normalizer x P
    rw [hcx,hself,hp] at hi
    have hh := simple_involution_card_fixedBy_modEq_four (X := Sylow 2 G) (hg ▸ (by decide)) (h2 ▸ pow_orderOf_eq_one x)
    change Nat.card F % 4 = Nat.card (Sylow 2 G) % 4 at hh
    rw [hn] at hh
    rw [hcard]
    change _ * 240 = Nat.card F * 128 at hi
    omega
  obtain ⟨P,Q,hne,hh⟩ := exists_large_intersection U V S (Nat.card_eq_fintype_card.symm.trans hn) hU hVsub hVc hsub hS mark
  let R := P.toSubgroup ⊓ Q.toSubgroup
  have hinter : S P ∩ S Q = (R : Set G).toFinset.erase 1 := by
    ext x
    simp [S,R,and_assoc,and_comm]
  rw [hinter,Finset.card_erase_of_mem (Set.mem_toFinset.mpr R.one_mem),← Set.ncard_eq_toFinset_card'] at hh
  change 31 < Nat.card R - 1 at hh
  have hRP : R ≤ P.toSubgroup := inf_le_left
  have hRQ : R ≤ Q.toSubgroup := inf_le_right
  have hd := card_dvd_of_le hRP
  rw [show Nat.card P.toSubgroup = 128 from hp P] at hd
  have hlt : Nat.card R ≠ 128 := by
    intro h
    have hP := eq_of_le_of_card_ge hRP (by rw [hp,h])
    have hQ := eq_of_le_of_card_ge hRQ (by rw [hp,h])
    exact hne (Sylow.ext (hP.symm.trans hQ))
  have ht : ∀ a ∈ (128:ℕ).divisors, 32 < a → a ≠ 128 → a = 64 := by decide +kernel
  exact ⟨P,Q,hne,ht (Nat.card R) (Nat.mem_divisors.mpr ⟨hd,by decide⟩) (by omega) hlt⟩

private theorem small_of_marked (hg : Nat.card G = 13440) (hns : ¬ Group.IsSolvable G) {t : G} (ht : orderOf t = 2)
    (hv : Nat.card (ConjClasses.mk t).carrier = 56) :
    ∃ H : Subgroup G, H.index ∈ [15,21,35].toFinset := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hp (P : Sylow 2 G) := sylow_card_index_of_card_eq_prime_pow_mul P (a := 7) (k := 105) hg (by decide)
  have proper {R : Subgroup G} (hr : 1 < Nat.card R) (hrg : Nat.card R < 13440) :
      normalizer (R : Set G) ≠ ⊤ := by
    intro he
    let : R.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with h | h
    · rw [h,card_bot] at hr; omega
    · rw [h,card_top,hg] at hrg; omega
  have small (N : Subgroup G) (hn : N ≠ ⊤) (hd : N.index ∣ 105) :
      N.index ∈ [15,21,35].toFinset ∨ N.index = 105 := by
    obtain ⟨u,hu⟩ := exists_embedding_of_simple_subgroup_index N hn rfl
    have hcard := Subgroup.card_dvd_of_injective u hu
    rw [hg,Nat.card_perm,Nat.card_fin] at hcard
    have hlt : 7 < N.index := by
      by_contra! he
      exact (by decide : ¬13440 ∣ (7 : ℕ).factorial) (hcard.trans (Nat.factorial_dvd_factorial he))
    have ht : ∀ i ∈ (105:ℕ).divisors, 7 < i → i ∈ [15,21,35].toFinset ∨ i = 105 := by decide +kernel
    exact ht _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hlt
  let P₀ : Sylow 2 G := default
  have hN := proper (R := P₀) (by rw [(hp P₀).1]; decide) (by rw [(hp P₀).1]; decide)
  rcases small _ hN (P₀.card_eq_index_normalizer ▸ (hp P₀).2 ▸ P₀.card_dvd_index) with h | h
  · exact ⟨_,h⟩
  obtain ⟨P,Q,hne,hR⟩ := shared_half G hg hns (P₀.card_eq_index_normalizer.trans h) ht hv
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let N := normalizer (R : Set G)
  have hRP : R ≤ P.toSubgroup := inf_le_left
  have hRQ : R ≤ Q.toSubgroup := inf_le_right
  have hrel (A : Sylow 2 G) (ha : R ≤ A.toSubgroup) : R.relIndex A.toSubgroup = 2 := by
    have hh := (R.subgroupOf A.toSubgroup).card_mul_index
    rw [Nat.card_congr (subgroupOfEquivOfLe ha).toEquiv,hR,(hp A).1] at hh
    change (R.subgroupOf A.toSubgroup).index = 2
    omega
  have hPN : P.toSubgroup ≤ N := (normal_subgroupOf_iff_le_normalizer hRP).mp (normal_of_index_eq_two (hrel P hRP))
  have hQN : Q.toSubgroup ≤ N := (normal_subgroupOf_iff_le_normalizer hRQ).mp (normal_of_index_eq_two (hrel Q hRQ))
  have hf := small N (proper (by rw [hR]; decide)
    (by rw [hR]; decide)) ((hp P).2 ▸ index_dvd_of_le hPN)
  refine ⟨N,hf.resolve_right ?_⟩
  intro he
  have heq : P.toSubgroup = N := eq_of_index_dvd_index hPN (by rw [(hp P).2,he])
  exact hne (Sylow.ext (Q.is_maximal' P.isPGroup' (heq.symm ▸ hQN)))

theorem exists_small_index (hg : Nat.card G = 13440) (hns : ¬ Group.IsSolvable G) :
    ∃ H : Subgroup G, H.index = 15 ∨ H.index = 16 ∨ H.index = 21 ∨ H.index = 35 := by
  rcases marked_class G hg hns with ⟨H,h|h⟩|⟨t,ht,hv⟩
  · exact ⟨H,Or.inr (Or.inl h)⟩
  · exact ⟨H,Or.inr (Or.inr (Or.inl h))⟩
  obtain ⟨H,hH⟩ := small_of_marked G hg hns ht hv
  simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hH
  exact ⟨H,hH.imp_right Or.inr⟩

theorem exists_faithful_action (hg : Nat.card G = 13440)
    (hns : ¬ Group.IsSolvable G) : ∃ f : G →* Perm (Fin 35), Function.Injective f := by
  obtain ⟨H,h⟩ := exists_small_index G hg hns
  have hn : H ≠ ⊤ := by rintro rfl; rw [index_top] at h; omega
  exact exists_embedding_perm_of_le (by omega : H.index ≤ 35) (exists_embedding_of_simple_subgroup_index H hn rfl)

end Erdos1160.Order13440

/-- info: 'Erdos1160.Order13440.exists_faithful_action' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order13440.exists_faithful_action
