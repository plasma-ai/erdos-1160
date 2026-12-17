module

public import Erdos1160.SylowIncidenceFlags
public import Mathlib.GroupTheory.Subgroup.Simple

/-! # The Sylow incidence graph on the cosets of an order-324 subgroup -/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.Order25920

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

omit [Finite G] in
private theorem coset_faithful (H : Subgroup G) (hp : H ≠ ⊤) : FaithfulSMul G (G ⧸ H) := by
  have hc := (Subgroup.Normal.eq_bot_or_eq_top H.normalCore).resolve_right
    (fun h => hp (top_le_iff.mp (h ▸ H.normalCore_le)))
  rw [H.normalCore_eq_ker] at hc
  exact ⟨fun he => (MonoidHom.ker_eq_bot_iff _).mp hc (Equiv.ext he)⟩

private theorem sylow_card_congr {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    {p : ℕ} [Fact p.Prime] (e : A ≃* B) : Nat.card (Sylow p A) = Nat.card (Sylow p B) := by
  have f := Sylow.mapSurjective_surjective (f := e.toMonoidHom) e.surjective p
  have g := Sylow.mapSurjective_surjective (f := e.symm.toMonoidHom) e.symm.surjective p
  exact Nat.le_antisymm (Nat.card_le_card_of_surjective _ g) (Nat.card_le_card_of_surjective _ f)

private theorem distinct_stabilizers {V : Type*} [MulAction G V] [IsPretransitive G V]
    (large : ∀ H : Subgroup G, H ≠ ⊤ → 40 < H.index)
    (hV : Nat.card V = 80) (hK : ∀ v : V, Nat.card (stabilizer G v) = 324) :
    Function.Injective (stabilizer G : V → Subgroup G) := by
  intro v w he
  obtain ⟨g,rfl⟩ := exists_smul_eq G v w
  let K := stabilizer G v
  let N := normalizer (K : Set G)
  have iK : K.index = 80 := (index_stabilizer_of_transitive G v).trans hV
  have hp : K ≠ ⊤ := by intro h; rw [h,index_top] at iK; contradiction
  have hN : N ≠ ⊤ := by
    intro h
    let : K.Normal := normalizer_eq_top_iff.mp h
    have heK := (Subgroup.Normal.eq_bot_or_eq_top K).resolve_right hp
    have c := hK v
    change Nat.card K = 324 at c
    rw [heK,card_bot] at c
    contradiction
  have eqN : K = N := by
    by_contra ne
    have strict : K < N := lt_of_le_of_ne le_normalizer ne
    have lt := index_strictAnti strict
    have gt := large N hN
    obtain ⟨k,dvd⟩ := index_dvd_of_le strict.le
    rw [iK] at lt dvd
    rcases k with _ | _ | k
    · simp at dvd
    · omega
    · simp only [Nat.mul_succ] at dvd
      omega
  have hg : g ∈ N := mem_normalizer_iff_map_conj_eq.mpr
    ((stabilizer_smul_eq_stabilizer_map_conj g v).symm.trans he.symm)
  rw [← eqN] at hg
  exact (show g • v = v from hg).symm

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- An order-324 subgroup with four Sylow 3-subgroups suffices in the
160-Sylow branch. The local maximality input is valid for all groups of order 324. -/
theorem small_index_of_order324_subgroup (hG : Nat.card G = 25920)
    (hE : Nat.card (Sylow 3 G) = 160) (H : Subgroup G) (hH : Nat.card H = 324)
    (hn : Nat.card (Sylow 3 H) = 4)
    (localMax : ∀ (K : Subgroup G), Nat.card K = 324 → Nat.card (Sylow 3 K) = 4 →
      ∀ P : Sylow 3 K, IsCoatom P.toSubgroup) :
    ∃ K : Subgroup G, K ≠ ⊤ ∧ K.index ≤ 40 := by
  by_contra! large
  let V := G ⧸ H
  have hV : Nat.card V = 80 := by
    change Nat.card (G ⧸ H) = 80
    rw [← H.index_eq_card,H.index_eq_card_div,hG,hH]
  have hp : H ≠ ⊤ := by intro he; rw [he,card_top,hG] at hH; contradiction
  let : FaithfulSMul G V := coset_faithful H hp
  let r : V := (1 : G)
  have hK (v : V) : Nat.card (stabilizer G v) = 324 ∧ Nat.card (Sylow 3 (stabilizer G v)) = 4 := by
    obtain ⟨g,rfl⟩ := exists_smul_eq G r v
    let e := stabilizerEquivStabilizer (G := G) (a := r) (g := g) rfl
    have hr : stabilizer G r = H := stabilizer_quotient H
    exact ⟨(Nat.card_congr e.symm.toEquiv).trans (hr.symm ▸ hH),
      (sylow_card_congr e.symm).trans (hr.symm ▸ hn)⟩
  let I (v : V) (P : Sylow 3 G) := P.toSubgroup ≤ stabilizer G v
  have four (v : V) : {P | I v P}.ncard = 4 := by
    refine (card_sylow_inside (K := stabilizer G v) (p := 3) ?_).trans (hK v).2
    intro P Q
    rw [P.card_eq_multiplicity,Q.card_eq_multiplicity,hG,(hK v).1]
    decide +kernel
  have distinct := distinct_stabilizers large hV fun v => (hK v).1
  have lin := @sylow_incidence_linear G V _ _ _ 3 distinct
    (fun v w => (hK v).1.trans (hK w).1.symm)
    (fun v => localMax _ (hK v).1 (hK v).2)
  obtain ⟨K,proper,small⟩ := small_index_of_incidence (I := I) hG hV hE four lin
    stabilizer_incidence_smul sylow_flags_transitive
  exact (large K proper).not_ge small

end Erdos1160.Order25920
