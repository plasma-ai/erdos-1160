module

public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Fusion for a Sylow two subgroup of order four

The normalizer acts on the three nonidentity elements of the Sylow subgroup.
The image has odd order because the subgroup itself acts trivially. A nontrivial
image is therefore the alternating group on those three elements.
-/

@[expose] public section

namespace Erdos1160

open MulAction

private def permNonidentity {H : Type*} [Group H] : MulAut H →* Equiv.Perm {x : H // x ≠ 1} where
  toFun e := e.toEquiv.subtypeEquiv fun x => by
    change x ≠ 1 ↔ e x ≠ 1
    have hx : e x = 1 ↔ x = 1 := by
      simpa only [map_one] using (e.injective.eq_iff : e x = e 1 ↔ x = 1)
    exact not_congr hx.symm
  map_one' := Equiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext rfl

private theorem permNonidentity_injective {H : Type*} [Group H] :
    Function.Injective (permNonidentity : MulAut H →* _) := by
  intro e f h
  apply MulEquiv.ext
  intro x
  by_cases hx : x = 1
  · simp [hx]
  · exact congrArg (fun σ : Equiv.Perm {z : H // z ≠ 1} => (σ ⟨x, hx⟩).val) h

private theorem isConj_of_mem_nonidentity_sylow_four {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] (P : Sylow 2 G) (hP : Nat.card P = 4)
    (hne : ¬ Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G))
    {x y : P} (hx : x ≠ 1) (hy : y ≠ 1) : IsConj (x : G) (y : G) := by
  classical
  let H : Subgroup G := P
  let N := Subgroup.normalizer (P : Set G)
  let C := Subgroup.centralizer (P : Set G)
  let X := {x : P // x ≠ 1}
  let : Fintype X := Fintype.ofFinite X
  let f : N →* Equiv.Perm X := permNonidentity.comp H.normalizerMonoidHom
  let : IsMulCommutative H := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hP
  have hPC : H ≤ C := Subgroup.le_centralizer (H := H)
  have hxcard : Nat.card X = 3 := by
    let s : Set P := {1}
    have h := Set.ncard_compl s
    rw [Set.ncard_singleton, hP] at h
    exact h
  have hker : f.ker = C.subgroupOf N := by
    change (permNonidentity.comp H.normalizerMonoidHom).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ permNonidentity_injective]
    exact H.normalizerMonoidHom_ker
  have hdvd : Nat.card f.range ∣ H.index := by
    rw [← Subgroup.index_ker, hker, ← Subgroup.relIndex]
    exact (Subgroup.relIndex_dvd_of_le_left N hPC).trans
      (Subgroup.relIndex_dvd_index_of_le (Subgroup.le_normalizer : H ≤ N))
  have hnot : ¬ 2 ∣ Nat.card f.range := fun h => P.not_dvd_index (h.trans hdvd)
  have hperm : Nat.card f.range ∣ 6 := by
    have h := f.range.card_subgroup_dvd_card
    rw [Nat.card_perm, hxcard] at h
    exact h
  have hthree : Nat.card f.range ∣ 3 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot).symm.dvd_of_dvd_mul_left hperm
  have hcard : Nat.card f.range = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hthree with h | h
    · exfalso
      apply hne
      intro z hz
      have hbot := f.range.eq_bot_of_card_eq h
      have hmem : f ⟨z, hz⟩ ∈ f.range := ⟨⟨z, hz⟩, rfl⟩
      have hc : (⟨z, hz⟩ : N) ∈ f.ker := by
        rw [MonoidHom.mem_ker]
        exact Subgroup.mem_bot.mp (hbot ▸ hmem)
      rw [hker] at hc
      exact hc
    · exact h
  have hle : f.range ≤ alternatingGroup X := by
    intro r hr
    apply Equiv.Perm.mem_alternatingGroup.mpr
    let signRange := Equiv.Perm.sign.comp f.range.subtype
    let u : f.range := ⟨r, hr⟩
    change signRange u = 1
    apply orderOf_eq_one_iff.mp
    have h3 := (orderOf_map_dvd signRange u).trans (orderOf_dvd_natCard u)
    rw [hcard] at h3
    have h2 : orderOf (signRange u) ∣ 2 := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_units_int] using
        orderOf_dvd_natCard (signRange u)
    exact Nat.dvd_one.mp (Nat.dvd_gcd h3 h2)
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by rw [hxcard]; decide)
  have hAlt : Nat.card (alternatingGroup X) = 3 := by
    rw [nat_card_alternatingGroup, hxcard]
    decide
  have hrange : f.range = alternatingGroup X :=
    Subgroup.eq_of_le_of_card_ge hle (hAlt.trans hcard.symm).le
  let : MulAction.IsPretransitive (alternatingGroup X) X :=
    alternatingGroup.isPretransitive_of_three_le_card X hxcard.ge
  obtain ⟨u, hu⟩ := exists_smul_eq (alternatingGroup X) (⟨x, hx⟩ : X) ⟨y, hy⟩
  have humem : u.val ∈ f.range := by
    rw [hrange]
    exact u.property
  obtain ⟨s, hs⟩ := humem
  refine isConj_iff.mpr ⟨(s : G), ?_⟩
  have heq : f s (⟨x, hx⟩ : X) = ⟨y, hy⟩ := by
    rw [hs]
    exact hu
  exact congrArg (fun z : X => (z.val : G)) heq

private theorem exists_conj_mem_sylow_two_of_orderOf_eq_two {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] (P : Sylow 2 G) {x : G} (hx : orderOf x = 2) :
    ∃ a : G, MulAut.conj a x ∈ (P : Subgroup G) := by
  have hp : IsPGroup 2 (Subgroup.zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
  obtain ⟨S, hS⟩ := hp.exists_le_sylow
  obtain ⟨a, ha⟩ := exists_smul_eq G S P
  have ha' := congrArg Sylow.toSubgroup ha
  refine ⟨a, ?_⟩
  rw [← ha']
  exact Subgroup.mem_map.mpr ⟨x, hS (Subgroup.mem_zpowers x), rfl⟩

/-- If a Sylow two subgroup has order four and its normalizer acts nontrivially,
all elements of order two are conjugate. -/
theorem isConj_of_orderOf_eq_two_of_noncentral_sylow_four {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] (P : Sylow 2 G) (hP : Nat.card P = 4)
    (hne : ¬ Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G))
    {x y : G} (hx : orderOf x = 2) (hy : orderOf y = 2) : IsConj x y := by
  obtain ⟨a, ha⟩ := exists_conj_mem_sylow_two_of_orderOf_eq_two P hx
  obtain ⟨b, hb⟩ := exists_conj_mem_sylow_two_of_orderOf_eq_two P hy
  let x' : P := ⟨MulAut.conj a x, ha⟩
  let y' : P := ⟨MulAut.conj b y, hb⟩
  have hx' : x' ≠ 1 := by
    intro he
    have h : x = 1 := (MulAut.conj a).injective
      ((congrArg Subtype.val he).trans (map_one (MulAut.conj a)).symm)
    simp [h] at hx
  have hy' : y' ≠ 1 := by
    intro he
    have h : y = 1 := (MulAut.conj b).injective
      ((congrArg Subtype.val he).trans (map_one (MulAut.conj b)).symm)
    simp [h] at hy
  have hax : IsConj x (x' : G) := isConj_iff.mpr ⟨a, rfl⟩
  have hby : IsConj y (y' : G) := isConj_iff.mpr ⟨b, rfl⟩
  exact hax.trans ((isConj_of_mem_nonidentity_sylow_four P hP hne hx' hy').trans hby.symm)

/-- info: 'Erdos1160.isConj_of_orderOf_eq_two_of_noncentral_sylow_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isConj_of_orderOf_eq_two_of_noncentral_sylow_four

end Erdos1160
