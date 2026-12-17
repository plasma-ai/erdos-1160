module

public import Erdos1160.SelfCentralizingOddHall
public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Normal subgroups of order three in self-centralizing cores of order nine
-/

@[expose] public section

namespace Erdos1160

variable {Q : Type*} [Group Q] [Finite Q]

local instance ternaryCoreNoNormalThreePrime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- If a normal subgroup of order three is contained in a self-centralizing
normal subgroup of order nine, their conjugation action bounds the quotient
order by twelve. -/
theorem card_quotient_le_twelve_of_normal_three_le_selfCentralizing_nine
    (R N : Subgroup Q) [R.Normal] [N.Normal] (hNR : N ≤ R)
    (hR : Nat.card R = 9) (hN : Nat.card N = 3)
    (hcentral : Subgroup.centralizer (R : Set Q) = R) :
    Nat.card (Q ⧸ R) ≤ 12 := by
  classical
  let L := N.subgroupOf R
  have hL : Nat.card L = 3 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNR).toEquiv).trans hN
  obtain ⟨x, hx⟩ := L.isCyclic_iff_exists_zpowers_eq_top.mp
    (isCyclic_of_prime_card (p := 3) hL)
  have hxL : x ∈ L := hx ▸ Subgroup.mem_zpowers x
  have hxne : x ≠ 1 := by
    intro hx1
    rw [← hx, hx1, Subgroup.zpowers_one_eq_bot, Subgroup.card_bot] at hL
    omega
  have hLnt : L ≠ ⊤ := by
    intro h
    rw [h, Subgroup.card_top, hR] at hL
    omega
  obtain ⟨y, hy⟩ := not_forall.mp (fun h => hLnt ((Subgroup.eq_top_iff' L).mpr h))
  let A := Subgroup.closure ({x, y} : Set R)
  have hxA : x ∈ A := Subgroup.subset_closure (by simp)
  have hyA : y ∈ A := Subgroup.subset_closure (by simp)
  have hLA : L ≤ A := hx ▸ Subgroup.zpowers_le.mpr hxA
  have hlt : L < A := lt_of_le_of_ne hLA (fun h => hy (h.symm ▸ hyA))
  have hgt := Subgroup.card_lt_of_lt hlt
  rw [hL] at hgt
  have hdvd : Nat.card A ∣ 3 ^ 2 := by
    change Nat.card A ∣ 9
    rw [← hR]
    exact A.card_subgroup_dvd_card
  obtain ⟨d, hd, hA⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
  have hAc : Nat.card A = 9 := by
    have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd' with rfl | rfl | rfl
    · rw [hA, pow_zero] at hgt
      omega
    · rw [hA, pow_one] at hgt
      omega
    · exact hA
  have hgen : Subgroup.closure ({x, y} : Set R) = ⊤ :=
    A.eq_top_of_card_eq (hAc.trans hR.symm)
  let a := MulAut.conjNormal (H := R)
  have ha : a.ker = R := (conjNormal_ker_eq_centralizer R).trans hcentral
  let f := QuotientGroup.lift R a ha.ge
  have hf : Function.Injective f := (QuotientGroup.injective_lift_iff R a ha.ge).mpr ha.symm
  have hmem (z : Q ⧸ R) (v : R) : f z v ∈ L ↔ v ∈ L := by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective R z
    change q * (v : Q) * q⁻¹ ∈ N ↔ (v : Q) ∈ N
    constructor
    · intro h
      simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem _ h q⁻¹
    · intro h
      exact (inferInstance : N.Normal).conj_mem _ h q
  let D := {v : L // v ≠ 1} × {v : R // v ∉ L}
  let encode (z : Q ⧸ R) : D :=
    (⟨⟨f z x, (hmem z x).mpr hxL⟩, fun h => hxne ((f z).injective
      ((congrArg (fun v : L => (v : R)) h).trans (map_one (f z)).symm))⟩,
      ⟨f z y, fun h => hy ((hmem z y).mp h)⟩)
  have henc : Function.Injective encode := by
    intro z w h
    apply hf
    have hmaps : (f z).toMonoidHom = (f w).toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · exact congrArg (fun k : D => (k.1.1 : R)) h
      · obtain rfl := Set.mem_singleton_iff.mp hv
        exact congrArg (fun k : D => (k.2 : R)) h
    exact MulEquiv.ext (fun v => DFunLike.congr_fun hmaps v)
  have hfirst : Nat.card {v : L // v ≠ 1} = 2 := by
    let s : Set L := {1}
    have hc := Set.ncard_compl s
    rw [Set.ncard_singleton, hL] at hc
    exact hc
  have hsecond : Nat.card {v : R // v ∉ L} = 6 := by
    have hc := Set.ncard_compl (L : Set R)
    rw [← Nat.card_coe_set_eq (L : Set R)] at hc
    change (L : Set R)ᶜ.ncard = Nat.card R - Nat.card L at hc
    rw [hR, hL] at hc
    exact hc
  have hD : Nat.card D = 12 := by
    dsimp only [D]
    rw [Nat.card_prod, hfirst, hsecond]
  exact hD ▸ Nat.card_le_card_of_injective encode henc

/-- A self-centralizing Sylow three-core of order nine with quotient of
order at least twenty-four excludes normal subgroups of order three. -/
theorem not_card_three_of_normal_of_selfCentralizing_ternary_sylow_core
    (S : Sylow 3 Q) (hR : Nat.card S.normalCore = 9)
    (hcentral : Subgroup.centralizer (S.normalCore : Set Q) = S.normalCore)
    (hq : 24 ≤ Nat.card (Q ⧸ S.normalCore)) (N : Subgroup Q) (hN : N.Normal) :
    Nat.card N ≠ 3 := by
  intro hNcard
  let : N.Normal := hN
  have hNp : IsPGroup 3 N := IsPGroup.of_card (n := 1) hNcard
  have hNR : N ≤ S.normalCore := Subgroup.normal_le_normalCore.mpr (hNp.le_sylow_of_normal S)
  have hle := card_quotient_le_twelve_of_normal_three_le_selfCentralizing_nine
    S.normalCore N hNR hR hNcard hcentral
  omega

end Erdos1160

/-- info: 'Erdos1160.card_quotient_le_twelve_of_normal_three_le_selfCentralizing_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_quotient_le_twelve_of_normal_three_le_selfCentralizing_nine

/-- info: 'Erdos1160.not_card_three_of_normal_of_selfCentralizing_ternary_sylow_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.not_card_three_of_normal_of_selfCentralizing_ternary_sylow_core
