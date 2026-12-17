module

public import Erdos1160.Order720DegreeTenCount
public import Erdos1160.OrderThreeHundredSixtySimpleSylow
public import Erdos1160.NormalPrime

import Erdos1160.OrderThreeHundredSixtySimpleSylowThree

/-!
# Constructing the degree-ten chart from Sylow three subgroups
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- Transitivity away from one Sylow subgroup gives a degree-ten chart. -/
theorem order720_degree_ten_chart_of_stabilizer_transitive
    (G : FiniteGrp.{0}) (hG : Nat.card G = 720) [Fact (Nat.Prime 3)]
    (h3 : Nat.card (Sylow 3 G) = 10)
    (hu : Function.Injective (MulAction.toPermHom G (Sylow 3 G)))
    (P Q : Sylow 3 G) (hQ : Q ≠ P)
    (htrans : ∀ R : Sylow 3 G, R ≠ P →
      ∃ x ∈ Subgroup.normalizer (P : Set G), x • Q = R) :
    HasOrder720DegreeTenChart G := by
  classical
  let u := MulAction.toPermHom G (Sylow 3 G)
  let v : Sylow 3 G ≃ Fin 10 := (Finite.equivFin _).trans (finCongr h3)
  let f := v.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := v.permCongrHom.injective.comp hu
  let N := Subgroup.normalizer (P : Set G)
  have hN : Nat.card N = 72 := by
    have h := N.card_mul_index
    rw [← P.card_eq_index_normalizer, h3, hG] at h
    omega
  have hact (x : G) (R : Sylow 3 G) : f x (v R) = v (x • R) := by
    change v (x • v.symm (v R)) = _
    rw [v.symm_apply_apply]
  have hp : Order360NormalizerAction (N.map f) := by
    refine ⟨v P, v Q, fun h => hQ (v.injective h), ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [hact, Sylow.smul_eq_iff_mem_normalizer.mpr hx]
    · intro c hc
      obtain ⟨x, hx, hxc⟩ := htrans (v.symm c) (fun he => hc (by
        rw [← v.apply_symm_apply c, he]))
      exact ⟨f x, ⟨x, hx, rfl⟩, by rw [hact, hxc, v.apply_symm_apply]⟩
  obtain ⟨s, hs⟩ := MulAction.exists_smul_eq G P Q
  let L := Subgroup.closure ((N : Set G) ∪ {s})
  have hNL : N ≤ L := fun _ hx => Subgroup.subset_closure (Or.inl hx)
  have hsL : s ∈ L := Subgroup.subset_closure (Or.inr rfl)
  have hL : L = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x • P = P
    · exact hNL (Sylow.smul_eq_iff_mem_normalizer.mp hx)
    · obtain ⟨n, hn, he⟩ := htrans (x • P) hx
      have hfix : ((n * s)⁻¹ * x) • P = P := by
        rw [mul_smul, ← he, ← hs, ← mul_smul n s P,
          ← mul_smul (n * s)⁻¹ (n * s) P, inv_mul_cancel, one_smul]
      have hnx := hNL (Sylow.smul_eq_iff_mem_normalizer.mp hfix)
      have hns := L.mul_mem (hNL hn) hsL
      simpa only [mul_inv_cancel_left] using L.mul_mem hns hnx
  refine ⟨f, hf, N.map f, (Subgroup.card_map_of_injective hf).trans hN, hp, f s, ?_⟩
  rw [← Subgroup.map_top, ← hL, MonoidHom.map_closure]
  simp only [Set.image_union, Set.image_singleton, Subgroup.coe_map]

/-- A regular Sylow action on the nine points away from a fixed Sylow
subgroup supplies the transitivity used in the count. -/
theorem order720_degree_ten_chart_of_regular_sylow_three
    (G : FiniteGrp.{0}) (hG : Nat.card G = 720) [Fact (Nat.Prime 3)]
    (h3 : Nat.card (Sylow 3 G) = 10)
    (hu : Function.Injective (MulAction.toPermHom G (Sylow 3 G)))
    (P : Sylow 3 G) (e : Option P ≃ Sylow 3 G) (heP : e none = P)
    (he : ∀ (a : P) (x : Option P), (a : G) • e x = e (x.map (a * ·))) :
    HasOrder720DegreeTenChart G := by
  let Q := e (some 1)
  have hQP : Q ≠ P := fun h => Option.some_ne_none _ (e.injective (h.trans heP.symm))
  refine order720_degree_ten_chart_of_stabilizer_transitive G hG h3 hu P Q hQP ?_
  intro R hR
  obtain ⟨x, rfl⟩ := e.surjective R
  cases x with
  | none => exact (hR heP).elim
  | some a =>
    refine ⟨a, Subgroup.le_normalizer a.property, ?_⟩
    rw [show Q = e (some 1) by rfl, he, Option.map_some, mul_one]

private theorem order720_sylow_three_le_index_two
    (G : FiniteGrp.{0}) (hG : Nat.card G = 720) [Fact (Nat.Prime 3)]
    (H : Subgroup G) [H.Normal] (hH : Nat.card H = 360) (P : Sylow 3 G) :
    (P : Subgroup G) ≤ H := by
  have hindex : H.index = 2 := by rw [H.index_eq_card_div, hG, hH]
  have hP : Nat.card P = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 80) hG (by decide)).1
  exact Subgroup.relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 9 2)
    (hP ▸ H.relIndex_dvd_card (P : Subgroup G))
    (hindex ▸ H.relIndex_dvd_index_of_normal (P : Subgroup G)))

/-- A normal simple subgroup of order 360 gives a normal subgroup of order
two or a faithful degree-ten chart. -/
theorem order720_normal_simple_360_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 720)
    (H : Subgroup G) [H.Normal] [IsSimpleGroup H] (hH : Nat.card H = 360) :
    HasNormalPrime 2 G ∨ HasOrder720DegreeTenChart G := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let hle := order720_sylow_three_le_index_two G hG H hH
  let r : Sylow 3 G ≃ Sylow 3 H := Equiv.ofBijective (fun R => R.subtype (hle R)) ⟨
    fun _ _ h => Sylow.subtype_injective h, by
      intro R
      obtain ⟨S, hS⟩ := R.exists_comap_subtype_eq
      exact ⟨S, Sylow.ext hS⟩⟩
  have hr (x : H) (R : Sylow 3 G) : r ((x : G) • R) = x • r R :=
    (Sylow.smul_subtype (hle R) x).symm
  have h3H := order_three_hundred_sixty_simple_card_sylow_three hH
  have h3 : Nat.card (Sylow 3 G) = 10 := (Nat.card_congr r).trans h3H
  let P : Sylow 3 G := default
  let u := MulAction.toPermHom G (Sylow 3 G)
  let uH := u.domRestrict H
  have htH : uH.ker ≠ ⊤ := by
    intro ht
    let : Nontrivial (Sylow 3 G) := Finite.one_lt_card_iff_nontrivial.mp (by rw [h3]; decide)
    obtain ⟨Q, hQP⟩ := exists_ne P
    obtain ⟨x, hx⟩ := MulAction.exists_smul_eq H (r P) (r Q)
    have hx' : (x : G) • P = Q := r.injective ((hr x P).trans hx)
    have hker : uH x = 1 := MonoidHom.mem_ker.mp (ht.symm ▸ Subgroup.mem_top x)
    have he : (x : G) • P = P := congrArg (fun y : Perm (Sylow 3 G) => y P) hker
    exact hQP (hx'.symm.trans he)
  have hbH : uH.ker = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal uH.ker).resolve_right htH
  have hbsub : u.ker.subgroupOf H = ⊥ := by
    rw [← MonoidHom.ker_domRestrict]
    exact hbH
  have hd : Disjoint u.ker H := Subgroup.subgroupOf_eq_bot.mp hbsub
  let q := (QuotientGroup.mk' H).domRestrict u.ker
  have hq : Function.Injective q := by
    rw [← MonoidHom.ker_eq_bot_iff, show q.ker = H.subgroupOf u.ker by
      rw [MonoidHom.ker_domRestrict, QuotientGroup.ker_mk'], Subgroup.subgroupOf_eq_bot]
    exact hd.symm
  have hindex : Nat.card (G ⧸ H) = 2 := by rw [← H.index_eq_card, H.index_eq_card_div, hG, hH]
  have hd2 : Nat.card u.ker ∣ 2 := hindex ▸ Subgroup.card_dvd_of_injective q hq
  rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h | h
  · right
    have hu : Function.Injective u := (MonoidHom.ker_eq_bot_iff u).mp (u.ker.eq_bot_of_card_eq h)
    obtain ⟨e, heP, he⟩ := exists_sylow_three_regular_label_of_order_three_hundred_sixty hH h3H
      (fun hx hP hQ => order_three_hundred_sixty_simple_sylow_three_ti hH
        (order_three_hundred_sixty_simple_index_ge_six hH) hx hP hQ) (r P)
    let Q := r.symm (e (some 1))
    have hQ : Q ≠ P := by
      intro h
      have h' := congrArg r h
      change r (r.symm (e (some 1))) = r P at h'
      rw [r.apply_symm_apply] at h'
      exact Option.some_ne_none _ (e.injective (h'.trans heP.symm))
    refine order720_degree_ten_chart_of_stabilizer_transitive G hG h3 hu P Q hQ ?_
    intro R hR
    obtain ⟨y, hy⟩ := e.surjective (r R)
    cases y with
    | none => exact (hR (r.injective (hy.symm.trans heP))).elim
    | some a =>
      let x : H := a
      have hx : (x : G) ∈ (P : Subgroup G) := a.property
      refine ⟨x, Subgroup.le_normalizer hx, r.injective ?_⟩
      rw [hr x Q, show r Q = e (some 1) from r.apply_symm_apply _, he a, Option.map_some, mul_one, hy]
  · exact Or.inl ⟨u.ker, inferInstance, h⟩

end Erdos1160

/-- info: 'Erdos1160.order720_degree_ten_chart_of_regular_sylow_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order720_degree_ten_chart_of_regular_sylow_three

/-- info: 'Erdos1160.order720_normal_simple_360_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order720_normal_simple_360_cases
