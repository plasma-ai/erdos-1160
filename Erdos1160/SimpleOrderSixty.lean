module

public import Erdos1160.Classes
public import Erdos1160.PrimeSylowElements
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Simple groups of order sixty

The elements of orders three and five leave too few elements for fifteen
pairwise disjoint Sylow two subgroups. In the intersecting case, a
centralizer gives a subgroup of index five. The resulting faithful action
identifies the group with the alternating group.
-/

@[expose] public section

open CategoryTheory Equiv.Perm

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

/-- A faithful coset action on five points identifies a group of order
sixty with the alternating group. -/
theorem mulEquiv_alternating_five_of_index_five_of_normalCore_eq_bot
    (hG : Nat.card G = 60) (H : Subgroup G) (hH : H.index = 5)
    (hcore : H.normalCore = ⊥) : Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  let e : G ⧸ H ≃ Fin 5 := (Finite.equivFin _).trans (finCongr (H.index_eq_card.symm.trans hH))
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))
  have hinj : Function.Injective (MulAction.toPermHom G (G ⧸ H)) :=
    (MonoidHom.ker_eq_bot_iff _).mp (H.normalCore_eq_ker.symm.trans hcore)
  let e' : G ≃* f.range := MonoidHom.ofInjective (e.permCongrHom.injective.comp hinj)
  have hcard : Nat.card f.range = 60 := (Nat.card_congr e'.toEquiv).symm.trans hG
  have hindex : f.range.index = 2 := by
    rw [f.range.index_eq_card_div, hcard, Nat.card_perm, Nat.card_fin]
    decide +kernel
  exact ⟨e'.trans (MulEquiv.subgroupCongr (eq_alternatingGroup_of_index_eq_two hindex))⟩

variable [IsSimpleGroup G]

omit [Finite G] in
private theorem normalCore_eq_bot_of_simple (H : Subgroup G) (hH : H ≠ ⊤) :
    H.normalCore = ⊥ :=
  (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right fun h =>
    hH (top_le_iff.mp (h ▸ H.normalCore_le))

private theorem five_le_index_of_proper_of_simple_sixty (hG : Nat.card G = 60)
    (H : Subgroup G) (hH : H ≠ ⊤) : 5 ≤ H.index := by
  have hd := card_core_quotient_dvd_factorial H
  rw [normalCore_eq_bot_of_simple H hH, ← Subgroup.index_eq_card, Subgroup.index_bot, hG] at hd
  by_contra! hl
  exact (by decide : ¬ 60 ∣ Nat.factorial 4) (hd.trans (Nat.factorial_dvd_factorial (by omega)))

private theorem five_le_card_sylow_of_simple_sixty (hG : Nat.card G = 60)
    {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hP : 1 < Nat.card P) (hP' : Nat.card P < 60) : 5 ≤ Nat.card (Sylow p G) := by
  rw [P.card_eq_index_normalizer]
  apply five_le_index_of_proper_of_simple_sixty hG
  intro hn
  have hnormal : (P : Subgroup G).Normal := Subgroup.normalizer_eq_top_iff.mp hn
  let : (P : Subgroup G).Normal := hnormal
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G) with he | he
  · exact (not_lt_of_ge ((Subgroup.eq_bot_iff_card _).mp he).le) hP
  · exact (not_lt_of_ge (by rw [he, Subgroup.card_top, hG])) hP'

private theorem card_remaining_of_simple_sixty (hG : Nat.card G = 60) :
    Nat.card {x : G // x ∉ ({x : G | orderOf x = 3} ∪ {x : G | orderOf x = 5} : Set G)} ≤ 16 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  let Q : Sylow 5 G := Classical.choice inferInstance
  have hP (R : Sylow 3 G) : Nat.card R = 3 ∧ R.index = 20 := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul R (a := 1)
      (by simpa only [pow_one] using hG) (by decide : ¬ 3 ∣ 20)
  have hQ (R : Sylow 5 G) : Nat.card R = 5 ∧ R.index = 12 := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul R (a := 1)
      (by simpa only [pow_one] using hG) (by decide : ¬ 5 ∣ 12)
  have h3lo := five_le_card_sylow_of_simple_sixty hG P
    (by rw [(hP P).1]; decide) (by rw [(hP P).1]; decide)
  have h5lo := five_le_card_sylow_of_simple_sixty hG Q
    (by rw [(hQ Q).1]; decide) (by rw [(hQ Q).1]; decide)
  have hd3 : Nat.card (Sylow 3 G) ∣ 20 := (hP P).2 ▸ P.card_dvd_index
  have hd5 : Nat.card (Sylow 5 G) ∣ 12 := (hQ Q).2 ▸ Q.card_dvd_index
  have h3hi := Nat.le_of_dvd (by decide : 0 < 20) hd3
  have h5hi := Nat.le_of_dvd (by decide : 0 < 12) hd5
  have hm3 := card_sylow_modEq_one 3 G
  have hm5 := card_sylow_modEq_one 5 G
  change Nat.card (Sylow 3 G) % 3 = 1 % 3 at hm3
  change Nat.card (Sylow 5 G) % 5 = 1 % 5 at hm5
  have hc3 : 10 ≤ Nat.card (Sylow 3 G) := by
    by_contra! hlt
    have he : Nat.card (Sylow 3 G) = 7 := by omega
    rw [he] at hd3
    exact (by decide : ¬ 7 ∣ 20) hd3
  have hc5 : 6 ≤ Nat.card (Sylow 5 G) := by omega
  have ho3 := sylow_card_mul_pred_le_card_orderOf (fun R => (hP R).1)
  have ho5 := sylow_card_mul_pred_le_card_orderOf (fun R => (hQ R).1)
  let X : Set G := {x | orderOf x = 3}
  let Y : Set G := {x | orderOf x = 5}
  have hd : Disjoint X Y := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (by decide : (3 : ℕ) ≠ 5) (hx.symm.trans hy)
  have hsum := Set.ncard_add_ncard_compl (X ∪ Y)
  rw [Set.ncard_union_eq hd] at hsum
  change X.ncard + Y.ncard + Nat.card {x : G // x ∉ X ∪ Y} = Nat.card G at hsum
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq (s := Y), hG] at hsum
  change Nat.card {x : G // orderOf x = 3} + Nat.card {x : G // orderOf x = 5} +
    Nat.card {x : G // x ∉ X ∪ Y} = 60 at hsum
  change Nat.card {x : G // x ∉ X ∪ Y} ≤ 16
  omega

private theorem exists_intersecting_sylow_two_of_simple_sixty (hG : Nat.card G = 60)
    (hcount : Nat.card (Sylow 2 G) = 15) :
    ∃ (P Q : Sylow 2 G) (x : G), P ≠ Q ∧ x ≠ 1 ∧ x ∈ (P : Subgroup G) ∧ x ∈ (Q : Subgroup G) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hcard (P : Sylow 2 G) : Nat.card P = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 15) hG (by decide)).1
  let X : Set G := {x | orderOf x = 3}
  let Y : Set G := {x | orderOf x = 5}
  let A := Σ P : Sylow 2 G, {x : P // x ≠ 1}
  let f (a : A) : {x : G // x ∉ X ∪ Y} := ⟨a.2.1, by
    have hd := (a.1 : Subgroup G).orderOf_dvd_natCard a.2.1.property
    rw [hcard] at hd
    rintro (h | h)
    · change orderOf (a.2.1 : G) = 3 at h
      exact (by decide : ¬ 3 ∣ 4) (h ▸ hd)
    · change orderOf (a.2.1 : G) = 5 at h
      exact (by decide : ¬ 5 ∣ 4) (h ▸ hd)⟩
  have hA : Nat.card A = 45 := by
    have hlocal (P : Sylow 2 G) : Nat.card {x : P // x ≠ 1} = 3 := by
      let s : Set P := {1}
      have h := Set.ncard_compl s
      rw [Set.ncard_singleton, hcard P] at h
      exact h
    let : Fintype (Sylow 2 G) := Fintype.ofFinite _
    let (P : Sylow 2 G) : Fintype {x : P // x ≠ 1} := Fintype.ofFinite _
    rw [show A = (Σ P : Sylow 2 G, {x : P // x ≠ 1}) from rfl, Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    simp [← Nat.card_eq_fintype_card, hlocal, hcount]
  have hn : ¬ Function.Injective f := by
    intro hi
    have hb := Nat.card_le_card_of_injective f hi
    have hc := card_remaining_of_simple_sixty hG
    change Nat.card {x : G // x ∉ X ∪ Y} ≤ 16 at hc
    omega
  obtain ⟨⟨P, x⟩, ⟨Q, y⟩, he, hne⟩ := Function.not_injective_iff.mp hn
  have hxy : (x.1 : G) = (y.1 : G) := congrArg (fun z : {z : G // z ∉ X ∪ Y} => (z : G)) he
  have hPQ : P ≠ Q := by
    rintro rfl
    exact hne (congrArg (Sigma.mk P) (Subtype.ext (Subtype.ext hxy)))
  refine ⟨P, Q, x.1, hPQ, ?_, x.1.property, hxy ▸ y.1.property⟩
  exact fun hx => x.property (Subtype.ext hx)

private theorem centralizer_index_five_of_intersecting_sylow_two_of_simple_sixty
    (hG : Nat.card G = 60) {P Q : Sylow 2 G} (hPQ : P ≠ Q)
    {x : G} (hx : x ≠ 1) (hxP : x ∈ (P : Subgroup G)) (hxQ : x ∈ (Q : Subgroup G)) :
    (Subgroup.centralizer ({x} : Set G)).index = 5 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let C := Subgroup.centralizer ({x} : Set G)
  have hcard (R : Sylow 2 G) : Nat.card R = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 2) (k := 15) hG (by decide)).1
  have hle (R : Sylow 2 G) (hR : x ∈ (R : Subgroup G)) : (R : Subgroup G) ≤ C := by
    have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (hcard R)
    intro y hy
    exact Subgroup.mem_centralizer_singleton_iff.mpr <|
      congrArg (fun z : R => (z : G)) (hcomm.is_comm.comm ⟨y, hy⟩ ⟨x, hR⟩)
  have hgt : 4 < Nat.card C := by
    by_contra! hleC
    have heP := Subgroup.eq_of_le_of_card_ge (hle P hxP) (by simpa [hcard P] using hleC)
    have heQ := Subgroup.eq_of_le_of_card_ge (hle Q hxQ) (by simpa [hcard Q] using hleC)
    exact hPQ (Sylow.ext (heP.trans heQ.symm))
  have hC : C ≠ ⊤ := by
    intro htop
    have hxcenter : x ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun y => by
      have hy : y ∈ C := by rw [htop]; exact Subgroup.mem_top y
      exact Subgroup.mem_centralizer_singleton_iff.mp hy
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with hc | hc
    · exact hx (Subgroup.mem_bot.mp (hc ▸ hxcenter))
    · let : IsMulCommutative G := Subgroup.center_eq_top_iff.mp hc
      let : (P : Subgroup G).Normal := (P : Subgroup G).normal_of_isMulCommutative
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G) with he | he
      · have hp := hcard P
        change Nat.card (P : Subgroup G) = 4 at hp
        rw [he, Subgroup.card_bot] at hp
        contradiction
      · have hp := hcard P
        change Nat.card (P : Subgroup G) = 4 at hp
        rw [he, Subgroup.card_top, hG] at hp
        contradiction
  have hl := five_le_index_of_proper_of_simple_sixty hG C hC
  have hd : 4 ∣ Nat.card C := (hcard P) ▸ Subgroup.card_dvd_of_le (hle P hxP)
  have hmul := C.card_mul_index.trans hG
  have hbound : Nat.card C ≤ 12 := by
    have hh : Nat.card C * 5 ≤ 60 := (Nat.mul_le_mul_left _ hl).trans_eq hmul
    omega
  have hcases : Nat.card C = 8 ∨ Nat.card C = 12 := by omega
  rcases hcases with h | h
  · rw [h] at hmul
    omega
  · rw [h] at hmul
    change C.index = 5
    omega

/-- A simple group of order sixty has a subgroup of index five. -/
theorem exists_subgroup_index_five_of_simple_sixty (hG : Nat.card G = 60) :
    ∃ H : Subgroup G, H.index = 5 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let P : Sylow 2 G := Classical.choice inferInstance
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 15) hG (by decide)
  have hl := five_le_card_sylow_of_simple_sixty hG P
    (by rw [hP.1]; decide) (by rw [hP.1]; decide)
  have hd : Nat.card (Sylow 2 G) ∣ 15 := hP.2 ▸ P.card_dvd_index
  have hu := Nat.le_of_dvd (by decide : 0 < 15) hd
  have hc : Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15 := by
    interval_cases h : Nat.card (Sylow 2 G) <;> norm_num at hd <;> simp
  rcases hc with h | h
  · exact ⟨Subgroup.normalizer (P : Set G), P.card_eq_index_normalizer.symm.trans h⟩
  · obtain ⟨R, S, x, hrs, hx, hxr, hxs⟩ := exists_intersecting_sylow_two_of_simple_sixty hG h
    exact ⟨Subgroup.centralizer ({x} : Set G),
      centralizer_index_five_of_intersecting_sylow_two_of_simple_sixty hG hrs hx hxr hxs⟩

/-- Every simple group of order sixty is isomorphic to the alternating group. -/
theorem mulEquiv_alternating_five_of_simple_sixty (hG : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  obtain ⟨H, hH⟩ := exists_subgroup_index_five_of_simple_sixty hG
  have htop : H ≠ ⊤ := by
    intro he
    rw [he, Subgroup.index_top] at hH
    contradiction
  exact mulEquiv_alternating_five_of_index_five_of_normalCore_eq_bot hG H hH
    (normalCore_eq_bot_of_simple H htop)

/-- There is at most one simple group of order sixty up to isomorphism. -/
theorem simple_order_sixty_classes_le : gWith (fun G => IsSimpleGroup G) 60 ≤ 1 := by
  let A := FiniteGrp.of (alternatingGroup (Fin 5))
  have hsub : classesWith (fun G => IsSimpleGroup G) 60 ⊆ {cls A} := by
    rintro _ ⟨G, ⟨hG, hs⟩, rfl⟩
    let : IsSimpleGroup G := hs
    exact Set.mem_singleton_iff.mpr ((cls_eq_iff G A).mpr (mulEquiv_alternating_five_of_simple_sixty hG))
  calc
    _ ≤ ({cls A} : Set _).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton _)
    _ = 1 := Set.ncard_singleton _

/-- info: 'Erdos1160.simple_order_sixty_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_order_sixty_classes_le

end Erdos1160
