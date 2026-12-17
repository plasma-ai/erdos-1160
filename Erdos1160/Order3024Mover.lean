module

public import Erdos1160.Order3024ComplementCodes
public import Erdos1160.Order3024FixedOrbit
public import Mathlib.GroupTheory.Perm.Centralizer
import all Erdos1160.Order1512SevenCoordinates
import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order3024

abbrev Ambient := Perm Order1512Points
def markedGroup (b : Binary) (c : Cube) : Subgroup Ambient :=
  zpowers order1512SevenShift ⊔ (complement b c).map order1512BlockLinearHom
abbrev three (c : Cube) := order1512BlockLinearHom c.val
def Mover (c : Cube) := {t : Ambient // orderOf (three c) = 3 ∧
  (Nat.card (Function.fixedPoints (three c)) = 3 ∨ Nat.card (Function.fixedPoints (three c)) = 6) ∧
  t ∈ normalizer (zpowers (three c) : Set Ambient)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem fixed_count_cases (c : Cube) (hc : orderOf c.val = 3) :
    Nat.card (Function.fixedPoints (three c)) = 3 ∨
    Nat.card (Function.fixedPoints (three c)) = 6 ∨
    Nat.card (Function.fixedPoints (three c)) = 15 := by
  let F (u : Linear) := (Finset.univ.filter
    fun x : Order1512Points => order1512BlockLinearHom u x = x).card
  have h : ∀ u : Linear, u ^ 3 = 1 → u ≠ 1 → F u = 3 ∨ F u = 6 ∨ F u = 15 := by
    dsimp only [F]
    decide +kernel
  have he : Nat.card (Function.fixedPoints (three c)) = F c.val := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card {x : Order1512Points // order1512BlockLinearHom c.val x = x} = _
    rw [Fintype.card_subtype]
  rw [he]
  exact h c.val c.property (by rintro h; rw [h, orderOf_one] at hc; contradiction)

theorem exists_mover_model (G : FiniteGrp.{0}) (hG : Nat.card G = 3024)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    ∃ b : Binary, ∃ c : Cube, ∃ t : Mover c,
      Nonempty (G ≃* ↥(markedGroup b c ⊔ zpowers t.val)) := by
  classical
  obtain ⟨I, ⟨e⟩, K, hK, hN, ht, hmax⟩ := exists_order3024_linearized_image G hG hrad
  obtain ⟨b, c, hc, rfl⟩ := exists_complement_code K hK
  let N := markedGroup b c
  change N = I ⊓ stabilizer Ambient (none : Order1512Points) at hN
  have hNI : N ≤ I := hN.le.trans inf_le_left
  have hdN : three c ∈ N := (show (complement b c).map order1512BlockLinearHom ≤ N from le_sup_right)
    (mem_map_of_mem _ ((show zpowers c.val ≤ complement b c from le_sup_right) (mem_zpowers _)))
  let d : I := ⟨three c, hNI hdN⟩
  have hdo : orderOf (three c) = 3 := (orderOf_injective _ order1512BlockLinearHom_injective _).trans hc
  have hd : orderOf d = 3 := (Subgroup.orderOf_coe d).symm.trans hdo
  have ht' (x : Order1512Points) : ∃ g : I, g • (none : Order1512Points) = x := by
    obtain ⟨g, hg, h⟩ := ht x
    exact ⟨⟨g, hg⟩, h⟩
  have hI : Nat.card I = 3024 := (Nat.card_congr e.symm.toEquiv).trans hG
  have horbit : orbit I (none : Order1512Points) = Set.univ :=
    Set.eq_univ_of_forall fun x => ht' x
  have hS : Nat.card (stabilizer I (none : Order1512Points)) = 84 := by
    have h := (stabilizer I (none : Order1512Points)).card_mul_index
    rw [index_stabilizer, horbit, Set.ncard_univ, Erdos1160.card_order1512Points, hI] at h
    omega
  let W := normalizer (zpowers d : Set I)
  have ho : orbit W (none : Order1512Points) = fixedBy Order1512Points d :=
    order3024_fixedBy_eq_normalizer_orbit none d hd (order1512BlockLinearHom_none _) ht' hS
  have he : fixedBy Order1512Points d = Function.fixedPoints (three c) := rfl
  have hdiv : Nat.card (Function.fixedPoints (three c)) ∣ 3024 := by
    have hw : Nat.card (orbit W (none : Order1512Points)) ∣ Nat.card W := by
      exact ⟨Nat.card (stabilizer W (none : Order1512Points)), by
        simpa only [Nat.card_prod] using
          (Nat.card_congr (orbitProdStabilizerEquivGroup W (none : Order1512Points))).symm⟩
    rw [ho, he] at hw
    exact hw.trans (hI ▸ W.card_subgroup_dvd_card)
  have hfix : Nat.card (Function.fixedPoints (three c)) = 3 ∨
      Nat.card (Function.fixedPoints (three c)) = 6 := by
    rcases fixed_count_cases c hc with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact ((by decide : ¬ 15 ∣ 3024) (h ▸ hdiv)).elim
  have hmove : ∃ w : W, w • (none : Order1512Points) ≠ none := by
    by_contra! h
    have hsingle : orbit W (none : Order1512Points) = {none} := by
      ext x
      constructor
      · rintro ⟨w, rfl⟩
        exact h w
      · rintro rfl
        exact mem_orbit_self _
    rw [ho, he] at hsingle
    have hs : Nat.card (Function.fixedPoints (three c)) = 1 := by rw [hsingle]; simp
    omega
  obtain ⟨w, hw⟩ := hmove
  let t : Ambient := w.val.val
  have htNorm : t ∈ normalizer (zpowers (three c) : Set Ambient) := by
    apply mem_normalizer_iff_map_conj_eq.mpr
    have h := mem_normalizer_iff_map_conj_eq.mp w.property
    change (zpowers d).map (MulAut.conj (w : I)).toMonoidHom = zpowers d at h
    rw [MonoidHom.map_zpowers] at h
    have hh := congrArg (Subgroup.map I.subtype) h
    simp only [MonoidHom.map_zpowers] at hh
    have hconj : I.subtype ((MulAut.conj (w : I)).toMonoidHom d) =
        MulAut.conj t (three c) := MulAut.coe_conj_apply (w : I) d
    rw [MonoidHom.map_zpowers]
    calc
      _ = zpowers (I.subtype ((MulAut.conj (w : I)).toMonoidHom d)) :=
        congrArg zpowers hconj.symm
      _ = zpowers (I.subtype d) := hh
      _ = _ := rfl
  refine ⟨b, c, ⟨t, hdo, hfix, htNorm⟩, ?_⟩
  have htI : t ∈ I := w.val.property
  have hi : N ⊔ zpowers t = N ∨ N ⊔ zpowers t = I :=
    hmax (N ⊔ zpowers t) le_sup_left (sup_le hNI (zpowers_le.mpr htI))
  have hsup : N ⊔ zpowers t = I := hi.resolve_left (by
    intro h
    have hle : zpowers t ≤ N := (show zpowers t ≤ N ⊔ zpowers t from le_sup_right).trans h.le
    have hmem : t ∈ I ⊓ stabilizer Ambient (none : Order1512Points) := hN.le (hle (mem_zpowers t))
    exact hw (show t none = none from hmem.2))
  exact ⟨e.trans (MulEquiv.subgroupCongr hsup.symm)⟩

theorem mover_card_le (c : Cube) : Nat.card (Mover c) ≤ 308558896128000 := by
  classical
  rcases isEmpty_or_nonempty (Mover c) with h | hn
  · rw [@Nat.card_of_isEmpty _ h]
    exact Nat.zero_le _
  let t : Mover c := Classical.choice hn
  let d := three c
  let C := zpowers d
  have hd : orderOf d = 3 := t.prop.1
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hc : Nat.card C = 3 := (Nat.card_zpowers _).trans hd
  let : IsCyclic C := isCyclic_of_prime_card hc
  let f := C.normalizerMonoidHom
  have hr : Nat.card f.range ≤ 2 := by
    have hA : Nat.card (MulAut C) = 2 := by rw [IsCyclic.card_mulAut, hc]; decide
    exact hA ▸ f.range.card_le_card_group
  have hker : Nat.card f.ker = Nat.card (centralizer ({d} : Set Ambient)) := by
    change Nat.card C.normalizerMonoidHom.ker = _
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set Ambient))).toEquiv]
    rw [show C = zpowers d from rfl, zpowers_eq_closure, centralizer_closure]
  have hX : Fintype.card Order1512Points = 36 :=
    Fintype.card_eq_nat_card.trans Erdos1160.card_order1512Points
  have htype := Perm.cycleType_of_pow_prime_eq_one (hd ▸ pow_orderOf_eq_one d)
  have hsum : d.cycleType.sum = d.cycleType.card * 3 := by
    calc
      _ = (Multiset.replicate d.cycleType.card 3).sum := congrArg Multiset.sum htype
      _ = _ := by simp [Multiset.sum_replicate]
  have hfixed := Perm.card_fixedPoints d
  rw [← Nat.card_eq_fintype_card, hX, hsum] at hfixed
  have hb : Nat.card f.ker ≤ 154279448064000 := by
    rw [hker, Perm.nat_card_centralizer, hX]
    rcases t.prop.2.1 with h | h
    · change Nat.card (Function.fixedPoints d) = 3 at h
      have hk : d.cycleType.card = 11 := by omega
      rw [htype, hk]
      decide +kernel
    · change Nat.card (Function.fixedPoints d) = 6 at h
      have hk : d.cycleType.card = 10 := by omega
      rw [htype, hk]
      decide +kernel
  let j (u : Mover c) : normalizer (C : Set Ambient) := ⟨u.val, u.property.2.2⟩
  have hj : Function.Injective j := by
    intro u v h
    apply Subtype.ext
    exact congrArg (fun z : normalizer (C : Set Ambient) => (z : Ambient)) h
  calc
    _ ≤ Nat.card (normalizer (C : Set Ambient)) := Nat.card_le_card_of_injective j hj
    _ = Nat.card f.ker * Nat.card f.range := (Subgroup.card_ker_mul_card_range f).symm
    _ ≤ 154279448064000 * 2 := Nat.mul_le_mul hb hr
    _ = _ := by decide

end Erdos1160.Order3024
