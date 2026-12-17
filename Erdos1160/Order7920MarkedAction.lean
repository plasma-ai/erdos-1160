module

public import Erdos1160.Order7920CosetProfile

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order7920

abbrev MarkedSpace {A : Type*} [Group A] (Q : Sylow 5 A) := Space Q ![1,3,2]

theorem marked_action (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 7920)
    (P : Sylow 11 G) {A : Type} [Group A] [Finite A] (m : A ≃* normalizer (P : Set G))
    (Q : Sylow 5 A) :
    ∃ e : MarkedSpace Q ≃ Sylow 11 G,
      (∀ (a : A) x, e (a • x) = (m a : G) • e x) ∧
      Nat.card (fixedPoints Q (MarkedSpace Q)) = 4 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let M := normalizer (P : Set G)
  let X := Sylow 11 G
  let f := M.subtype.comp m.toMonoidHom
  let hf : Function.Injective f := M.subtype_injective.comp m.injective
  let _ : MulAction A X := MulAction.compHom X f
  have hinfo := eleven G hg P
  have ha : Nat.card A = 55 := (Nat.card_congr m.toEquiv).trans hinfo.2.2.1
  have hq : Nat.card Q = 5 := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 11) ha (by decide)).1
  let R := Q.mapSurjective (f := m.toMonoidHom) m.surjective
  have hn : normalizer (Q : Set A) = Q.toSubgroup := by
    apply Subgroup.map_injective (f := m.toMonoidHom) m.injective
    exact (Subgroup.map_normalizer_eq_of_bijective Q.toSubgroup (f := m.toMonoidHom) m.bijective).trans
      (five_self_normalizing G hg P R)
  have hbase (a : A) : a • (P : X) = P := Sylow.smul_eq_iff_mem_normalizer.mpr (m a).property
  have hsmall (x : X) (hx : x ≠ P) : Nat.card (stabilizer A x) = 1 ∨ Nat.card (stabilizer A x) = 5 := by
    have e : (stabilizer A x : Type _) ≃ stabilizer M x := m.toEquiv.subtypeEquiv (fun _ => Iff.rfl)
    rw [Nat.card_congr e]
    exact stabilizer_card G hg P x hx
  have hc (x : X) : stabilizer A x = ⊤ ∨ Nat.card (stabilizer A x) = 5 ∨ stabilizer A x = ⊥ := by
    by_cases hx : x = P
    · exact Or.inl (eq_top_iff.mpr fun a _ => hx ▸ hbase a)
    · exact (hsmall x hx).elim (fun h => Or.inr (Or.inr (Subgroup.card_eq_one.mp h))) (fun h => Or.inr (Or.inl h))
  obtain ⟨v,e,he⟩ := exists_cosets (X := X) ha Q hc
  have hfixA : fixedPoints (⊤ : Subgroup A) X = {P} := by
    ext x
    constructor
    · intro hx
      by_contra hne
      have hh : stabilizer A x = ⊤ := eq_top_iff.mpr fun a _ => mem_fixedPoints.mp hx ⟨a,mem_top a⟩
      have hs := hsmall x hne
      rw [hh,card_top,ha] at hs
      omega
    · rintro rfl
      exact mem_fixedPoints.mpr fun a => hbase a
  let D := Q.toSubgroup.map f
  have hD : Nat.card D = 5 := (card_map_of_injective hf).trans hq
  let W := (Q.isPGroup'.map f).toSylow (show ¬5 ∣ D.index by rw [D.index_eq_card_div,hg,hD]; decide)
  have hsets : fixedPoints Q X = fixedPoints W X := by
    ext x
    constructor
    · intro h
      apply mem_fixedPoints.mpr
      rintro ⟨_,a,ha',rfl⟩
      exact mem_fixedPoints.mp h ⟨a,ha'⟩
    · intro h
      exact mem_fixedPoints.mpr fun a => mem_fixedPoints.mp h ⟨f a,mem_map_of_mem f a.property⟩
  have hpfix : P ∈ fixedPoints W X := by
    rw [← hsets]
    exact mem_fixedPoints.mpr fun a => hbase a
  have hdiv := fixedPoints_card_dvd_normalizer W P hpfix
  have h120 : Nat.card (fixedPoints Q X) ∣ 120 := by
    rw [hsets]
    rcases normalizer_five_card hg W with h | h
    · exact h ▸ hdiv
    · exact (h ▸ hdiv : _ ∣ 20).trans (by decide)
  obtain ⟨hv,h4⟩ := profile_numbers Q ha hq hn v ((Nat.card_congr e).trans hinfo.2.1)
    ((card_fixed_equiv e he ⊤).trans (by rw [hfixA]; simp))
    ((card_fixed_equiv e he Q.toSubgroup).symm ▸ h120)
  have heq := funext hv
  subst v
  exact ⟨e,he,h4⟩

end Erdos1160.Order7920
