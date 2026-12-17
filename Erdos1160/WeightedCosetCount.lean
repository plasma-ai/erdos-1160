module

public import Erdos1160.WeightedCosetActions
import all Erdos1160.Order2520MoverGeneration
import Erdos1160.Order4032InvolutionMovers

/-! # Counting from a maximal subgroup's permutation action and one involution -/

@[expose] public section

open Equiv MulAction Subgroup Finset
namespace Erdos1160.WeightedCosets

noncomputable def actionRange (A X : Type) [Group A] [Finite X] [MulAction A X] (d : ℕ) :
    Subgroup (Perm (Fin d)) := by
  classical
  exact if h : Nat.card X = d then
    ((((Finite.equivFin X).trans (finCongr h)).permCongrHom.toMonoidHom).comp (toPermHom A X)).range
  else ⊥

theorem transport_range {A G X Y : Type} [Group A] [Group G] [Finite X] [Finite Y] [MulAction A Y]
    (H : Subgroup G) (m : A ≃* H) (d : ℕ) (hx : Nat.card X = d)
    (ρ : G →* Perm X) (hf : Function.Injective ρ) (e : Y ≃ X)
    (he : ∀ a : A, ∀ y : Y, e (a • y) = ρ (m a : G) (e y)) :
    ∃ F : G →* Perm (Fin d), Function.Injective F ∧ H.map F = actionRange A Y d := by
  classical
  have hy := (Nat.card_congr e).trans hx
  let L := (Finite.equivFin Y).trans (finCongr hy)
  let s := e.symm.trans L
  let F := s.permCongrHom.toMonoidHom.comp ρ
  have hF : Function.Injective F := s.permCongrHom.injective.comp hf
  let φ := L.permCongrHom.toMonoidHom.comp (toPermHom A Y)
  have heq (a : A) : F (m a : G) = φ a := by
    apply Equiv.ext
    intro i
    obtain ⟨y,rfl⟩ := L.surjective i
    change L (e.symm (ρ (m a : G) (e (L.symm (L y))))) = L (a • L.symm (L y))
    rw [L.symm_apply_apply,← he,e.symm_apply_apply]
  refine ⟨F,hF,?_⟩
  simp only [actionRange,hy, dite_true]
  change H.map F = φ.range
  ext i
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨m.symm ⟨g,hg⟩,?_⟩
    rw [← heq,m.apply_symm_apply]
  · rintro ⟨a,rfl⟩
    exact ⟨m a,(m a).property,heq a⟩

abbrev Involutions (d : ℕ) := {t : Perm (Fin d) // t^2=1}

/-- The abstract subgroup, its permutation representation, and one involution specify the group. -/
theorem count (P : FiniteGrp.{0} → Prop) {h n d B b : ℕ}
    (I : FiniteGrp.{0} → Type) [∀ A, Finite (I A)] (J : (A : FiniteGrp.{0}) → I A → Subgroup (Perm (Fin d)))
    (hc : ∀ A : FiniteGrp.{0}, Nat.card A = h → Nat.card (I A) ≤ B)
    (ht : Nat.card (Involutions d) ≤ b) (heven : 2 ∣ n)
    (cover : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G → IsSimpleGroup G ∧
      ∃ H : Subgroup G, Nat.card H = h ∧ IsCoatom H ∧
        ∀ A : FiniteGrp.{0}, (A ≃* H) → ∃ (i : I A) (F : G →* Perm (Fin d)),
          Function.Injective F ∧ H.map F = J A i) :
    gWith P n ≤ g h * B * b := by
  classical
  let C := cls '' {A : FiniteGrp.{0} | Nat.card A = h}
  let : Finite C := (classes_finite h).to_subtype
  let := Fintype.ofFinite C
  have hrep (c : C) : ∃ A : FiniteGrp.{0}, Nat.card A = h ∧ cls A = c.val := c.property
  choose A hA hAc using hrep
  let T := ((c : C) × I (A c)) × Involutions d
  let model (t : T) := cls (FiniteGrp.of ↥(J (A t.1.1) t.1.2 ⊔ zpowers t.2.val))
  have hsub : classesWith P n ⊆ Set.range model := by
    rintro _ ⟨G,⟨hG,hP⟩,rfl⟩
    obtain ⟨hs,H,hH,hm,rep⟩ := cover G hG hP
    let : IsSimpleGroup G := hs
    let H' := FiniteGrp.of H
    let c : C := ⟨cls H',H',hH,rfl⟩
    obtain ⟨m⟩ := (cls_eq_iff (A c) H').mp (hAc c)
    obtain ⟨i,F,hF,hJ⟩ := rep (A c) m
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ heven)
    obtain ⟨u,hu,hout⟩ := Order2520.exists_involution_outside H hm.1 v hv
    have hgen : H ⊔ zpowers u = ⊤ := hm.2 _ (lt_of_le_of_ne le_sup_left fun he => hout (by
      rw [he]; exact (show zpowers u ≤ H ⊔ zpowers u from le_sup_right) (mem_zpowers u)))
    let t : Involutions d := ⟨F u,by rw [← map_pow,← hu,pow_orderOf_eq_one,map_one]⟩
    have hr : F.range = J (A c) i ⊔ zpowers t.val := by
      rw [← Subgroup.map_top,← hgen,Subgroup.map_sup,hJ,MonoidHom.map_zpowers]
    exact ⟨⟨⟨c,i⟩,t⟩,((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hF).trans (MulEquiv.subgroupCongr hr)⟩).symm⟩
  have hcard : Nat.card ((c : C) × I (A c)) ≤ g h * B := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _c : C, B := Finset.sum_le_sum fun c _ => hc _ (hA c)
      _ = Nat.card C * B := by simp [Nat.card_eq_fintype_card]
      _ = _ := by rw [Nat.card_coe_set_eq]; rfl
  exact (Set.ncard_le_ncard hsub (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans
      (show Nat.card T ≤ _ by rw [Nat.card_prod]; exact Nat.mul_le_mul hcard ht))

end Erdos1160.WeightedCosets
