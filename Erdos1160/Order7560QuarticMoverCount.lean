module

public import Erdos1160.Order2520GraphMoverCount
import all Erdos1160.Order2520GraphMoverCount
import Mathlib.Data.Fintype.Powerset

@[expose] public section
open Equiv MulAction Subgroup Finset
open Erdos1160.Order2520

namespace Erdos1160.Order7560

private theorem card_invariant_sevens {B E : Type*} [Group B] [Finite E] [MulAction B E]
    (hE : Nat.card E ≤ 595) (hshape : ∀ o : orbitRel.Quotient B E, Nat.card o.orbit = 7) :
    Nat.card {S : Set E // S.ncard = 70 ∧ ∀ (g : B) (x : E), x ∈ S → g • x ∈ S} ≤
      Nat.choose 85 10 := by
  classical
  let Ω := orbitRel.Quotient B E
  let _ : Fintype Ω := Fintype.ofFinite _
  let D := {S : Set E // S.ncard = 70 ∧ ∀ (g : B) (x : E), x ∈ S → g • x ∈ S}
  let w (o : Ω) := Nat.card o.orbit
  let select (S : D) := univ.filter fun o : Ω => o.out ∈ S.val
  have hiff (S : D) {o : Ω} {x : E} (hx : x ∈ o.orbit) : x ∈ S.val ↔ o.out ∈ S.val := by
    rw [orbitRel.Quotient.orbit_eq_orbit_out o Quotient.out_eq'] at hx
    obtain ⟨g, hg⟩ := hx
    constructor
    · intro h
      have hh := S.property.2 g⁻¹ x h
      rwa [← hg, inv_smul_smul] at hh
    · intro h
      exact hg ▸ S.property.2 g o.out h
  have hcost (S : D) : ∑ o ∈ select S, w o = 70 := by
    let aux := Σ o : (select S), o.val.orbit
    let inc (v : aux) : S.val := ⟨v.2.val, (hiff S v.2.property).2 (mem_filter.mp v.1.property).2⟩
    have hi : Function.Injective inc := by
      rintro ⟨o, x⟩ ⟨p, y⟩ h
      have hxy : x.val = y.val := congrArg (fun z : S.val => z.val) h
      have ho := (orbitRel.Quotient.mem_orbit.mp x.property).symm.trans
        ((congrArg (fun v : E => (Quotient.mk'' v : Ω)) hxy).trans (orbitRel.Quotient.mem_orbit.mp y.property))
      obtain rfl : o = p := Subtype.ext ho
      obtain rfl : x = y := Subtype.ext hxy
      rfl
    have hs : Function.Surjective inc := by
      intro x
      let o : Ω := Quotient.mk'' x.val
      have hx : x.val ∈ o.orbit := orbitRel.Quotient.mem_orbit.mpr rfl
      have hp : o ∈ select S := mem_filter.mpr ⟨mem_univ _,(hiff S hx).1 x.property⟩
      exact ⟨⟨⟨o,hp⟩,⟨x.val,hx⟩⟩,rfl⟩
    have h := (Nat.card_congr (Equiv.ofBijective inc ⟨hi,hs⟩)).trans S.property.1
    change Nat.card (Σ o : (select S), o.val.orbit) = 70 at h
    rw [Nat.card_sigma] at h
    rw [← Finset.sum_coe_sort]
    exact h
  have hlen (S : D) : (select S).card = 10 := by
    have hh := hcost S
    simp only [w,hshape,sum_const,nsmul_eq_mul,Nat.cast_id] at hh
    change (select S).card * 7 = 70 at hh
    omega
  let code (S : D) := (⟨select S, hlen S⟩ : {s : Finset Ω // s.card = 10})
  have hi : Function.Injective code := by
    intro S T h
    apply Subtype.ext
    ext x
    let o : Ω := Quotient.mk'' x
    have hx : x ∈ o.orbit := orbitRel.Quotient.mem_orbit.mpr rfl
    have hh := congrArg (fun c : {s : Finset Ω // s.card = 10} => o ∈ c.val) h
    rw [hiff S hx, hiff T hx]
    exact Iff.of_eq (by simpa [code, select] using hh)
  let inc (u : Σ o : Ω, o.orbit) : E := u.2.val
  have hin : Function.Injective inc := by
    rintro ⟨o,x⟩ ⟨p,y⟩ he
    have hxy : x.val = y.val := he
    have hp := (orbitRel.Quotient.mem_orbit.mp x.property).symm.trans
      ((congrArg (fun v : E => (Quotient.mk'' v : Ω)) hxy).trans (orbitRel.Quotient.mem_orbit.mp y.property))
    subst p
    obtain rfl : x = y := Subtype.ext hxy
    rfl
  have hall := (Nat.card_le_card_of_injective inc hin).trans hE
  rw [Nat.card_sigma] at hall
  simp only [hshape,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at hall
  have hnum : Fintype.card Ω ≤ 85 := by omega
  have hh := Nat.card_le_card_of_injective code hi
  simpa only [Nat.card_eq_fintype_card,Fintype.card_finset_len] using hh.trans
    (show Nat.card {s : Finset Ω // s.card = 10} ≤ Nat.choose 85 10 by
      rw [Nat.card_eq_fintype_card,Fintype.card_finset_len]; exact Nat.choose_le_choose _ hnum)
private theorem card_admissible {X : Type*} [Finite X] (hX : Nat.card X = 35) (N : Subgroup (Perm X))
    (hshape : ∀ o : orbitRel.Quotient N (Pairs X), Nat.card o.orbit = 7) :
    Nat.card {Γ : SimpleGraph X // Admissible N Γ} ≤ Nat.choose 85 10 := by
  classical
  let _ : Fintype X := Fintype.ofFinite _
  let E := Pairs X
  have hE : Nat.card E ≤ 595 := by
    change Nat.card (Sym2.diagSetᶜ : Set (Sym2 X)) ≤ _
    rw [Nat.card_eq_fintype_card, Sym2.card_diagSet_compl, ← Nat.card_eq_fintype_card, hX]
    decide
  let D := {s : Set E // s.ncard = 70 ∧ ∀ (g : N) (e : E), e ∈ s → g • e ∈ s}
  let code (Γ : {Γ : SimpleGraph X // Admissible N Γ}) : D := by
    let S : Set E := {e | e.val ∈ Γ.val.edgeSet}
    let ae : S ≃ Γ.val.edgeSet :=
      ⟨fun z => ⟨z.val.val,z.property⟩,
        fun z => ⟨⟨z.val, Γ.val.not_isDiag_of_mem_edgeSet z.property⟩, z.property⟩,
        fun _ => rfl, fun _ => rfl⟩
    have hd (x : X) : Γ.val.degree x = 4 :=
      (Γ.val.card_neighborSet_eq_degree x).symm.trans
        (Nat.card_eq_fintype_card.symm.trans (Γ.property.2.1 x))
    have hs := Γ.val.sum_degrees_eq_twice_card_edges
    simp only [hd, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card, hX] at hs
    have hec : Nat.card Γ.val.edgeSet = Γ.val.edgeFinset.card := Nat.card_eq_fintype_card.trans Γ.val.card_edgeSet
    refine ⟨S, ?_, ?_⟩
    · change Nat.card S = 70
      rw [Nat.card_congr ae, hec]
      omega
    · rintro g ⟨e, he⟩ heS
      change e.map (fun x => (g : Perm X) x) ∈ Γ.val.edgeSet
      change e ∈ Γ.val.edgeSet at heS
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hg := (mem_graphPerms_iff Γ.val g.val).mp (Γ.property.2.2 g.property)
        exact (hg x y).2 heS
  have hi : Function.Injective code := by
    intro a b h
    apply Subtype.ext
    apply SimpleGraph.edgeSet_injective
    ext z
    by_cases hz : z.IsDiag
    · exact iff_of_false (fun hm => a.val.not_isDiag_of_mem_edgeSet hm hz)
        (fun hm => b.val.not_isDiag_of_mem_edgeSet hm hz)
    · exact Iff.of_eq (congrArg (fun s : D => (⟨z,hz⟩ : E) ∈ s.val) h)
  exact (Nat.card_le_card_of_injective code hi).trans (card_invariant_sevens hE hshape)

def HasSevenGraphModel (N : Subgroup (Perm (Fin 35))) (G : FiniteGrp.{0}) : Prop :=
  ∃ Γ : SimpleGraph (Fin 35), Admissible N Γ ∧
    ∃ t : graphPerms Γ, Nonempty (G ≃* ↥(N ⊔ zpowers t.val))

theorem gWith_quartic_seven_model_le (N : Subgroup (Perm (Fin 35)))
    (hn : ∀ o : orbitRel.Quotient N (Pairs (Fin 35)), Nat.card o.orbit = 7) :
    gWith (HasSevenGraphModel N) 7560 ≤ 2822326781995470563573760 := by
  classical
  let Γs := {Γ : SimpleGraph (Fin 35) // Admissible N Γ}
  let _ : Fintype Γs := Fintype.ofFinite _
  let T := Σ Γ : Γs, graphPerms Γ.val
  let code (s : T) := cls (FiniteGrp.of ↥(N ⊔ zpowers s.2.val))
  have cover : classesWith (HasSevenGraphModel N) 7560 ⊆ Set.range code := by
    rintro _ ⟨G,⟨_,Γ,ha,t,he⟩,rfl⟩
    exact ⟨⟨⟨Γ,ha⟩,t⟩,((cls_eq_iff G _).2 he).symm⟩
  have hrow : Nat.card T ≤ 2822326781995470563573760 := by
    change Nat.card (Σ Γ : Γs, graphPerms Γ.val) ≤ _
    rw [Nat.card_sigma]
    have h := sum_le_sum (s := univ) (fun (Γ : Γs) _ => card_graph_movers (by simp) N Γ.val Γ.property)
    simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card] at h
    exact (h.trans (Nat.mul_le_mul_right _ (card_admissible (by simp) N hn))).trans_eq (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
  exact (Set.ncard_le_ncard cover (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hrow)

end Erdos1160.Order7560
