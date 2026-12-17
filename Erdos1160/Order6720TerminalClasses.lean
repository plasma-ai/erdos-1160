module

public import Erdos1160.Order6720TerminalRoots
import all Erdos1160.Order1040InvolutionBudget
import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic.IntervalCases

/-!
# The two exceptional involution classes at order 6720
-/

@[expose] public section

open Subgroup

namespace Erdos1160.Order6720

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
private theorem orderOf_conjugate {u v : G} (h : IsConj u v) : orderOf v=orderOf u := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  exact (MulAut.conj g).orderOf_eq u

omit [Finite G] in
private theorem class_product (u : G) : Nat.card (centralizer ({u} : Set G))*(conjugatesOf u).ncard=Nat.card G := by
  rw [← index_centralizer_eq_ncard]
  exact (centralizer ({u} : Set G)).card_mul_index

omit [Finite G] in
private theorem inverse_ne_of_order_four {u : G} (hu : orderOf u=4) : u⁻¹≠u := by
  intro he
  have hs : u^2=1 := (pow_two u).trans ((congrArg (u * ·) he.symm).trans (mul_inv_cancel _))
  have hd := orderOf_dvd_of_pow_eq_one hs
  rw [hu] at hd
  exact (by decide : ¬ 4∣2) hd

omit [Finite G] in
private theorem two_roots_per_conjugate {x : G} (hx : orderOf x=4) :
    ∃ R : Set G, R.ncard = 2*(conjugatesOf (x^2)).ncard ∧
      (∀ y ∈ R, orderOf y=4) ∧ (∀ y ∈ R, y^2=x^2 → y=x ∨ y=x⁻¹) := by
  classical
  let T := conjugatesOf (x^2)
  have ht : orderOf (x^2)=2 := by rw [orderOf_pow' _ (by decide : 2≠0),hx]; decide
  have hc (u : T) : ∃ w : G, orderOf w=4 ∧ w^2=u.val := by
    obtain ⟨g,hg⟩ := isConj_iff.mp u.property
    exact ⟨MulAut.conj g x,((MulAut.conj g).orderOf_eq _).trans hx,(map_pow (MulAut.conj g) x 2).symm.trans hg⟩
  let w (u : T) := if u.val=x^2 then x else (hc u).choose
  have hw (u : T) : orderOf (w u)=4 ∧ (w u)^2=u.val := by
    dsimp only [w]
    split_ifs with he
    · exact ⟨hx,he.symm⟩
    · exact (hc u).choose_spec
  let f (p : T × Bool) := if p.2 then w p.1 else (w p.1)⁻¹
  have hs (p : T × Bool) : (f p)^2=p.1.val := by
    dsimp only [f]
    split_ifs
    · exact (hw _).2
    · rw [inv_pow,(hw _).2]
      exact inv_eq_self_of_orderOf_eq_two ((orderOf_conjugate p.1.property).trans ht)
  have hi : Function.Injective f := by
    rintro ⟨u,i⟩ ⟨v,j⟩ he
    have huv : u=v := Subtype.ext ((hs (u,i)).symm.trans ((congrArg (·^2) he).trans (hs (v,j))))
    subst v
    cases i <;> cases j
    · rfl
    · exact (inverse_ne_of_order_four (hw u).1 he).elim
    · exact (inverse_ne_of_order_four (hw u).1 he.symm).elim
    · rfl
  refine ⟨Set.range f,?_,?_,?_⟩
  · rw [Set.ncard_range_of_injective hi,Nat.card_prod,show Nat.card Bool=2 by simp [Nat.card_eq_fintype_card],Nat.card_coe_set_eq,Nat.mul_comm]
  · rintro _ ⟨⟨u,i⟩,rfl⟩
    cases i
    · exact (orderOf_inv _).trans (hw u).1
    · exact (hw u).1
  · rintro _ ⟨⟨u,i⟩,rfl⟩ hy
    have hu : u.val=x^2 := (hs (u,i)).symm.trans hy
    cases i <;> simp [f,w,hu]

private theorem small_centralizer {n : ℕ} (h : n∣224) (h₇ : ¬ 7∣n) : n≤32 := by
  have hc : n.Coprime 7 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h₇).symm
  exact Nat.le_of_dvd (by decide) (hc.dvd_of_dvd_mul_right (show n∣32*7 from h))

private theorem coprime_centralizer_dvd {n : ℕ} (h : n∣6720) (h₅ : ¬5∣n) (h₇ : ¬7∣n) : n∣192 := by
  have h5 : n.Coprime 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr h₅).symm
  have h7 : n.Coprime 7 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h₇).symm
  exact h5.dvd_of_dvd_mul_right (h7.dvd_of_dvd_mul_right (show n∣(192*5)*7 from h))

/-- Two exceptional classes and the primary-element budget exclude an element
of order four. The remaining 105 places would consist of 35 involutions and
exactly two square roots above each. -/
theorem false_of_terminal_classes (hG : Nat.card G=6720)
    (hcap : ({g : G | orderOf g ∣ 64} : Set G).ncard≤256)
    (h₅ : ∀ t : G, orderOf t=2 → ¬ 5 ∣ Nat.card (centralizer ({t} : Set G)))
    (h₇ : ∀ x : G, orderOf x=4 → ¬ 7 ∣ Nat.card (centralizer ({x} : Set G)))
    {a b : G} (ha : orderOf a=2) (hb : orderOf b=2)
    (hca : Nat.card (centralizer ({a} : Set G))=56) (hcb : Nat.card (centralizer ({b} : Set G))=224)
    (hfus : ∀ t : G, orderOf t=2 → 7 ∣ Nat.card (centralizer ({t} : Set G)) → IsConj a t ∨ IsConj b t)
    {x : G} (hx : orderOf x=4) : False := by
  classical
  let U := {g : G | orderOf g ∣ 64}
  let E := insert (1 : G) (conjugatesOf a ∪ conjugatesOf b)
  let t := x^2
  let T := conjugatesOf t
  let c (y : G) := Nat.card (centralizer ({y} : Set G))
  have ht : orderOf t=2 := by dsimp only [t]; rw [orderOf_pow' _ (by decide : 2≠0),hx]; decide
  have hp (u : G) : c u*(conjugatesOf u).ncard=6720 := (class_product u).trans hG
  have hab : Disjoint (conjugatesOf a) (conjugatesOf b) := by
    apply Set.disjoint_left.mpr
    intro y hy hz
    have hc := card_centralizer_eq_of_isConj (hy.trans hz.symm)
    omega
  have heorder {y : G} (hy : y∈E) : orderOf y=1 ∨ orderOf y=2 := by
    rcases hy with rfl | h | h
    · exact Or.inl orderOf_one
    · exact Or.inr ((orderOf_conjugate h).trans ha)
    · exact Or.inr ((orderOf_conjugate h).trans hb)
  have hE : E.ncard=151 := by
    have hone : (1 : G)∉conjugatesOf a∪conjugatesOf b := by
      rintro (h | h)
      · have h₁ := (orderOf_conjugate h).trans ha; simp at h₁
      · have h₁ := (orderOf_conjugate h).trans hb; simp at h₁
    dsimp only [E]
    rw [Set.ncard_insert_of_notMem hone,Set.ncard_union_eq hab]
    have h₁ := hp a
    have h₂ := hp b
    change c a=56 at hca
    change c b=224 at hcb
    rw [hca] at h₁
    rw [hcb] at h₂
    omega
  have hEU : E⊆U := by
    intro y hy
    change orderOf y∣64
    rcases heorder hy with h | h <;> rw [h] <;> decide
  have hxdis : Disjoint E (conjugatesOf x) := by
    apply Set.disjoint_left.mpr
    intro y he h
    have hh := (orderOf_conjugate h).trans hx
    rcases heorder he with h | h <;> omega
  have hxU : conjugatesOf x⊆U := by
    intro y hy
    change orderOf y∣64
    rw [(orderOf_conjugate hy).trans hx]
    decide
  have hbound := Set.ncard_le_ncard (Set.union_subset hEU hxU)
  rw [Set.ncard_union_eq hxdis,hE] at hbound
  change U.ncard≤256 at hcap
  have hxlb : 32<c x := by
    by_contra! hl
    have hs := Nat.mul_le_mul hl (by omega : (conjugatesOf x).ncard≤105)
    have ht := hp x
    omega
  have hsub : centralizer ({x} : Set G) ≤ centralizer ({t} : Set G) := by
    intro y hy
    exact mem_centralizer_singleton_iff.mpr ((show Commute y x from mem_centralizer_singleton_iff.mp hy).pow_right 2)
  have hd : c x ∣ c t := card_dvd_of_le hsub
  have hnot (h : IsConj a t ∨ IsConj b t) : False := by
    have hh : c t∣224 := by
      rcases h with h | h
      · have he := card_centralizer_eq_of_isConj h
        change c a=c t at he
        rw [← he,show c a=56 from hca]
        decide
      · have he := card_centralizer_eq_of_isConj h
        change c b=c t at he
        rw [← he,show c b=224 from hcb]
    exact (Nat.not_le_of_gt hxlb) (small_centralizer (hd.trans hh) (h₇ _ hx))
  have hct : c t∣192 :=
    coprime_centralizer_dvd (hG ▸ (centralizer ({t} : Set G)).card_subgroup_dvd_card)
      (h₅ t ht) (fun h => hnot (hfus t ht h))
  have hTlow : 35≤T.ncard := by
    have hh : c t≤192 := Nat.le_of_dvd (by decide) hct
    by_contra! h
    have hprod := Nat.mul_le_mul hh (by omega : T.ncard≤34)
    have he : c t*T.ncard=6720 := hp t
    omega
  have htorder {y : G} (hy : y∈T) : orderOf y=2 := (orderOf_conjugate hy).trans ht
  have hET : Disjoint E T := by
    apply Set.disjoint_left.mpr
    intro y he hy
    rcases he with rfl | h | h
    · have hh := htorder hy; simp at hh
    · exact hnot (Or.inl (h.trans hy.symm))
    · exact hnot (Or.inr (h.trans hy.symm))
  obtain ⟨R,hR,hRo,hRt⟩ := two_roots_per_conjugate hx
  change R.ncard=2*T.ncard at hR
  have hD : Disjoint (E∪T) R := by
    apply Set.disjoint_left.mpr
    rintro y (he | ht) hr
    · have hh := hRo y hr
      rcases heorder he with h | h <;> omega
    · have h := htorder ht
      have hh := hRo y hr
      omega
  have hU : (E∪T)∪R⊆U := by
    rintro y ((he | ht) | hr)
    · exact hEU he
    · change orderOf y∣64; rw [htorder ht]; decide
    · change orderOf y∣64; rw [hRo y hr]; decide
  have hnum : ((E∪T)∪R).ncard=151+3*T.ncard := by
    rw [Set.ncard_union_eq hD,Set.ncard_union_eq hET,hE,hR]
    omega
  have hle := Set.ncard_le_ncard hU
  have hEq : (E∪T)∪R=U := Set.eq_of_subset_of_ncard_le hU (by omega)
  have hT : T.ncard=35 := by omega
  have htcard : c t=192 := by
    have he : c t*T.ncard=6720 := hp t
    rw [hT] at he
    omega
  have hro {y : G} (hy : orderOf y=4) : y∈R := by
    have he : y∈U := by change orderOf y∣64; rw [hy]; decide
    rw [← hEq] at he
    rcases he with (h | h) | h
    · rcases heorder h with h | h <;> omega
    · have hh := htorder h; omega
    · exact h
  have hroots (y : G) (hy : y^2=x^2) : y=x ∨ y=x⁻¹ := by
    apply hRt y _ hy
    apply hro
    have ho : orderOf (y^2)=2 := hy ▸ ht
    rw [orderOf_pow' _ (by decide : 2≠0)] at ho
    have hh : (y^2)^2=1 := by rw [hy,← pow_mul]; exact (show x^4=1 from hx ▸ pow_orderOf_eq_one x)
    have hd : orderOf y∣4 := orderOf_dvd_of_pow_eq_one ((pow_mul y 2 2).trans hh)
    have he : orderOf y=1 ∨ orderOf y=2 ∨ orderOf y=4 := by
      have hv := Nat.le_of_dvd (by decide : 0<4) hd
      have hp := orderOf_pos y
      interval_cases orderOf y <;> simp_all
    rcases he with h | h | h
    · simp [h] at ho
    · simp [h] at ho
    · exact h
  have horders (y : G) (hy : orderOf y∣64) : orderOf y=1 ∨ orderOf y=2 ∨ orderOf y=4 := by
    have he : y∈U := hy
    rw [← hEq] at he
    rcases he with (h | h) | h
    · exact (heorder h).elim Or.inl (Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inl (htorder h))
    · exact Or.inr (Or.inr (hRo _ h))
  apply false_of_two_roots_and_centralizer hx hroots horders
  have hxr := Set.ncard_le_ncard (show conjugatesOf x⊆R from fun _ hy => hro ((orderOf_conjugate hy).trans hx))
  rw [hR,hT] at hxr
  have he := hp x
  have hc : 96≤c x := by
    by_contra! hn
    have hh := Nat.mul_le_mul (by omega : c x≤95) hxr
    omega
  rw [htcard] at hd
  obtain ⟨n,hn⟩ := hd
  have hpos : 0<n := by by_contra! hz; rw [show n=0 by omega,Nat.mul_zero] at hn; omega
  have hle : n≤2 := by
    by_contra! hh
    have h := Nat.mul_le_mul hc (by omega : 3≤n)
    omega
  change c x=96 ∨ c x=192
  interval_cases n <;> omega

end Erdos1160.Order6720

/--
info: 'Erdos1160.Order6720.false_of_terminal_classes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order6720.false_of_terminal_classes
