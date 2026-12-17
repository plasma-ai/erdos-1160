module

public import Erdos1160.Order8100LineActions
public import Erdos1160.Order2268CosetTemplate
import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

open MulAction Subgroup Equiv Finset
namespace Erdos1160.SeedThirteen.Order8100

abbrev CosetData (A : Type*) [Group A] :=
  A ⊕ (Fin 2 → {H : Subgroup A // Nat.card H = 9})

namespace CosetData

variable {A : Type*} [Group A]

def rows : CosetData A → ℕ
  | .inl _ => 1
  | .inr _ => 2

def subgroup : (d : CosetData A) → Fin d.rows → Subgroup A
  | .inl a, _ => zpowers a
  | .inr H, i => (H i).val

abbrev Space (d : CosetData A) :=
  Σ i : Fin d.rows, A ⧸ d.subgroup i

private theorem equivFromOrbits {Y : Type*} [MulAction A Y] {d : CosetData A}
    (f : Fin d.rows ≃ orbitRel.Quotient A Y)
    (h : ∀ i, d.subgroup i = stabilizer A (f i).out) :
    ∃ e : (Σ i : Fin d.rows, A ⧸ d.subgroup i) ≃ Y, ∀ (a : A) x, e (a • x) = a • e x := by
  let eqv (H K : Subgroup A) (hk : H = K) : (A ⧸ H) ≃ (A ⧸ K) := hk ▸ Equiv.refl _
  have commute (H K : Subgroup A) (hk : H = K) (a : A) (q : A ⧸ H) :
      eqv H K hk (a • q) = a • eqv H K hk q := by subst K; rfl
  let e := (Equiv.sigmaCongr f (fun i => eqv _ _ (h i))).trans
    (selfEquivSigmaOrbitsQuotientStabilizer A Y).symm
  refine ⟨e, fun a ⟨i, q⟩ => ?_⟩
  change ofQuotientStabilizer A (f i).out (eqv _ _ (h i) (a • q)) =
    a • ofQuotientStabilizer A (f i).out (eqv _ _ (h i) q)
  rw [commute, ofQuotientStabilizer_smul]

def degree : CosetData A → ℕ
  | .inl _ => 27
  | .inr _ => 18

theorem coset_cover {Y : Type*} [Finite Y] [Finite A] [MulAction A Y]
    (hd : Nat.card Y = 18 ∨ Nat.card Y = 27)
    (hO : ∀ y : Y, (Nat.card Y = 18 ∧ Nat.card (orbit A y) = 9 ∧ Nat.card (stabilizer A y) = 9) ∨
      (Nat.card Y = 27 ∧ Nat.card (orbit A y) = 27 ∧ Nat.card (stabilizer A y) = 3)) :
    Nat.card (orbitRel.Quotient A Y) < Nat.card Y % 5 ∧
      ∃ (d : CosetData A) (e : d.Space ≃ Y), Nat.card Y = d.degree ∧ ∀ (a : A) x, e (a • x) = a • e x := by
  classical
  let Ω := orbitRel.Quotient A Y
  let _ : Fintype Ω := Fintype.ofFinite _
  let n (ω : Ω) := Nat.card (orbit A ω.out)
  have hs : ∑ ω, n ω = Nat.card Y := by
    rw [Nat.card_congr (selfEquivSigmaOrbits A Y), Nat.card_sigma]
  rcases hd with h18 | h27
  · have hn (v : Ω) : n v = 9 ∧ Nat.card (stabilizer A v.out) = 9 :=
      ((hO v.out).resolve_right (fun hh => by omega)).2
    simp only [funext (fun v => (hn v).1), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card, h18] at hs
    have hcard : Nat.card Ω = 2 := by omega
    let f := (finCongr hcard.symm).trans (Finite.equivFin Ω).symm
    let d : CosetData A := .inr (fun i => ⟨stabilizer A (f i).out, (hn (f i)).2⟩)
    obtain ⟨e,he⟩ := equivFromOrbits (d := d) f (fun _ => rfl)
    exact ⟨by change Nat.card Ω < _; rw [hcard,h18]; decide, d,e,h18,he⟩
  · have hn (v : Ω) : n v = 27 ∧ Nat.card (stabilizer A v.out) = 3 :=
      ((hO v.out).resolve_left (fun hh => by omega)).2
    simp only [funext (fun v => (hn v).1), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card, h27] at hs
    have hcard : Nat.card Ω = 1 := by omega
    let f := (finCongr hcard.symm).trans (Finite.equivFin Ω).symm
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨a,ha⟩ := (stabilizer A (f 0).out).isCyclic_iff_exists_zpowers_eq_top.mp
      (isCyclic_of_prime_card (hn (f 0)).2)
    let d : CosetData A := .inl a
    obtain ⟨e,he⟩ := equivFromOrbits (d := d) f (fun i => by
      change zpowers a = stabilizer A (f (i : Fin 1)).out
      exact (Subsingleton.elim (α := Fin 1) i 0) ▸ ha)
    exact ⟨by change Nat.card Ω < _; rw [hcard,h27]; decide, d,e,h27,he⟩

abbrev Mover (d : CosetData A) :=
  {z : Perm d.Space // orderOf z = 5 ∧ Nat.card d.Space = d.degree}

theorem exists_model {G A : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group A] [Finite A]
    (hG : Nat.card G = 8100) (T : Sylow 3 G) (m : A ≃* T) :
    ∃ (d : CosetData A) (t : d.Mover),
      Nonempty (G ≃* ↥((toPermHom A d.Space).range ⊔ zpowers t.val)) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨L,hL,hd⟩ := exists_large_line_orbit G hG
  let := lineAction m L
  obtain ⟨hgap,d,e,hd',he⟩ := coset_cover (A := A) hd (fun x => orbit_sizes m hG x hd)
  obtain ⟨v,hv,hgen⟩ := line_generator m hG hL hgap
  let f := e.symm.permCongrHom.toMonoidHom.comp (toPermHom G (Lines L))
  have hf (g : G) (x : d.Space) : e (f g x) = g • e x := e.apply_symm_apply _
  have hma (a : A) (x : d.Space) : f (m a : G) x = a • x :=
    e.injective ((hf _ _).trans (he _ _).symm)
  have hfi : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker).resolve_right (fun ht => by
      have hlarge : 1 < Nat.card (Lines L) := by rcases hd with h | h <;> omega
      let : Nontrivial (Lines L) := Finite.one_lt_card_iff_nontrivial.mp hlarge
      obtain ⟨x,y,hne⟩ := exists_pair_ne (Lines L)
      obtain ⟨g,hg⟩ := exists_smul_eq G x y
      have hh := congrArg (fun p : Perm d.Space => e (p (e.symm x)))
        (MonoidHom.mem_ker.mp (show g ∈ f.ker from ht ▸ mem_top g))
      rw [hf] at hh
      simp only [e.apply_symm_apply, Perm.one_apply] at hh
      exact hne (hh.symm.trans hg)))
  have hmap : T.toSubgroup.map f = (toPermHom A d.Space).range := by
    ext p
    constructor
    · rintro ⟨g,hg,rfl⟩
      refine ⟨m.symm ⟨g,hg⟩, Equiv.ext fun x => ?_⟩
      have hh := hma (m.symm ⟨g,hg⟩) x
      rw [m.apply_symm_apply] at hh
      exact hh.symm
    · rintro ⟨a,rfl⟩
      exact ⟨m a, (m a).property, Equiv.ext (hma a)⟩
  have hr : f.range = (toPermHom A d.Space).range ⊔ zpowers (f v) := by
    rw [← Subgroup.map_top, ← hgen, Subgroup.map_sup, hmap, MonoidHom.map_zpowers]
  exact ⟨d, ⟨f v, (orderOf_injective f hfi v).trans hv, (Nat.card_congr e).trans hd'⟩,
    ⟨(MonoidHom.ofInjective hfi).trans (MulEquiv.subgroupCongr hr)⟩⟩

end CosetData
end Erdos1160.SeedThirteen.Order8100
