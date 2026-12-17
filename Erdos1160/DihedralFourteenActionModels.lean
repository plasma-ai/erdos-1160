module

public import Erdos1160.Order2268CosetTemplate
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow

/-!
# Degree-28 permutation models of the dihedral group of order fourteen

A transitive action is determined by its orbit size. The stabilizers of orders
two and seven are Sylow subgroups, so each order gives one conjugacy class.
-/

@[expose] public section

open Equiv Subgroup MulAction Finset

namespace Erdos1160.DihedralFourteenModels

local notation "D" => DihedralGroup 7

private theorem card_D : Nat.card D = 14 := by rw [Nat.card_eq_fintype_card, DihedralGroup.card]

private def K : Fin 4 → Subgroup D := ![⊤, zpowers (.r 1), zpowers (.sr 0), ⊥]
private def width : Fin 4 → ℕ := ![1, 2, 7, 14]

private theorem coset_card (i : Fin 4) : Nat.card (D ⧸ K i) = width i := by
  rw [← (K i).index_eq_card]
  have h := (K i).card_mul_index
  rw [card_D] at h
  fin_cases i
  · exact Subgroup.index_top
  · change Nat.card (zpowers (DihedralGroup.r (1 : ZMod 7))) * (K 1).index = 14 at h
    rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one] at h
    change (K 1).index = 2
    omega
  · change Nat.card (zpowers (DihedralGroup.sr (0 : ZMod 7))) * (K 2).index = 14 at h
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr] at h
    change (K 2).index = 7
    omega
  · change (⊥ : Subgroup D).index = 14
    rw [Subgroup.index_bot, card_D]

private theorem conjugate_prime_subgroups {p : ℕ} [Fact p.Prime] (H L : Subgroup D)
    (hh : Nat.card H = p ^ (Nat.card D).factorization p)
    (hl : Nat.card L = p ^ (Nat.card D).factorization p) :
    ∃ g : D, H.map (MulAut.conj g).toMonoidHom = L := by
  let P := Sylow.ofCard H hh
  let Q := Sylow.ofCard L hl
  obtain ⟨g, hg⟩ := exists_smul_eq D P Q
  exact ⟨g, congrArg (fun S : Sylow p D => S.toSubgroup) hg⟩

private theorem conjugate_stabilizer (H : Subgroup D) :
    ∃ (i : Fin 4) (g : D), H.map (MulAut.conj g).toMonoidHom = K i := by
  have hd := H.card_subgroup_dvd_card
  rw [card_D] at hd
  have hd' : ∀ k ∈ (14 : ℕ).divisors, k = 1 ∨ k = 2 ∨ k = 7 ∨ k = 14 := by decide
  rcases hd' _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h
  · have he := H.eq_bot_of_card_eq h
    refine ⟨3, 1, ?_⟩
    change H.map _ = ⊥
    rw [he, Subgroup.map_bot]
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine ⟨2, conjugate_prime_subgroups (p := 2) H (K 2) (by rw [h, card_D]; decide +kernel) ?_⟩
    change Nat.card (zpowers (DihedralGroup.sr (0 : ZMod 7))) = _
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr, card_D]
    decide +kernel
  · let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    refine ⟨1, conjugate_prime_subgroups (p := 7) H (K 1) (by rw [h, card_D]; decide +kernel) ?_⟩
    change Nat.card (zpowers (DihedralGroup.r (1 : ZMod 7))) = _
    rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one, card_D]
    decide +kernel
  · have he : H = ⊤ := (Subgroup.card_eq_iff_eq_top H).mp (h.trans card_D.symm)
    refine ⟨0, 1, ?_⟩
    change H.map _ = ⊤
    rw [he, Subgroup.map_top_of_surjective _ (MulAut.conj (1 : D)).surjective]

abbrev Shape := {v : Fin 29 × Fin 15 × Fin 5 × Fin 3 //
  v.1.val + 2 * v.2.1.val + 7 * v.2.2.1.val + 14 * v.2.2.2.val = 28}

private def counts (p : Shape) : Fin 4 → ℕ :=
  ![p.val.1.val, p.val.2.1.val, p.val.2.2.1.val, p.val.2.2.2.val]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem card_shapes : Nat.card Shape = 53 := by rw [Nat.card_eq_fintype_card]; decide +kernel

private abbrev Rows (n : Fin 4 → ℕ) := Σ i : Fin 4, Fin (n i)
private abbrev Space (n : Fin 4 → ℕ) := Σ j : Rows n, D ⧸ K j.1

private theorem space_card (n : Fin 4 → ℕ) :
    Nat.card (Space n) = n 0 + 2 * n 1 + 7 * n 2 + 14 * n 3 := by
  classical
  rw [Nat.card_sigma, Fintype.sum_sigma]
  simp only [coset_card, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp [width, Fin.sum_univ_succ]
  ring

private noncomputable def labels (p : Shape) : Space (counts p) ≃ Fin 28 :=
  (Finite.equivFin _).trans (finCongr ((space_card _).trans p.property))

/-- The image of the canonical coset action of the four prescribed orbit sizes. -/
@[no_expose] noncomputable def model (p : Shape) : Subgroup (Perm (Fin 28)) := by
  exact ((labels p).permCongrHom.toMonoidHom.comp (toPermHom D (Space (counts p)))).range

private theorem coset_equiv {X : Type} [MulAction D X] (n : Fin 4 → ℕ)
    (e : Rows n ≃ orbitRel.Quotient D X) (b : orbitRel.Quotient D X → X)
    (hb : Function.LeftInverse Quotient.mk'' b) (hs : ∀ j, K j.1 = stabilizer D (b (e j))) :
    ∃ f : Space n ≃ X, ∀ (g : D) x, f (g • x) = g • f x := by
  let q (H L : Subgroup D) (h : H = L) : (D ⧸ H) ≃ (D ⧸ L) := h ▸ Equiv.refl _
  have commute (H L : Subgroup D) (h : H = L) (g : D) (x : D ⧸ H) :
      q H L h (g • x) = g • q H L h x := by subst L; rfl
  let f := (Equiv.sigmaCongr e (fun j => q _ _ (hs j))).trans
    (selfEquivSigmaOrbitsQuotientStabilizer' D X hb).symm
  refine ⟨f, fun g ⟨j, x⟩ => ?_⟩
  change ofQuotientStabilizer D (b (e j)) (q _ _ (hs j) (g • x)) =
    g • ofQuotientStabilizer D (b (e j)) (q _ _ (hs j) x)
  rw [commute, ofQuotientStabilizer_smul]

/-- Conjugation places the image of any action on 28 points in one of 53
marked models. -/
theorem exists_model (f : D →* Perm (Fin 28)) :
    ∃ (p : Shape) (e : Perm (Fin 28)), f.range.map e.permCongrHom.toMonoidHom = model p := by
  classical
  let X := Fin 28
  let : MulAction D X := MulAction.compHom X f
  let Ω := orbitRel.Quotient D X
  choose tag shift htag using fun o : Ω => conjugate_stabilizer (stabilizer D o.out)
  let b (o : Ω) := shift o • o.out
  have hb : Function.LeftInverse Quotient.mk'' b := by
    intro o
    exact orbitRel.Quotient.quotient_smul_eq.trans (Quotient.out_eq' o)
  have hs (o : Ω) : stabilizer D (b o) = K (tag o) :=
    (stabilizer_smul_eq_stabilizer_map_conj (shift o) o.out).trans (htag o)
  let n (i : Fin 4) := Nat.card {o : Ω // tag o = i}
  let e : Rows n ≃ Ω := (Equiv.sigmaCongrRight (fun i : Fin 4 =>
    (Finite.equivFin {o : Ω // tag o = i}).symm)).trans (Equiv.sigmaFiberEquiv tag)
  have he (j : Rows n) : tag (e j) = j.1 :=
    ((Finite.equivFin {o : Ω // tag o = j.1}).symm j.2).property
  obtain ⟨u, hu⟩ := coset_equiv n e b hb (fun j => by rw [hs, he])
  have ht := (space_card n).symm.trans ((Nat.card_congr u).trans (Nat.card_fin 28))
  let p : Shape := ⟨(⟨n 0, by omega⟩, ⟨n 1, by omega⟩, ⟨n 2, by omega⟩, ⟨n 3, by omega⟩), ht⟩
  have hn : counts p = n := by funext i; fin_cases i <;> rfl
  have hex : ∃ v : Space (counts p) ≃ X, ∀ (g : D) y, v (g • y) = g • v y := by
    rw [hn]
    exact ⟨u, hu⟩
  obtain ⟨v, hv⟩ := hex
  let a := v.symm.trans (labels p)
  have hconj (g : D) : a.permCongrHom (f g) =
      (labels p).permCongrHom (toPermHom D (Space (counts p)) g) := by
    apply Equiv.ext
    intro x
    obtain ⟨y,rfl⟩ := (labels p).surjective x
    change labels p (v.symm (f g (v ((labels p).symm (labels p y))))) =
      labels p (g • ((labels p).symm (labels p y)))
    rw [(labels p).symm_apply_apply]
    change labels p (v.symm (g • v y)) = labels p (g • y)
    rw [← hv, v.symm_apply_apply]
  refine ⟨p, a, ?_⟩
  ext z
  constructor
  · rintro ⟨_, ⟨g,rfl⟩, rfl⟩
    exact ⟨g, (hconj g).symm⟩
  · rintro ⟨g,rfl⟩
    exact ⟨f g, ⟨g,rfl⟩, hconj g⟩

end Erdos1160.DihedralFourteenModels
