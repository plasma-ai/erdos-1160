module

public import Erdos1160.Order2520GraphMoverCount
public import Erdos1160.OrderTwentyOneTable

/-!
# Two 35-point actions of the nonabelian group of order 21
-/

@[expose] public section

open Equiv MulAction Subgroup Finset
open scoped Sym2

namespace Erdos1160.Order2520

/-- Label a vertex by column modulo seven and row modulo five. In the second model
the complement cycles the last three rows. -/
def normalizerRow (i : Fin 2) (a : Fin 21) (x : Fin 35) : Fin 35 :=
  let b := x.val / 7
  let k := a.val / 7
  let v := if i = 0 ∨ b < 2 then b else 2 + (b - 2 + k) % 3
  ⟨7 * v + (a.val % 7 + 2 ^ k * (x.val % 7)) % 7, by
    have h := Nat.mod_lt (a.val % 7 + 2 ^ k * (x.val % 7)) (by decide : 0 < 7)
    have hb : b < 5 := by have := x.isLt; dsimp [b]; omega
    dsimp [v]
    split <;> omega⟩

def inverseLabel (a : Fin 21) : Fin 21 :=
  let b := (3 - a.val / 7) % 3
  ⟨7 * b + (7 - (2 ^ b * (a.val % 7)) % 7) % 7, by
    have h := Nat.mod_lt (7 - (2 ^ b * (a.val % 7)) % 7) (by decide : 0 < 7)
    have hb : b < 3 := Nat.mod_lt _ (by decide)
    omega⟩

theorem row_inverse : ∀ i a x, normalizerRow i (inverseLabel a) (normalizerRow i a x) = x := by
  decide +kernel

theorem inverse_row : ∀ i a x, normalizerRow i a (normalizerRow i (inverseLabel a) x) = x := by
  decide +kernel

def rowPerm (i : Fin 2) (a : Fin 21) : Perm (Fin 35) :=
  ⟨normalizerRow i a, normalizerRow i (inverseLabel a), row_inverse i a, inverse_row i a⟩

private theorem row_mul : ∀ i a b x,
    normalizerRow i (orderTwentyOneMul 2 a b) x = normalizerRow i a (normalizerRow i b x) := by
  decide +kernel

theorem row_zero : ∀ i x, normalizerRow i 0 x = x := by decide +kernel

def normalizerModel (i : Fin 2) : Subgroup (Perm (Fin 35)) where
  carrier := Set.range (rowPerm i)
  one_mem' := ⟨0, Equiv.ext (row_zero i)⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨orderTwentyOneMul 2 a b, Equiv.ext (row_mul i a b)⟩
  inv_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨inverseLabel a, Equiv.ext fun _ => rfl⟩

theorem row_coordinates : ∀ i a b, normalizerRow i a 0 = normalizerRow i b 0 →
    normalizerRow i a 1 = normalizerRow i b 1 → a = b := by decide +kernel

def namedRow (i : Fin 2) (a : Fin 21) : normalizerModel i := ⟨rowPerm i a,a,rfl⟩

noncomputable def modelLabel (i : Fin 2) : Fin 21 ≃ normalizerModel i :=
  Equiv.ofBijective (namedRow i) ⟨fun a b h => row_coordinates i a b
    (congrArg (fun g : normalizerModel i => g.val 0) h)
    (congrArg (fun g : normalizerModel i => g.val 1) h),
    by rintro ⟨g,a,ha⟩; exact ⟨a, Subtype.ext ha⟩⟩

def complementModel (i : Fin 2) := zpowers (namedRow i 7)

theorem complementModel_pgroup (i : Fin 2) : IsPGroup 3 (complementModel i) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply IsPGroup.of_card_dvd_pow (n := 1)
  rw [pow_one, complementModel, Nat.card_zpowers]
  apply orderOf_dvd_of_pow_eq_one
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change (rowPerm i 7 ^ 3) x = x
  exact (by decide +kernel : ∀ i x, (rowPerm i 7 ^ 3) x = x) i x

private def pairFixed (i : Fin 2) (x y : Fin 35) (a : Fin 21) : Prop :=
  (normalizerRow i a x = x ∧ normalizerRow i a y = y) ∨
    (normalizerRow i a x = y ∧ normalizerRow i a y = x)

private instance (i x y a) : Decidable (pairFixed i x y a) := by unfold pairFixed; infer_instance

private def fixedPairLabels (i : Fin 2) : Finset (Fin 35 × Fin 35) :=
  univ.filter fun p => p.1 < p.2 ∧ pairFixed i p.1 p.2 7

private theorem fixedPairLabels_card : ∀ i, (fixedPairLabels i).card ≤ 10 := by decide +kernel

theorem complementModel_fixed_pairs (i : Fin 2) :
    Nat.card (fixedPoints (complementModel i) (Pairs (Fin 35))) ≤ 10 := by
  classical
  let T := fixedPairLabels i
  let f (p : T) : Sym2 (Fin 35) := s(p.val.1,p.val.2)
  have hs (z : Sym2 (Fin 35)) (hz : ¬ z.IsDiag) (hv : z.map (normalizerRow i 7) = z) :
      z ∈ Set.range f := by
    induction z using Sym2.inductionOn with
    | _ x y =>
      have hne : x ≠ y := fun he => hz (Sym2.mk_isDiag_iff.mpr he)
      have he : pairFixed i x y 7 := Sym2.eq_iff.mp hv
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact ⟨⟨(x, y), mem_filter.mpr ⟨mem_univ _, hl, he⟩⟩, rfl⟩
      · have he' : pairFixed i y x 7 := he.elim (fun s => Or.inl s.symm) (fun s => Or.inr s.symm)
        exact ⟨⟨(y, x), mem_filter.mpr ⟨mem_univ _, hl, he'⟩⟩, Sym2.eq_swap⟩
  have hsub : Set.range (fun z : fixedPoints (complementModel i) (Pairs (Fin 35)) => z.val.val) ⊆ Set.range f := by
    rintro _ ⟨⟨⟨z, hz⟩, hfix⟩, rfl⟩
    let a : complementModel i := ⟨namedRow i 7, mem_zpowers _⟩
    have h : z.map (normalizerRow i 7) = z := congrArg Subtype.val ((mem_fixedPoints.mp hfix) a)
    exact hs z hz h
  let j (z : fixedPoints (complementModel i) (Pairs (Fin 35))) : T := (hsub ⟨z,rfl⟩).choose
  have hj (z) : f (j z) = z.val.val := (hsub ⟨z,rfl⟩).choose_spec
  have hi : Function.Injective j := fun a b he => Subtype.ext (Subtype.ext ((hj a).symm.trans ((congrArg f he).trans (hj b))))
  have hT : Nat.card T = (fixedPairLabels i).card := by simp [T, Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective _ hi).trans (hT.le.trans (fixedPairLabels_card i))

private theorem shift_seven_pow : ∀ i (x : Fin 35), (rowPerm i 1 ^ 7) x = x := by
  decide +kernel

private theorem shift_moves : ∀ i x, normalizerRow i 1 x ≠ x ∧
    normalizerRow i 1 (normalizerRow i 1 x) ≠ x := by decide +kernel

theorem normalizerModel_pair_orbits (i : Fin 2) (o : orbitRel.Quotient (normalizerModel i) (Pairs (Fin 35))) :
    Nat.card o.orbit = 7 ∨ Nat.card o.orbit = 21 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let p := namedRow i 1
  let P := zpowers p
  have hp : p^7 = 1 := by
    apply Subtype.ext
    apply Equiv.ext
    exact shift_seven_pow i
  have hP : IsPGroup 7 P := IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [pow_one, Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one hp)
  have hmove (b : Pairs (Fin 35)) : p • b ≠ b := by
    rintro he
    have hh := congrArg Subtype.val he
    obtain ⟨w,hw⟩ := b
    change w.map (normalizerRow i 1) = w at hh
    induction w using Sym2.inductionOn with
    | _ x y =>
      rcases Sym2.eq_iff.mp hh with h | h
      · exact (shift_moves i x).1 h.1
      · exact (shift_moves i x).2 ((congrArg (normalizerRow i 1) h.1).trans h.2)
  have : IsEmpty (fixedPoints P o.orbit) := ⟨fun y => by
    have hh := (mem_fixedPoints.mp y.property) (⟨p, mem_zpowers p⟩ : P)
    exact hmove y.val.val (congrArg Subtype.val hh)⟩
  have hm := hP.card_modEq_card_fixedPoints o.orbit
  rw [Nat.card_of_isEmpty (α := fixedPoints P o.orbit)] at hm
  have h7 := Nat.modEq_zero_iff_dvd.mp hm
  have hN : Nat.card (normalizerModel i) = 21 := (Nat.card_congr (modelLabel i)).symm.trans (Nat.card_fin 21)
  have hd : Nat.card o.orbit ∣ 21 := by
    induction o using Quotient.inductionOn' with
    | _ x =>
      have he := Nat.card_congr (orbitProdStabilizerEquivGroup (normalizerModel i) x)
      rw [Nat.card_prod,hN] at he
      exact ⟨_,he.symm⟩
  have test : ∀ k ∈ (21 : ℕ).divisors, 7 ∣ k → k = 7 ∨ k = 21 := by decide +kernel
  exact test _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) h7

end Erdos1160.Order2520
