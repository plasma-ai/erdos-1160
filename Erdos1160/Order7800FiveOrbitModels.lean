module

public import Erdos1160.Order7800PermutationDegree
public import Erdos1160.PrimeSubgroupGeneratorBudget
public import Mathlib.Data.Sym.NatCard
public import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Data.Finsupp.Multiset
import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

open MulAction Subgroup Equiv Finset

namespace Erdos1160.SeedThirteen.Order7800

abbrev Line (A : Type*) [Group A] := {H : Subgroup A // Nat.card H = 5}
abbrev Tag (A : Type*) [Group A] := Option (Option (Line A))
abbrev Profile (A : Type*) [Group A] := Option (Sym (Option (Line A)) 5)

variable {A : Type*} [Group A] [Finite A]

def subgroup : Tag A → Subgroup A
  | none => ⊥
  | some none => ⊤
  | some (some l) => l.val

private noncomputable def subgroupEquiv (hA : Nat.card A = 25) : Tag A ≃ Subgroup A := by
  classical
  refine Equiv.ofBijective subgroup ⟨?_,?_⟩
  · intro u v h
    rcases u with _ | ⟨_ | u⟩ <;> rcases v with _ | ⟨_ | v⟩
    all_goals try rfl
    all_goals try
      have hh := congrArg (fun H : Subgroup A => Nat.card H) h
      change Nat.card _ = Nat.card _ at hh
      simp only [subgroup, card_bot, card_top, hA] at hh
      try rw [u.property] at hh
      try rw [v.property] at hh
      omega
    exact congrArg (fun t : Line A => some (some t)) (Subtype.ext h)
  · intro H
    have hd : Nat.card H ∣ 25 := hA ▸ H.card_subgroup_dvd_card
    have hh := (by decide +kernel : ∀ i ∈ (25 : ℕ).divisors, i = 1 ∨ i = 5 ∨ i = 25) _
      (Nat.mem_divisors.mpr ⟨hd,by decide⟩)
    rcases hh with hh | hh | hh
    · exact ⟨none,(Subgroup.card_eq_one.mp hh).symm⟩
    · exact ⟨some (some ⟨H,hh⟩),rfl⟩
    · exact ⟨some none,(eq_top_of_card_eq H (hh.trans hA.symm)).symm⟩

noncomputable def multiplicity (d : Profile A) : Tag A → ℕ := by
  classical
  exact fun j => match d, j with
    | none, none => 1
    | none, some none => 1
    | none, some (some _) => 0
    | some _, none => 0
    | some m, some none => 26 - 5 * (5 - m.toMultiset.count none)
    | some m, some (some l) => m.toMultiset.count (some l)

abbrev Space (d : Profile A) :=
  Σ j : (Σ i : Tag A, Fin (multiplicity d i)), A ⧸ subgroup j.1

omit [Finite A] in
private theorem exists_profile (w : Tag A → ℕ) [Fintype (Line A)]
    (hw : 25 * w none + w (some none) + 5 * ∑ l : Line A, w (some (some l)) = 26) :
    ∃ d : Profile A, ∀ i, multiplicity d i = w i := by
  classical
  let s := ∑ l : Line A, w (some (some l))
  change 25 * w none + w (some none) + 5 * s = 26 at hw
  by_cases h : w none = 0
  · let v : Option (Line A) → ℕ := Option.elim' (5 - s) (fun l => w (some (some l)))
    have hv : ∑ i, v i = 5 := by rw [Fintype.sum_option]; change 5 - s + s = 5; omega
    let m := (Sym.equivNatSumOfFintype (Option (Line A)) 5).symm ⟨v,hv⟩
    have hm (i) : m.toMultiset.count i = v i := by
      rw [← Sym.coe_equivNatSumOfFintype_apply_apply]
      exact congrArg (fun f : {f : Option (Line A) → ℕ // ∑ i, f i = 5} => f.val i)
        ((Sym.equivNatSumOfFintype (Option (Line A)) 5).apply_symm_apply ⟨v,hv⟩)
    refine ⟨some m, ?_⟩
    rintro (_ | ⟨_ | l⟩)
    · exact h.symm
    · change 26 - 5 * (5 - m.toMultiset.count none) = _
      rw [hm]
      change 26 - 5 * (5 - (5 - s)) = _
      omega
    · exact hm (some l)
  · have hs : s = 0 := by omega
    refine ⟨none, ?_⟩
    rintro (_ | ⟨_ | l⟩)
    · change 1 = _; omega
    · change 1 = _; omega
    · have hle : w (some (some l)) ≤ s := Finset.single_le_sum (f := fun l : Line A => w (some (some l)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      change 0 = _
      omega

theorem equivariant_profile {X : Type*} [MulAction A X] [Finite X] (hA : Nat.card A = 25)
    (hX : Nat.card X = 26) :
    ∃ (d : Profile A) (e : Space d ≃ X), ∀ (a : A) x, e (a • x) = a • e x := by
  classical
  let : Finite (Subgroup A) := Finite.of_injective (fun H : Subgroup A => (H : Set A)) SetLike.coe_injective
  let := Fintype.ofFinite (Line A)
  let Ω := orbitRel.Quotient A X
  let := Fintype.ofFinite Ω
  let κ (o : Ω) := (subgroupEquiv hA).symm (stabilizer A o.out)
  have hs (o : Ω) : subgroup (κ o) = stabilizer A o.out := (subgroupEquiv hA).apply_symm_apply _
  let F (j : Tag A) := {o : Ω // κ o = j}
  let w (j : Tag A) := Nat.card (F j)
  have hsum := Nat.card_congr (selfEquivSigmaOrbitsQuotientStabilizer A X)
  rw [hX,Nat.card_sigma] at hsum
  simp_rw [← Subgroup.index_eq_card] at hsum
  let ef := Equiv.sigmaFiberEquiv κ
  rw [← ef.sum_comp (fun o : Ω => (stabilizer A o.out).index), Fintype.sum_sigma] at hsum
  have hv (j : Tag A) : (∑ v : F j, (stabilizer A v.val.out).index) = w j * (subgroup j).index := by
    calc
      _ = ∑ _v : F j, (subgroup j).index := Finset.sum_congr rfl fun v _ =>
        congrArg Subgroup.index ((hs v.val).symm.trans (congrArg subgroup v.property))
      _ = _ := by simp [w, ← Nat.card_eq_fintype_card]
  change 26 = ∑ j : Tag A, ∑ v : F j, (stabilizer A v.val.out).index at hsum
  simp_rw [hv] at hsum
  have hi (l : Line A) : l.val.index = 5 := by
    have h := l.val.card_mul_index
    rw [l.property,hA] at h
    omega
  have hw : 25 * w none + w (some none) + 5 * ∑ l : Line A, w (some (some l)) = 26 := by
    rw [Fintype.sum_option,Fintype.sum_option] at hsum
    simpa [subgroup,hA,hi,Finset.mul_sum,Nat.mul_comm,Nat.add_assoc] using hsum.symm
  obtain ⟨d,hd⟩ := exists_profile w hw
  let f := (Equiv.sigmaCongrRight (fun i : Tag A => (finCongr (hd i)).trans (Finite.equivFin (F i)).symm)).trans ef
  have hK (j : Σ i, Fin (multiplicity d i)) : subgroup j.1 = stabilizer A (f j).out := by
    have he : κ (f j) = j.1 := ((Finite.equivFin (F j.1)).symm (finCongr (hd j.1) j.2)).property
    exact he ▸ hs (f j)
  let eqv (H K : Subgroup A) (hk : H = K) : (A ⧸ H) ≃ (A ⧸ K) := hk ▸ Equiv.refl _
  have commute (H K : Subgroup A) (hk : H = K) (a : A) (q : A ⧸ H) :
      eqv H K hk (a • q) = a • eqv H K hk q := by subst K; rfl
  let e := (Equiv.sigmaCongr f (fun i => eqv _ _ (hK i))).trans
    (selfEquivSigmaOrbitsQuotientStabilizer A X).symm
  refine ⟨d,e,fun a ⟨i,q⟩ => ?_⟩
  change ofQuotientStabilizer A (f i).out (eqv _ _ (hK i) (a • q)) =
    a • ofQuotientStabilizer A (f i).out (eqv _ _ (hK i) q)
  rw [commute, ofQuotientStabilizer_smul]

theorem card_profile_le (hA : Nat.card A = 25) : Nat.card (Profile A) ≤ 463 := by
  classical
  let : Finite (Subgroup A) := Finite.of_injective (fun H : Subgroup A => (H : Set A)) SetLike.coe_injective
  have hh := card_five_subgroups_of_order_twenty_five_le A hA
  change Nat.card (Line A) ≤ 6 at hh
  change Nat.card (Option _) ≤ _
  rw [Finite.card_option,Sym.natCard_sym_eq_choose,Finite.card_option]
  exact Nat.add_le_add_right ((Nat.choose_le_choose _ (show Nat.card (Line A) + 1 + 5 - 1 ≤ 11 by omega)).trans_eq
    (by decide : Nat.choose 11 5 = 462)) 1

end Erdos1160.SeedThirteen.Order7800
