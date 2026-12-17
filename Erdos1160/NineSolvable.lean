module

public import Erdos1160.CoprimeIndexAction
public import Erdos1160.NineCentralizer
public import Erdos1160.NineCentralizersSolvable
public import Erdos1160.OddParts

/-!
# Solvability at odd part nine

The Sylow 2 coset action has degree nine. Its even subgroup is still
transitive and all its elements of order three are fixed-point-free.
The centralizers in that subgroup give the required Sylow count.
-/

@[expose] public section

open Equiv Finset MulAction

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem isSolvable_of_transitive_two_pow_mul_nine {a : ℕ}
    (f : G →* Perm (Fin 9)) (hf : Function.Injective f)
    (htrans : ∀ x y, ∃ g : G, f g x = y) (hG : Nat.card G = 2 ^ a * 9) :
    Group.IsSolvable G := by
  let : MulAction G (Fin 9) := MulAction.compHom _ f
  let : IsPretransitive G (Fin 9) := ⟨htrans⟩
  let s := Perm.sign.comp f
  let K := s.ker
  have hle : Nat.card s.range ≤ 2 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units_int] using s.range.card_le_card_group
  have hpos : 0 < Nat.card s.range := Nat.card_pos
  have hindex : K.index = 1 ∨ K.index = 2 := by
    change s.ker.index = 1 ∨ s.ker.index = 2
    rw [Subgroup.index_ker]
    omega
  have hcop : K.index.Coprime (Nat.card (Fin 9)) := by
    rw [Nat.card_fin]
    rcases hindex with h | h <;> rw [h] <;> decide
  let : IsPretransitive K (Fin 9) := isPretransitive_of_normal_coprime_index K hcop
  have hmul := K.card_mul_index
  rw [hG] at hmul
  obtain ⟨b, hb⟩ : ∃ b, Nat.card K = 2 ^ b * 9 := by
    rcases hindex with h | h
    · exact ⟨a, by simpa [h] using hmul⟩
    · rw [h] at hmul
      have ha : a ≠ 0 := by
        rintro rfl
        norm_num at hmul
        omega
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      rw [pow_succ] at hmul
      exact ⟨b, by omega⟩
  let fK := f.comp K.subtype
  have hfK : Function.Injective fK := hf.comp K.subtype_injective
  have heven (g : K) : Perm.sign (fK g) = 1 := g.property
  let fA : K →* alternatingGroup (Fin 9) :=
    fK.codRestrict _ (fun g => Perm.mem_alternatingGroup.mpr (heven g))
  have hfA : Function.Injective fA := fun _ _ h => hfK (congrArg Subtype.val h)
  have hdiv := Subgroup.card_dvd_of_injective fA hfA
  rw [hb, nat_card_alternatingGroup, Nat.card_fin] at hdiv
  have hb6 : b ≤ 6 := by
    by_contra! h
    have hpow : 2 ^ 7 ∣ 2 ^ b := pow_dvd_pow _ (by omega)
    exact (by decide : ¬ 2 ^ 7 ∣ (9 : ℕ).factorial / 2)
      (hpow.trans ((dvd_mul_right _ _).trans hdiv))
  have hC (z : K) (hz : orderOf z = 3) :
      IsPGroup 3 (Subgroup.centralizer ({z} : Set K)) := by
    apply isPGroup_centralizer_of_order_three_on_nine fK hfK (by decide) heven hz
    intro x hx
    have hstab : IsPGroup 2 (stabilizer K x) :=
      isPGroup_stabilizer_of_card_eq_prime_pow_mul
        (show Nat.card K = 2 ^ b * Nat.card (Fin 9) by simpa using hb) x
    have hmem : z ∈ stabilizer K x := hx
    obtain ⟨r, hr⟩ := hstab.exists_orderOf_dvd_pow (⟨z, hmem⟩ : stabilizer K x)
    rw [Subgroup.orderOf_mk, hz] at hr
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hr)
  let : Group.IsSolvable K := isSolvable_of_card_two_pow_mul_nine_of_prime_centralizers hb6 hb hC
  exact Group.isSolvable_of_ker_le_range K.subtype s (by simp [K])

/-- Every finite group whose odd part is nine is solvable. -/
theorem isSolvable_of_card_two_pow_mul_nine {a : ℕ}
    (hG : Nat.card G = 2 ^ a * 9) : Group.IsSolvable G := by
  let P : Sylow 2 G := default
  obtain ⟨b, _, hquot, _⟩ := exists_card_sylow_core_quotient P hG (by decide)
  let H := (P : Subgroup G)
  let X := G ⧸ H
  let Q := G ⧸ H.normalCore
  have hindex := (sylow_card_index_of_card_eq_prime_pow_mul P hG (by decide)).2
  let e : X ≃ Fin 9 := (Finite.equivFin X).trans
    (finCongr (H.index_eq_card.symm.trans hindex))
  let f : Q →* Perm (Fin 9) := e.permCongrHom.toMonoidHom.comp (coreQuotientAction H)
  have hf : Function.Injective f :=
    e.permCongrHom.injective.comp (coreQuotientAction_injective H)
  have htrans (i j : Fin 9) : ∃ q : Q, f q i = j := by
    obtain ⟨g, hg⟩ := exists_smul_eq G (e.symm i) (e.symm j)
    refine ⟨QuotientGroup.mk' H.normalCore g, ?_⟩
    change e (g • e.symm i) = j
    rw [hg, e.apply_symm_apply]
  exact (isSolvable_iff_sylow_core_quotient P).2
    (isSolvable_of_transitive_two_pow_mul_nine f hf htrans hquot)

/-- There are no nonsolvable isomorphism classes at odd part nine. -/
theorem gWith_nonsolvable_eq_zero_of_oddPart_eq_nine {n : ℕ} (hn : oddPart n = 9) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have hset : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro G h
    exact h.2 (isSolvable_of_card_two_pow_mul_nine
      (h.1.trans (by simpa only [hn] using (two_pow_mul_oddPart n).symm)))
  rw [gWith, hset, Set.image_empty, Set.ncard_empty]

/-- The nonsolvable contribution from odd parts nine and fifteen is exactly
the contribution from odd part fifteen. -/
theorem sum_nonsolvable_oddPart_nine_fifteen (s : Finset ℕ) :
    (∑ n ∈ s with oddPart n ∈ ({9, 15} : Finset ℕ), gWith (fun G => ¬ Group.IsSolvable G) n) =
      ∑ n ∈ s with oddPart n = 15, gWith (fun G => ¬ Group.IsSolvable G) n := by
  classical
  simp only [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases h : oddPart n = 9
  · simp [h, gWith_nonsolvable_eq_zero_of_oddPart_eq_nine h]
  · simp [h]

end Erdos1160

/-- info: 'Erdos1160.isSolvable_of_card_two_pow_mul_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isSolvable_of_card_two_pow_mul_nine

/-- info: 'Erdos1160.gWith_nonsolvable_eq_zero_of_oddPart_eq_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsolvable_eq_zero_of_oddPart_eq_nine
