module

public import Erdos1160.BinaryActionEchelonCoordinates
public import Erdos1160.RankFiveAbelianNormPairCount
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.RankSevenFrattiniAction

/-!
# Marking a five-generator extension by reduced binary rows
-/

@[expose] public section

open Finset GroupExtension

namespace Erdos1160

/-- Ordered reduced rows, padded by zero when there are fewer than five pivots. -/
def binaryEchelonMark {n : ℕ} (c : BinaryEchelonCode n) (i : Fin 5) : Multiplicative (Fin n → ZMod 2) :=
  if h : i.val < c.1.card then Multiplicative.ofAdd (binaryEchelonRow c (c.1.orderIsoOfFin rfl ⟨i.val,h⟩)) else 1

private abbrev F := ZMod 2
private abbrev Binary (n : ℕ) := Multiplicative (Fin n → F)

private theorem mark_linear {n : ℕ} (f : (Fin 5 → F) →ₗ[F] (Fin n → F)) :
    ∃ (c : BinaryEchelonCode n) (L : (Fin 5 → F) ≃ₗ[F] (Fin 5 → F)), c.1.card ≤ 5 ∧
      ∀ i, f (L.symm (Pi.single i 1)) = (binaryEchelonMark c i).toAdd := by
  classical
  obtain ⟨c,e,_,herow⟩ := exists_binaryEchelonCode f.range
  let ord := c.1.orderIsoOfFin rfl
  let EI : (c.1 → F) ≃ₗ[F] (Fin c.1.card → F) :=
    { toFun := fun v j => v (ord j)
      invFun := fun w i => w (ord.symm i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv v := funext fun i => congrArg v (ord.apply_symm_apply i)
      right_inv v := funext fun i => congrArg v (ord.symm_apply_apply i) }
  let g := (e.trans EI).toLinearMap.comp f.rangeRestrict
  have hg : Function.Surjective g := (e.trans EI).surjective.comp f.surjective_rangeRestrict
  obtain ⟨hr,L,hL⟩ := Higman.exists_binary_coordinate_equiv_of_surjective (d := 5) (by simp) g hg
  refine ⟨c,L,hr,fun i => ?_⟩
  let z := L.symm (Pi.single i 1)
  have hz (j : c.1) : e (f.rangeRestrict z) j = (Pi.single i 1 : Fin 5 → F) (Fin.castLE hr (ord.symm j)) := by
    have h := hL z (ord.symm j)
    change e (f.rangeRestrict z) (ord (ord.symm j)) = L z _ at h
    rw [ord.apply_symm_apply,L.apply_symm_apply] at h
    exact h
  by_cases hi : i.val < c.1.card
  · let j : Fin c.1.card := ⟨i.val,hi⟩
    have hw : e (f.rangeRestrict z) = Pi.single (ord j) 1 := by
      funext a
      rw [hz]
      by_cases h : a = ord j
      · subst a
        rw [ord.symm_apply_apply,show Fin.castLE hr j = i from Fin.ext rfl,Pi.single_eq_same,Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne]
        intro he
        apply h
        apply ord.symm.injective
        rw [ord.symm_apply_apply]
        exact Fin.ext (show (Fin.castLE hr (ord.symm a)).val = i.val from congrArg Fin.val he)
    rw [binaryEchelonMark,dite_eq_left hi]
    exact (congrArg Subtype.val ((e.symm_apply_apply _).symm.trans (congrArg e.symm hw))).trans (herow (ord j))
  · have hzero : e (f.rangeRestrict z) = 0 := by
      funext a
      rw [hz]
      exact Pi.single_eq_of_ne (show Fin.castLE hr (ord.symm a) ≠ i from fun he => hi ((congrArg Fin.val he) ▸ (ord.symm a).isLt)) _
    have h := congrArg Subtype.val (e.injective (hzero.trans e.map_zero.symm))
    rw [binaryEchelonMark,dite_eq_right hi]
    exact h

/-- Re-marking the binary quotient gives the reduced rows of the actual action image. -/
theorem exists_binaryEchelonMark_of_action_range {n : ℕ} {N : Type} [CommGroup N]
    (B : Multiplicative (Fin n → ZMod 2) →* MulAut N) (hB : Function.Injective B)
    {P : FiniteGrp.{0}} (S : GroupExtension N P (Multiplicative (Fin 5 → ZMod 2)))
    (hS : S.quotientActionOfCommKernel.range ≤ B.range) :
    ∃ c : BinaryEchelonCode n, c.1.card ≤ 5 ∧ RankFiveAbelianActionChart (fun j => B (binaryEchelonMark c j)) P := by
  let φ := S.quotientActionOfCommKernel
  let q := (MonoidHom.ofInjective hB).symm.toMonoidHom.comp (φ.codRestrict B.range (fun x => hS ⟨x,rfl⟩))
  have hq (x) : B (q x) = φ x := MonoidHom.apply_ofInjective_symm hB _
  let f := (AddMonoidHom.toMultiplicative.symm q).toZModLinearMap 2
  obtain ⟨c,L,hr,hL⟩ := mark_linear f
  let w := L.symm.toAddEquiv.toMultiplicative
  choose x hx using fun j : Fin 5 => S.rightHom_surjective (w (Multiplicative.ofAdd (Pi.single j 1)))
  let T := remarkExtensionQuotient S w.symm
  refine ⟨c,hr,T,x,elementaryExtensionWord_bijective_of_binary_lifts T x (fun j => ?_),fun j => ?_⟩
  · change w.symm (S.rightHom (x j)) = _
    rw [hx,w.symm_apply_apply]
  · have hact : T.conjAct (x j) = S.conjAct (x j) := by
      apply MulEquiv.ext
      intro z
      apply S.inl_injective
      exact (T.inl_conjAct_comm (e := x j) (n := z)).trans (S.inl_conjAct_comm (e := x j) (n := z)).symm
    rw [hact,S.conjAct_eq_quotientActionOfCommKernel_comp,MonoidHom.comp_apply,hx,← hq]
    exact congrArg B (congrArg Multiplicative.ofAdd (hL j))

end Erdos1160

/-- info: 'Erdos1160.exists_binaryEchelonMark_of_action_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binaryEchelonMark_of_action_range
