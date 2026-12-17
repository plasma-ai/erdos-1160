module

public import Erdos1160.HigmanSimsFrattiniParity
import all Erdos1160.HigmanSimsCommonFirstJointKey
import all Erdos1160.HigmanSimsRestrictedFirstTable

/-!
# The high digits of a first commutator table with fixed parity
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- The prescribed unit columns in the full first table. -/
def SimsOuterProfile.firstPivot (P : SimsOuterProfile m d c) :
    Fin (P.layout.layerSize 2) ↪ SimsLeadingPair (P.layout.layerSize 1) where
  toFun j := ⟨(P.sites.core (P.sites.a j),P.sites.core (P.sites.b j)),P.sites.core.strictMono (P.sites.lt j)⟩
  inj' _ _ h := P.sites.distinct (congrArg Subtype.val h)

/-- The columns outside the prescribed unit pivots. -/
abbrev SimsFreeParityPair (P : SimsOuterProfile m d c) :=
  ((Set.range P.firstPivot)ᶜ : Set (SimsLeadingPair (P.layout.layerSize 1)))

/-- Each free first-table column retains every second-layer bit above parity. -/
abbrev SimsFirstHighDigits (P : SimsOuterProfile m d c) :=
  SimsFreeParityPair P → (t : Fin (P.layout.layerSize 2)) → Fin (2^(P.radixExponent 2 t-1))

theorem card_simsFirstHighDigits (P : SimsOuterProfile m d c) :
    Nat.card (SimsFirstHighDigits P) =
      2^((P.height 2-P.layout.layerSize 2)*((P.layout.layerSize 1).choose 2-P.layout.layerSize 2)) := by
  classical
  have he (j : Fin (P.layout.layerSize 2)) : (P.radixExponent 2 j-1)+1=P.radixExponent 2 j :=
    Nat.sub_add_cancel (P.1.one_le_blocksFun (P.layout.locate 2 j))
  have hs : (∑ j, (P.radixExponent 2 j-1))+P.layout.layerSize 2=P.height 2 := by
    calc
      _ = ∑ j, ((P.radixExponent 2 j-1)+1) := by rw [Finset.sum_add_distrib]; simp
      _ = _ := Finset.sum_congr rfl fun j _ => he j
  rw [SimsFirstHighDigits,Nat.card_fun,Nat.card_pi]
  simp only [Nat.card_fin,Finset.prod_pow_eq_pow_sum,← pow_mul]
  rw [show Nat.card (SimsFreeParityPair P) = _ from card_commonFirst_freePairs P]
  congr 2
  omega

variable {R : Type} [Group R] [Finite R] (Z : P.Witness R)

/-- The unreduced first-table entry in a realized prefix. -/
def simsFirstNaturalDigit (X : SimsCurrentWitness P.sites Z.chart 0)
    (p : SimsLeadingPair (P.layout.layerSize 1)) (t : Fin (P.layout.layerSize 2)) : ℕ :=
  X.chart.bracket (P.layout.locate 1 p.val.1) (P.layout.locate 1 p.val.2) (P.layout.locate 2 t)

variable [Group.IsNilpotent R]

/-- The high part of each nondefining column uses one fewer bit at every coordinate. -/
def SimsCurrentWitness.firstHighDigits (X : SimsCurrentWitness P.sites Z.chart 0) : SimsFirstHighDigits P :=
  fun p t => ⟨simsFirstNaturalDigit Z X p t/2,by
    have hb := (X.digits _ _ ((P.layout.locate 1).strictMono p.val.property) 2 t).isLt
    change simsFirstNaturalDigit Z X p t < Z.chart.actual.rawRadix (P.layout.locate 2 t) at hb
    rw [Z.chart.actual.rawRadix_locate 2 (by decide),Z.radix] at hb
    have hp : 1 ≤ P.radixExponent 2 t := P.1.one_le_blocksFun (P.layout.locate 2 t)
    have he : P.radixExponent 2 t = (P.radixExponent 2 t-1)+1 := by omega
    conv_rhs at hb => rw [he,pow_succ]
    omega⟩

/-- Parity and the high digits recover the full entries, including the
defining columns at their prescribed values. -/
theorem SimsCurrentWitness.firstDigits_eq_of_parity_highDigits (X Y : SimsCurrentWitness P.sites Z.chart 0)
    (hlo : X.chart.firstBinaryTable=Y.chart.firstBinaryTable) (hhi : X.firstHighDigits Z=Y.firstHighDigits Z)
    (a b : Fin (P.layout.layerSize 1)) (hab : a<b) (t : Fin (P.layout.layerSize 2)) :
    X.chart.bracket (P.layout.locate 1 a) (P.layout.locate 1 b) (P.layout.locate 2 t) =
      Y.chart.bracket (P.layout.locate 1 a) (P.layout.locate 1 b) (P.layout.locate 2 t) := by
  let p : SimsLeadingPair (P.layout.layerSize 1) := ⟨(a,b),hab⟩
  change simsFirstNaturalDigit Z X p t = simsFirstNaturalDigit Z Y p t
  by_cases hp : p ∈ Set.range P.firstPivot
  · obtain ⟨j,hj⟩ := hp
    rw [← hj]
    exact congrFun ((X.second j).trans (Y.second j).symm) _
  · have hh := congrArg (fun k : SimsFirstHighDigits P => (k ⟨p,hp⟩ t).val) hhi
    change simsFirstNaturalDigit Z X p t/2 = simsFirstNaturalDigit Z Y p t/2 at hh
    have hl := congrArg (fun f : SimsFirstBinaryTable P.layout => (f t p).val) hlo
    simp only [SimsStoredWeightChart.firstBinaryTable,ZMod.val_natCast] at hl
    change simsFirstNaturalDigit Z X p t%2 = simsFirstNaturalDigit Z Y p t%2 at hl
    omega

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsCurrentWitness.firstDigits_eq_of_parity_highDigits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsCurrentWitness.firstDigits_eq_of_parity_highDigits
