module

public import Erdos1160.NormalAbelianHallCount
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.Nilpotent

/-!
# Normal Sylow two classes with nilpotent odd complements
-/

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

/-- A finite group has a normal Sylow two-subgroup and a nilpotent subgroup
of the specified order. At the odd part of the order, this subgroup is a complement. -/
def HasNormalSylowTwoWithNilpotentComplement (b : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasNormalSylowTwo G ∧ ∃ H : Subgroup G, Nat.card H = b ∧ Group.IsNilpotent H

/-- A uniform bound on representatives of actions of nilpotent odd complements
can be summed over all possible kernel and complement classes. -/
theorem normal_sylow_two_nilpotent_complement_classes_le_of_representatives
    (a b B : ℕ) (hb : Odd b)
    (hB : ∀ N H : FiniteGrp.{0}, Nat.card N = 2 ^ a → Nat.card H = b → Group.IsNilpotent H →
      ∃ (I : Type) (_ : Finite I) (ψ : I → (H →* MulAut N)), Nat.card I ≤ B ∧
        ∀ φ : H →* MulAut N, ∃ i, Nonempty (N ⋊[φ] H ≃* N ⋊[ψ i] H)) :
    gWith (HasNormalSylowTwoWithNilpotentComplement b) (2 ^ a * b) ≤
      g (2 ^ a) * (gWith (fun H => Group.IsNilpotent H) b * B) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcover : gWith (HasNormalSylowTwoWithNilpotentComplement b) (2 ^ a * b) ≤
      gWith (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ a ∧ True ∧
        ∃ H : FiniteGrp.{0}, Nat.card H = b ∧ Group.IsNilpotent H ∧
          ∃ φ : H →* MulAut N, Nonempty (G ≃* N ⋊[φ] H)) (2 ^ a * b) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, ⟨P, hP⟩, H, hH, hnil⟩
    let : (P : Subgroup G).Normal := hP
    have hcard := (sylow_card_index_of_card_eq_prime_pow_mul P hG hb.not_two_dvd_nat).1
    have hcop : (2 ^ a).Coprime b := (Nat.coprime_two_left.mpr hb).pow_left a
    have hcomp : (P : Subgroup G).IsComplement' H :=
      Subgroup.isComplement'_of_coprime (by rw [hcard, hH, hG]) (by rw [hcard, hH]; exact hcop)
    have hnormalizes : H ≤ Subgroup.normalizer ((P : Subgroup G) : Set G) :=
      P.toSubgroup.normalizer_eq_top ▸ le_top
    let φ := P.toSubgroup.normalizerMonoidHom.comp (Subgroup.inclusion hnormalizes)
    exact ⟨hG, FiniteGrp.of P, hcard, trivial, FiniteGrp.of H, hH, hnil, φ,
      ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm⟩⟩
  have h := gWith_semidirect_classes_le (fun _ => True) (fun H => Group.IsNilpotent H) (2 ^ a) b B
    (fun N H hN _ hH hnil => by
      obtain ⟨I, hI, ψ, hcard, hψ⟩ := hB N H hN hH hnil
      exact gWith_fixed_semidirect_le_of_representatives N H (2 ^ a * b) B ψ hcard hψ)
  simpa [gWith, g] using hcover.trans h

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_nilpotent_complement_classes_le_of_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_nilpotent_complement_classes_le_of_representatives
