module

public import Erdos1160.PrimeSquareLineMultiplicity
import Mathlib.Logic.Equiv.Option

@[expose] public section

open Subgroup MulAction

namespace Erdos1160

/-- For a regular Sylow orbit outside one point, the other fixed Sylows
of an element fixing two points are counted by a subgroup of the regular Sylow. -/
theorem fixed_sylows_of_regular_complement {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P Q : Sylow p G) (hne : Q ≠ P) (hti : P.toSubgroup ⊓ Q.toSubgroup = ⊥)
    (hdeg : Nat.card (Sylow p G) = Nat.card P + 1) {t : G} (htP : t • P = P) (htQ : t • Q = Q) :
    ∃ c, c ∣ Nat.card P ∧ Nat.card (fixedBy (Sylow p G) t) = c + 1 := by
  classical
  let F := fixedBy (Sylow p G) t
  let A := {S : Sylow p G // S ≠ P}
  let f (a : P) : A := ⟨(a : G) • Q,fun h => hne (by
    have h₁ : (a : G) • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr (P.le_normalizer a.property)
    exact (MulAction.toPerm (a : G)).injective (h.trans h₁.symm))⟩
  have hi : Function.Injective f := by
    intro a b he
    have hv := congrArg Subtype.val he
    change (a : G) • Q = (b : G) • Q at hv
    have hh : ((b : G)⁻¹ * (a : G)) • Q = Q := by rw [mul_smul,hv,inv_smul_smul]
    have hu : (b : G)⁻¹ * a ∈ P.toSubgroup ⊓ normalizer (Q : Set G) :=
      ⟨P.mul_mem (P.inv_mem b.property) a.property,Sylow.smul_eq_iff_mem_normalizer.mp hh⟩
    rw [P.isPGroup'.inf_normalizer_sylow,hti] at hu
    exact Subtype.ext ((inv_mul_eq_one.mp (mem_bot.mp hu)).symm)
  have hcard {X : Type} [Finite X] (x : X) : Nat.card {z : X // z ≠ x} + 1 = Nat.card X := by
    simpa only [Finite.card_option] using
      (Nat.card_congr (Equiv.optionSubtypeNe x))
  have hs : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,by have := hcard P; change Nat.card P = Nat.card {z : Sylow p G // z ≠ P}; omega⟩).2
  let C := (centralizer ({t} : Set G)).subgroupOf P.toSubgroup
  let T : F := ⟨P,mem_fixedBy.mpr htP⟩
  let Z := {z : F // z ≠ T}
  let j (c : C) : Z := ⟨⟨(f c.val).val,mem_fixedBy.mpr (by
    have hh := mem_centralizer_singleton_iff.mp (show (c.val : G) ∈ centralizer ({t} : Set G) from c.property)
    change t • ((c.val : G) • Q) = (c.val : G) • Q
    rw [← mul_smul,← hh,mul_smul,htQ])⟩,fun he => (f c.val).property (congrArg Subtype.val he)⟩
  have hj : Function.Bijective j := by
    constructor
    · intro a b he
      exact Subtype.ext (hi (Subtype.ext (congrArg (fun x : Z => x.val.val) he)))
    · intro z
      let z' : A := ⟨z.val.val,fun he => z.property (Subtype.ext he)⟩
      obtain ⟨a,ha⟩ := hs z'
      have ha' : (a : G) • Q = z.val.val := congrArg Subtype.val ha
      let u : P := ⟨t * a * t⁻¹,by
        exact ((mem_normalizer_iff.mp (Sylow.smul_eq_iff_mem_normalizer.mp htP)) a).mp a.property⟩
      have he : f u = f a := by
        apply Subtype.ext
        change (t * (a : G) * t⁻¹) • Q = (a : G) • Q
        rw [mul_smul,show t⁻¹ • Q = Q by simpa using (congrArg (fun S : Sylow p G => t⁻¹ • S) htQ).symm,mul_smul,ha',mem_fixedBy.mp z.val.property]
      have hh := congrArg Subtype.val (hi he)
      change t * (a : G) * t⁻¹ = a at hh
      have hmem : a ∈ C := mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hh).symm
      exact ⟨⟨a,hmem⟩,Subtype.ext (Subtype.ext ha')⟩
  exact ⟨Nat.card C,C.card_subgroup_dvd_card,(hcard T).symm.trans
    (congrArg (· + 1) (Nat.card_congr (Equiv.ofBijective j hj)).symm)⟩

end Erdos1160
