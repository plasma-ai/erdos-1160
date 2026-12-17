module

public import Erdos1160.FixedFreeDihedralActions
public import Erdos1160.OrderFourAndSix
public import Erdos1160.OrderNinetySixFixedFree

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The family at order ninety-six with sixteen Sylow three subgroups and
without a normal Sylow two subgroup has at most two isomorphism classes. -/
theorem gWith_order_ninety_six_sixteen_sylow_three_le_two :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ Nat.card (Sylow 3 G) = 16) 96 ≤ 2 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P (G : FiniteGrp.{0}) := ¬ HasNormalSylowTwo G ∧ Nat.card (Sylow 3 G) = 16
  let X := classesWith P 96
  let Y := cls '' {A : FiniteGrp.{0} | Nat.card A = 4}
  let : Finite Y := (classes_finite 4).to_subtype
  have hrep (x : X) : ∃ G : FiniteGrp.{0}, Nat.card G = 96 ∧
      ¬ HasNormalSylowTwo G ∧ Nat.card (Sylow 3 G) = 16 ∧ cls G = x.val := by
    obtain ⟨G, ⟨hG, htwo, hthree⟩, hcls⟩ := x.property
    exact ⟨G, hG, htwo, hthree, hcls⟩
  choose G hG htwo hthree hcls using hrep
  have hexact (x : X) :=
    order_ninety_six_split_fixed_free (G := G x) (hG x) (htwo x) (hthree x)
  choose K hK ψ hf hiso using hexact
  let C (x : X) : CommGroup (K x) :=
    { (inferInstance : Group (K x)) with
      mul_comm := (isMulCommutative_of_order_sixteen_fixed_free_cube (hK x) (ψ x (.r 1))
        (by rw [← map_pow, show DihedralGroup.r (1 : ZMod 3) ^ 3 = 1 by decide, map_one])
        (hf x)).is_comm.comm }
  let F (x : X) : FiniteGrp.{0} := by
    let : CommGroup (K x) := C x
    exact FiniteGrp.of (involutionFixedSubgroup (ψ x (.sr 0)))
  have hF (x : X) : Nat.card (F x) = 4 := by
    let : CommGroup (K x) := C x
    exact card_reflection_fixed_of_order_sixteen (hK x) (ψ x) (hf x)
  let code (x : X) : Y := ⟨cls (F x), ⟨F x, hF x, rfl⟩⟩
  have hi : Function.Injective code := by
    intro x y h
    let : CommGroup (K x) := C x
    let : CommGroup (K y) := C y
    obtain ⟨e⟩ := (cls_eq_iff (F x) (F y)).mp (congrArg Subtype.val h)
    obtain ⟨v⟩ := nonempty_mulEquiv_of_reflection_fixed_mulEquiv
      (ψ x) (ψ y) (hf x) (hf y) e
    obtain ⟨u⟩ := hiso x
    obtain ⟨w⟩ := hiso y
    apply Subtype.ext
    exact (hcls x).symm.trans (((cls_eq_iff (G x) (G y)).mpr ⟨u.trans (v.trans w.symm)⟩).trans
      (hcls y))
  have hcard : Nat.card Y = 2 := by
    change g 4 = 2
    exact g_four
  change Nat.card X ≤ 2
  exact (Nat.card_le_card_of_injective code hi).trans_eq hcard

end Erdos1160

/-- info: 'Erdos1160.gWith_order_ninety_six_sixteen_sylow_three_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order_ninety_six_sixteen_sylow_three_le_two
