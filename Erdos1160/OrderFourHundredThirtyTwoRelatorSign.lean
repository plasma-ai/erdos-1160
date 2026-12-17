module

public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.OrderSixtyNormalFive
import all Erdos1160.AbelianExtensionSylowCount
import all Erdos1160.PrimeExtensionRelatorCode
import Erdos1160.SylowCore

/-!
# Relator codes for a cyclic kernel of order three

Restriction to a Sylow three subgroup of order nine has two
power defects and one commutator defect. Replacing the kernel generator by
its inverse negates all three coordinates. Fourteen triples suffice.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

open PrimePresentation

private abbrev Three := CyclicPrime 3
private abbrev DefectTriple := ZMod 3 × ZMod 3 × ZMod 3

private def defectTriple (a : ExtensionRelatorCode Three 2) : DefectTriple :=
  (Multiplicative.toAdd (a 0).1, Multiplicative.toAdd (a 1).1, Multiplicative.toAdd ((a 1).2 (0 : Fin 1)))

private theorem defectTriple_injective : Function.Injective defectTriple := by
  intro a b h
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · apply Prod.ext
    · exact congrArg (fun x : DefectTriple => Multiplicative.ofAdd x.1) h
    · funext i
      exact Fin.elim0 i
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Prod.ext
    · exact congrArg (fun x : DefectTriple => Multiplicative.ofAdd x.2.1) h
    · funext i
      let i' : Fin 1 := i
      have hi : i' = 0 := Subsingleton.elim _ _
      change (a 1).2 i' = (b 1).2 i'
      rw [hi]
      exact congrArg (fun x : DefectTriple => Multiplicative.ofAdd x.2.2) h

private def defectRank (a : DefectTriple) : ℕ :=
  a.1.val + 3 * a.2.1.val + 9 * a.2.2.val

private def defectRepresentatives : Set DefectTriple :=
  {a | defectRank a ≤ defectRank (-a)}

private theorem card_defectRepresentatives : Nat.card defectRepresentatives = 14 := by
  let : DecidablePred (· ∈ defectRepresentatives) := fun a =>
    inferInstanceAs (Decidable (defectRank a ≤ defectRank (-a)))
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem defectTriple_changeKernel_inv {E Q : Type} [Group E] [Group Q]
    {t : TriangularTuple 3 2 Q} (c : PrimeRelatorWords t) (S : GroupExtension Three E Q)
    (x : Fin 2 → E) (hx : ∀ j, S.rightHom (x j) = t.generator j) :
    defectTriple (extensionRelatorCode c (changeKernel (MulEquiv.inv Three) S) x) =
      -defectTriple (extensionRelatorCode c S x) := by
  let T := changeKernel (MulEquiv.inv Three) S
  have hcancel {a b : Three} {w : E} (h : S.inl a⁻¹ * w = S.inl b * w) : a = b⁻¹ := by
    have hinv := S.inl_injective (mul_right_cancel h)
    rw [← hinv, inv_inv]
  have hpower (j : Fin 2) :
      (extensionRelatorCode c T x j).1 = (extensionRelatorCode c S x j).1⁻¹ :=
    hcancel ((extensionRelatorCode_power c T x hx j).trans
      (extensionRelatorCode_power c S x hx j).symm)
  have hcomm (j : Fin 2) (i : Fin j.val) :
      (extensionRelatorCode c T x j).2 i = ((extensionRelatorCode c S x j).2 i)⁻¹ :=
    hcancel ((extensionRelatorCode_commutator c T x hx j i).trans
      (extensionRelatorCode_commutator c S x hx j i).symm)
  exact Prod.ext (congrArg Multiplicative.toAdd (hpower 0))
    (Prod.ext (congrArg Multiplicative.toAdd (hpower 1))
      (congrArg Multiplicative.toAdd (hcomm 1 (0 : Fin 1))))

/-- For a quotient whose Sylow three subgroup has order nine, the sign-normalized
defect bound is fourteen per possible action on the cyclic kernel. -/
theorem order_three_extensions_of_sylow_three_card_nine_le (Q : FiniteGrp.{0}) {m : ℕ}
    (hQ : Nat.card Q = 3 ^ 2 * m) (hm : ¬ 3 ∣ m) :
    gWith (ExtensionOfKernelOrder 3 Q) (3 * (3 ^ 2 * m)) ≤ m * 14 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 Q := default
  let P' : Subgroup Q := P
  have hP : Nat.card P' = 3 ^ 2 ∧ P'.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P hQ hm
  have hthree : Nat.card Three = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hAut : Nat.card (MulAut Three) = 2 := by rw [IsCyclic.card_mulAut, hthree]; decide
  let : Finite (MulAut Three) := Finite.of_injective
    (fun e : MulAut Three => (e : Three → Three)) DFunLike.coe_injective
  let : Finite (Q →* MulAut Three) := Finite.of_injective
    (fun f : Q →* MulAut Three => (f : Q → MulAut Three)) DFunLike.coe_injective
  have hact : Nat.card (Q →* MulAut Three) ≤ m :=
    (card_actions_on_prime_le_index_of_coprime 3 P' (by rw [hP.1]; decide)).trans_eq hP.2
  have hcop : (Nat.card Three).Coprime P'.index := by
    rw [hthree, hP.2]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr hm
  have hkill (φ : Q →* MulAut Three) (a : P') : φ a = 1 := by
    have hdP : orderOf (φ a) ∣ 3 ^ 2 :=
      (orderOf_map_dvd (φ.comp P'.subtype) a).trans (hP.1 ▸ orderOf_dvd_natCard a)
    have hd2 : orderOf (φ a) ∣ 2 := hAut ▸ orderOf_dvd_natCard (φ a)
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide) hdP hd2)
  obtain ⟨t⟩ := exists_triangularTuple hP.1
  obtain ⟨c⟩ := exists_primeRelatorWords (by decide : 0 < 3) t
  let X := classesWith (ExtensionOfKernelOrder 3 Q) (3 * (3 ^ 2 * m))
  have hrep (z : X) :
      ∃ E : FiniteGrp.{0}, ∃ S : GroupExtension Three E Q, ∃ l : Fin 2 → P'.comap S.rightHom,
        (∀ j, (S.restrict P').rightHom (l j) = t.generator j) ∧
        defectTriple (extensionRelatorCode c (S.restrict P') l) ∈ defectRepresentatives ∧ cls E = z.val := by
    obtain ⟨E, ⟨_, N, hN, ⟨S⟩⟩, hcls⟩ := z.property
    let T := changeKernel (mulEquivOfPrimeCardEq hthree hN) S
    let R := T.restrict P'
    let l (j : Fin 2) := (R.rightHom_surjective (t.generator j)).choose
    have hl (j : Fin 2) : R.rightHom (l j) = t.generator j :=
      (R.rightHom_surjective (t.generator j)).choose_spec
    let d := defectTriple (extensionRelatorCode c R l)
    by_cases hd : d ∈ defectRepresentatives
    · exact ⟨E, T, l, hl, hd, hcls⟩
    · refine ⟨E, changeKernel (MulEquiv.inv Three) T, l, hl, ?_, hcls⟩
      change defectTriple (extensionRelatorCode c (changeKernel (MulEquiv.inv Three) R) l) ∈
        defectRepresentatives
      rw [defectTriple_changeKernel_inv c R l hl]
      change defectRank (-d) ≤ defectRank (- -d)
      rw [neg_neg]
      exact (lt_of_not_ge hd).le
  choose E S l hl hnorm hcls using hrep
  let code (z : X) : (Q →* MulAut Three) × defectRepresentatives :=
    ((S z).quotientAction, ⟨defectTriple (extensionRelatorCode c ((S z).restrict P') (l z)), hnorm z⟩)
  have htriv (z : X) (j : Fin 2) : ((S z).restrict P').conjAct (l z j) = 1 := by
    rw [restrict_conjAct, ← (S z).quotientAction_apply]
    exact hkill _ ⟨(S z).rightHom (l z j), (l z j).property⟩
  have hinj : Function.Injective code := by
    intro x y he
    have hAction : (S x).quotientAction = (S y).quotientAction := congrArg Prod.fst he
    have hCode := defectTriple_injective (congrArg (fun d => d.2.val) he)
    obtain ⟨e⟩ := extension_equiv_of_eq_relatorCode (by decide) hP.1 c
      ((S x).restrict P') ((S y).restrict P') (l x) (l y)
      (hl x) (hl y) (fun j => (htriv x j).trans (htriv y j).symm) hCode
    obtain ⟨e'⟩ := GroupExtension.equiv_of_equiv_restrict hAction P' hcop e
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).mpr ⟨e'.toMulEquiv⟩).trans (hcls y)))
  change Nat.card X ≤ m * 14
  calc
    _ ≤ Nat.card ((Q →* MulAut Three) × defectRepresentatives) := Nat.card_le_card_of_injective code hinj
    _ = Nat.card (Q →* MulAut Three) * 14 := by rw [Nat.card_prod, card_defectRepresentatives]
    _ ≤ _ := Nat.mul_le_mul_right 14 hact

/-- At most 224 classes of order 432 have a cyclic kernel of order three and the given quotient. -/
theorem order_three_extensions_of_one_hundred_forty_four_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 144) : gWith (ExtensionOfKernelOrder 3 Q) 432 ≤ 224 :=
  order_three_extensions_of_sylow_three_card_nine_le Q (m := 16) hQ (by decide)

end Erdos1160

/--
info: 'Erdos1160.order_three_extensions_of_one_hundred_forty_four_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_three_extensions_of_one_hundred_forty_four_le

/-- info: 'Erdos1160.order_three_extensions_of_sylow_three_card_nine_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_three_extensions_of_sylow_three_card_nine_le
