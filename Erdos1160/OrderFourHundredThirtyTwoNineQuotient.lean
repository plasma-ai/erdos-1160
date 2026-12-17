module

public import Erdos1160.OrderThreeExtensionCount
import Erdos1160.InvertingKernelSplit
import Erdos1160.OrderThreeRestrictionActions
import Erdos1160.PrimeExtensionRelatorCode

/-!
# Cyclic order-three extensions with a normal Sylow three quotient subgroup

A split restriction is determined by the quotient action. In a nonsplit
restriction, its triangular relator code also determines that action if
the restriction is to a normal subgroup.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

open PrimePresentation

private theorem card_cyclic_three : Nat.card (CyclicPrime 3) = 3 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem quotientAction_order_nine_eq_one {E P : Type} [Group E] [Group P] [Finite P]
    (S : GroupExtension (CyclicPrime 3) E P) (hP : Nat.card P = 9) :
    S.quotientAction = 1 := by
  let : Finite (MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 3) => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut (CyclicPrime 3)) = 2 := by
    rw [IsCyclic.card_mulAut, card_cyclic_three]
    decide
  apply MonoidHom.ext
  intro q
  rw [MonoidHom.one_apply, ← orderOf_eq_one_iff]
  have hdP : orderOf (S.quotientAction q) ∣ 9 :=
    (orderOf_map_dvd S.quotientAction q).trans (hP ▸ orderOf_dvd_natCard q)
  have hdAut : orderOf (S.quotientAction q) ∣ 2 := hAut ▸ orderOf_dvd_natCard _
  exact Nat.eq_one_of_dvd_coprimes (by decide) hdP hdAut

private theorem equiv_of_splittings_over_order_nine {E E' P : Type} [Group E] [Group E']
    [Group P] [Finite P] {S : GroupExtension (CyclicPrime 3) E P}
    {T : GroupExtension (CyclicPrime 3) E' P} (hP : Nat.card P = 9)
    (s : S.Splitting) (t : T.Splitting) : Nonempty (S.Equiv T) := by
  have hAct : s.conjAct = t.conjAct := by
    apply MonoidHom.ext
    intro q
    change S.conjAct (s q) = T.conjAct (t q)
    rw [← S.quotientAction_apply, ← T.quotientAction_apply, s.rightHom_splitting,
      t.rightHom_splitting, quotientAction_order_nine_eq_one S hP,
      quotientAction_order_nine_eq_one T hP]
  exact GroupExtension.nonempty_equiv_of_splittings_of_conjAct_eq s t hAct

/-- A normal Sylow three subgroup of order nine allows one code per action
for split restrictions and at most twenty-seven codes for nonsplit restrictions. -/
theorem order_three_extensions_of_normal_nine_quotient_le_add
    (Q : FiniteGrp.{0}) {m : ℕ} (hQ : Nat.card Q = 9 * m) (hm : ¬ 3 ∣ m)
    (P : Subgroup Q) [P.Normal] (hP : Nat.card P = 9) :
    gWith (ExtensionOfKernelOrder 3 Q) (3 * (9 * m)) ≤ m + 27 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hi : P.index = m := by
    have h := P.card_mul_index
    rw [hP, hQ] at h
    exact Nat.mul_left_cancel (by decide : 0 < 9) h
  have hcop : (Nat.card (CyclicPrime 3)).Coprime P.index := by
    rw [card_cyclic_three, hi]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr hm
  have hact : Nat.card (Q →* MulAut (CyclicPrime 3)) ≤ m :=
    (card_actions_on_prime_le_index_of_coprime 3 P (by rw [hP]; decide)).trans_eq hi
  let : Finite (MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 3) => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  let : Finite (Q →* MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun f : Q →* MulAut (CyclicPrime 3) => (f : Q → MulAut (CyclicPrime 3))) DFunLike.coe_injective
  let X := classesWith (ExtensionOfKernelOrder 3 Q) (3 * (9 * m))
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, cls E = x.val ∧
      Nonempty (GroupExtension (CyclicPrime 3) E Q) := by
    obtain ⟨E, ⟨_, N, hN, ⟨S⟩⟩, hE⟩ := x.property
    exact ⟨E, hE, ⟨changeKernel (mulEquivOfPrimeCardEq card_cyclic_three hN) S⟩⟩
  choose E hE S₀ using hrep
  let S (x : X) := (S₀ x).some
  let R (x : X) := (S x).restrict P
  have hpow : Nat.card P = 3 ^ 2 := hP
  obtain ⟨t⟩ := exists_triangularTuple hpow
  obtain ⟨c⟩ := exists_primeRelatorWords (by decide : 0 < 3) t
  let l (x : X) (j : Fin 2) := ((R x).rightHom_surjective (t.generator j)).choose
  have hl (x : X) (j : Fin 2) : (R x).rightHom (l x j) = t.generator j :=
    ((R x).rightHom_surjective (t.generator j)).choose_spec
  have hlact (x : X) (j : Fin 2) : (R x).conjAct (l x j) = 1 := by
    rw [← (R x).quotientAction_apply, quotientAction_order_nine_eq_one (R x) hP, MonoidHom.one_apply]
  let Code := ExtensionRelatorCode (CyclicPrime 3) 2
  let Action := Q →* MulAut (CyclicPrime 3)
  let encode (x : X) : Action ⊕ Code :=
    if Nonempty (R x).Splitting then Sum.inl (S x).quotientAction
    else Sum.inr (extensionRelatorCode c (R x) (l x))
  have hclasses (x y : X) (ha : (S x).quotientAction = (S y).quotientAction)
      (e : (R x).Equiv (R y)) : x = y := by
    obtain ⟨e'⟩ := GroupExtension.equiv_of_equiv_restrict ha P hcop e
    exact Subtype.ext ((hE x).symm.trans (((cls_eq_iff _ _).mpr ⟨e'.toMulEquiv⟩).trans (hE y)))
  have hinj : Function.Injective encode := by
    intro x y h
    by_cases hx : Nonempty (R x).Splitting <;> by_cases hy : Nonempty (R y).Splitting
    · have ha := Sum.inl.inj (by simpa only [encode, ite_eq_left hx, ite_eq_left hy] using h :
        (Sum.inl (S x).quotientAction : Action ⊕ Code) = Sum.inl (S y).quotientAction)
      exact hclasses x y ha (equiv_of_splittings_over_order_nine hP hx.some hy.some).some
    · simp only [encode, ite_eq_left hx, ite_eq_right hy, reduceCtorEq] at h
    · simp only [encode, ite_eq_right hx, ite_eq_left hy, reduceCtorEq] at h
    · have hc := Sum.inr.inj (by simpa only [encode, ite_eq_right hx, ite_eq_right hy] using h :
        (Sum.inr (extensionRelatorCode c (R x) (l x)) : Action ⊕ Code) =
          Sum.inr (extensionRelatorCode c (R y) (l y)))
      obtain ⟨e⟩ := extension_equiv_of_eq_relatorCode (by decide) hpow c (R x) (R y) (l x) (l y)
        (hl x) (hl y) (fun j => (hlact x j).trans (hlact y j).symm) hc
      have ha : (S x).quotientAction = (S y).quotientAction := by
        by_contra hne
        obtain ⟨u, huQ, huN⟩ := GroupExtension.exists_restrict_aut_inv_of_quotientAction_ne
          (S x) (S y) P e hne
        have hCube (n : CyclicPrime 3) : n ^ 3 = 1 := by
          have hd := orderOf_dvd_natCard n
          rw [card_cyclic_three] at hd
          exact orderOf_dvd_iff_pow_eq_one.mp hd
        exact hx (GroupExtension.nonempty_splitting_of_inversion_on_kernel (R x) u hCube huQ huN)
      exact hclasses x y ha e
  change Nat.card X ≤ m + 27
  calc
    _ ≤ Nat.card (Action ⊕ Code) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card Action + 27 := by
      rw [Nat.card_sum, card_extensionRelatorCode, card_cyclic_three]
      congr 1
    _ ≤ _ := Nat.add_le_add_right hact 27

/-- A quotient of order 144 with a normal subgroup of order nine admits at most
43 extensions with a kernel of order three, up to group isomorphism. -/
theorem order_three_extensions_of_normal_nine_quotient_le
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 144) (P : Subgroup Q) [P.Normal]
    (hP : Nat.card P = 9) :
    gWith (ExtensionOfKernelOrder 3 Q) 432 ≤ 43 :=
  order_three_extensions_of_normal_nine_quotient_le_add Q (m := 16) hQ (by decide) P hP

end Erdos1160

/--
info: 'Erdos1160.order_three_extensions_of_normal_nine_quotient_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_three_extensions_of_normal_nine_quotient_le

/-- info: 'Erdos1160.order_three_extensions_of_normal_nine_quotient_le_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_three_extensions_of_normal_nine_quotient_le_add
