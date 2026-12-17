module

public import Erdos1160.PrimeCofactor
import all Erdos1160.OrderFiftyFourAbelianKernel
import all Erdos1160.OrderTwicePrimeSquare
import Mathlib.Tactic.FinCases

/-!
# Groups of order 126

The normal Sylow seven subgroup splits over a complement of order eighteen.
The involution on its subgroup of order nine splits that subgroup into fixed
and inverted factors. An action on the subgroup of order seven is determined
by its values on the fixed factor and the involution.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private abbrev Three := Multiplicative (ZMod 3)
private abbrev Nine := Multiplicative (ZMod 9)
private abbrev Plane := Multiplicative (ZMod 3 × ZMod 3)
private abbrev Seven := Multiplicative (ZMod 7)
private abbrev UnitsSeven := (ZMod 7)ˣ

private abbrev SignedProduct (F I : Type) [Group F] [CommGroup I] :=
  (F × I) ⋊[invertSecondAction F I] Two

private def factorPair (F I : Type) [Group F] [Finite F] [CommGroup I] [Finite I] :
    {r : FiniteGrp.{0} × FiniteGrp.{0} // IsAbelian r.2} :=
  ⟨(FiniteGrp.of F, FiniteGrp.of I), fun a b => @mul_comm I _ a b⟩

private def factorPairs : Fin 5 → {r : FiniteGrp.{0} × FiniteGrp.{0} // IsAbelian r.2} :=
  ![factorPair PUnit Nine, factorPair PUnit Plane, factorPair Three Three,
    factorPair Nine PUnit, factorPair Plane PUnit]

private noncomputable def complementModel (i : Fin 5) : FiniteGrp.{0} :=
  let F := (factorPairs i).val.1
  let I := (factorPairs i).val.2
  let : CommGroup I := { (inferInstance : Group I) with mul_comm := (factorPairs i).property }
  let : Finite (SignedProduct F I) := Finite.of_equiv ((F × I) × Two) SemidirectProduct.equivProd.symm
  FiniteGrp.of (SignedProduct F I)

private def mulEquivPUnitOfCardOne (A : FiniteGrp.{0}) (hA : Nat.card A = 1) : A ≃* PUnit :=
  let : Subsingleton A := (Nat.card_eq_one_iff_unique.mp hA).1
  { toFun := fun _ => PUnit.unit
    invFun := fun _ => 1
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }

private theorem factorPairs_cover (F I : FiniteGrp.{0}) (hFI : Nat.card F * Nat.card I = 9) :
    ∃ i, Nonempty (F ≃* (factorPairs i).val.1) ∧ Nonempty (I ≃* (factorPairs i).val.2) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : Nat.card F ∣ 3 ^ 2 := by
    change Nat.card F ∣ 9
    rw [← hFI]
    exact dvd_mul_right (Nat.card F) (Nat.card I)
  obtain ⟨k, hk, hF⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have hcases : Nat.card F = 1 ∨ Nat.card F = 3 ∨ Nat.card F = 9 := by
    interval_cases k <;> simp [hF]
  rcases hcases with hF | hF | hF
  · have hI : Nat.card I = 9 := by simpa [hF] using hFI
    rcases order_prime_square_models Nat.prime_three I hI with hI | hI
    · exact ⟨0, ⟨mulEquivPUnitOfCardOne F hF⟩, hI⟩
    · exact ⟨1, ⟨mulEquivPUnitOfCardOne F hF⟩, hI⟩
  · have hI : Nat.card I = 3 := by rw [hF] at hFI; omega
    have h3 : Nat.card Three = 3 := Nat.card_zmod 3
    exact ⟨2, ⟨mulEquivOfPrimeCardEq hF h3⟩, ⟨mulEquivOfPrimeCardEq hI h3⟩⟩
  · have hI : Nat.card I = 1 := by rw [hF] at hFI; omega
    rcases order_prime_square_models Nat.prime_three F hF with hF | hF
    · exact ⟨3, hF, ⟨mulEquivPUnitOfCardOne I hI⟩⟩
    · exact ⟨4, hF, ⟨mulEquivPUnitOfCardOne I hI⟩⟩

private theorem action_has_model {A : Type} [CommGroup A] [Finite A] (hA : Nat.card A = 9)
    (φ : Two →* MulAut A) : ∃ i, Nonempty (A ⋊[φ] Two ≃* complementModel i) := by
  let α := φ orderTwoGenerator
  have hodd : Odd (Nat.card A) := by rw [hA]; decide
  obtain ⟨e, he⟩ := exists_mulEquiv_fixed_inverted hodd α (orderTwoAction_involutive φ)
  let P := involutionFixedSubgroup α
  let N := involutionInvertedSubgroup α
  have hcard : Nat.card P * Nat.card N = 9 := by
    rw [← Nat.card_prod, Nat.card_congr e.toEquiv, hA]
  obtain ⟨i, ⟨eP⟩, ⟨eN⟩⟩ := factorPairs_cover (FiniteGrp.of P) (FiniteGrp.of N) hcard
  let F := (factorPairs i).val.1
  let I := (factorPairs i).val.2
  let : CommGroup I := { (inferInstance : Group I) with mul_comm := (factorPairs i).property }
  let f : P × N ≃* F × I := eP.prodCongr eN
  let e' : F × I ≃* A := f.symm.trans e
  refine ⟨i, ⟨(orderTwoSemidirectCongr (invertSecondAction F I) φ e' ?_).symm⟩⟩
  intro z
  have hinv : invertSecondAction F I orderTwoGenerator = invertSecond F I :=
    orderTwoActionOfInvolutive_generator _ _
  rw [hinv]
  obtain ⟨x, rfl⟩ := f.surjective z
  have hf : invertSecond F I (f x) = f (x.1, x.2⁻¹) :=
    Prod.ext rfl (map_inv eN x.2).symm
  rw [hf]
  change e (f.symm (f (x.1, x.2⁻¹))) = α (e (f.symm (f x)))
  simp only [MulEquiv.symm_apply_apply, he]
  change (x.1 : A) * (x.2 : A)⁻¹ = α ((x.1 : A) * (x.2 : A))
  rw [map_mul, show α (x.1 : A) = (x.1 : A) from x.1.property,
    show α (x.2 : A) = (x.2 : A)⁻¹ from x.2.property]

private theorem complementModel_cover (Q : Type) [Group Q] [Finite Q] (hQ : Nat.card Q = 18) :
    ∃ i, Nonempty (Q ≃* complementModel i) := by
  rcases order_twice_prime_square_models Nat.prime_three (by decide) Q hQ with ⟨φ, ⟨e⟩⟩ | ⟨φ, ⟨e⟩⟩
  · obtain ⟨i, ⟨v⟩⟩ := action_has_model (A := Nine) (Nat.card_zmod 9) φ
    exact ⟨i, ⟨e.trans v⟩⟩
  · have hPlane : Nat.card Plane = 9 := by
      change Nat.card (ZMod 3 × ZMod 3) = 9
      rw [Nat.card_prod, Nat.card_zmod]
    obtain ⟨i, ⟨v⟩⟩ := action_has_model hPlane φ
    exact ⟨i, ⟨e.trans v⟩⟩

private theorem card_signed_product_homs_le (F I : Type) [Group F] [Finite F] [CommGroup I]
    [Finite I] (hI : ¬ 2 ∣ Nat.card I) :
    Nat.card (SignedProduct F I →* UnitsSeven) ≤
      Nat.card (F →* UnitsSeven) * Nat.card (Two →* UnitsSeven) := by
  let H := SignedProduct F I
  let l : F × I →* H := SemidirectProduct.inl
  let r : Two →* H := SemidirectProduct.inr
  let lF : F →* H := l.comp (MonoidHom.inl F I)
  let lI : I →* H := l.comp (MonoidHom.inr F I)
  have hkill (f : H →* UnitsSeven) (u : I) : f (lI u) = 1 := by
    have hrel : lI u⁻¹ = r orderTwoGenerator * lI u * r orderTwoGenerator⁻¹ := by
      have h := SemidirectProduct.inl_aut (φ := invertSecondAction F I) orderTwoGenerator (1, u)
      rw [show invertSecondAction F I orderTwoGenerator = invertSecond F I from
        orderTwoActionOfInvolutive_generator _ _] at h
      exact h
    have heq : (f (lI u))⁻¹ = f (lI u) := calc
      _ = f (lI u⁻¹) := (map_inv (f.comp lI) u).symm
      _ = f (r orderTwoGenerator * lI u * r orderTwoGenerator⁻¹) := congrArg f hrel
      _ = _ := by
        simp only [map_mul, map_inv]
        rw [mul_comm (f (r orderTwoGenerator)), mul_assoc, mul_inv_cancel, mul_one]
    have hsq : f (lI u) ^ 2 = 1 :=
      (pow_two _).trans ((congrArg (fun y => f (lI u) * y) heq.symm).trans (mul_inv_cancel _))
    have hd : orderOf (f (lI u)) ∣ Nat.card I := (orderOf_map_dvd (f.comp lI) u).trans (orderOf_dvd_natCard u)
    exact orderOf_eq_one_iff.mp (((Nat.dvd_prime Nat.prime_two).mp
      (orderOf_dvd_of_pow_eq_one hsq)).resolve_right fun h => hI (h ▸ hd))
  let encode (f : H →* UnitsSeven) := (f.comp lF, f.comp r)
  have hinj : Function.Injective encode := by
    intro f g h
    apply MonoidHom.ext
    rintro ⟨⟨a, b⟩, c⟩
    have hF : f (lF a) = g (lF a) := DFunLike.congr_fun (congrArg Prod.fst h) a
    have hC : f (r c) = g (r c) := DFunLike.congr_fun (congrArg Prod.snd h) c
    have hx : (⟨(a, b), c⟩ : H) = (lF a * lI b) * r c := calc
      _ = l (a, b) * r c := SemidirectProduct.mk_eq_inl_mul_inr c (a, b)
      _ = _ := by
        change l (a, b) * r c = (l (a, 1) * l (1, b)) * r c
        rw [← map_mul]
        simp
    rw [hx]
    simp only [map_mul, hF, hC, hkill f, hkill g]
  let : Finite (F →* UnitsSeven) := Finite.of_injective
    (fun f : F →* UnitsSeven => (f : F → UnitsSeven)) DFunLike.coe_injective
  let : Finite (Two →* UnitsSeven) := Finite.of_injective
    (fun f : Two →* UnitsSeven => (f : Two → UnitsSeven)) DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective encode hinj).trans_eq (Nat.card_prod _ _)

private theorem unitsSeven_card : Nat.card UnitsSeven = 6 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

private theorem card_cyclic_units_seven_homs_le (A : Type) [Group A] [Finite A] [IsCyclic A] :
    Nat.card (A →* UnitsSeven) ≤ Nat.gcd (Nat.card A) 6 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  obtain ⟨x, hx⟩ := (isCyclic_iff_exists_zpowers_eq_top (α := A)).mp inferInstance
  let d := Nat.gcd (Nat.card A) 6
  let encode (f : A →* UnitsSeven) : {u : UnitsSeven // u ^ d = 1} :=
    ⟨f x, orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
      ((orderOf_map_dvd f x).trans (orderOf_dvd_natCard x)) (unitsSeven_card ▸ orderOf_dvd_natCard (f x)))⟩
  have hinj : Function.Injective encode := by
    intro f g h
    apply MonoidHom.eq_of_eqOn_dense (by rwa [← Subgroup.zpowers_eq_closure])
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact congrArg Subtype.val h
  have hcard : Nat.card {u : UnitsSeven // u ^ d = 1} ≤ d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le (Nat.gcd_pos_of_pos_right _ (by decide))
  exact (Nat.card_le_card_of_injective encode hinj).trans hcard

private theorem card_plane_units_seven_homs_le : Nat.card (Plane →* UnitsSeven) ≤ 9 := by
  change Nat.card (Three × Three →* UnitsSeven) ≤ 9
  let encode (f : Three × Three →* UnitsSeven) := (f.comp (MonoidHom.inl Three Three),
    f.comp (MonoidHom.inr Three Three))
  have hinj : Function.Injective encode := by
    intro f g h
    apply MonoidHom.ext
    rintro ⟨x, y⟩
    have hx : f (x, 1) = g (x, 1) := DFunLike.congr_fun (congrArg Prod.fst h) x
    have hy : f (1, y) = g (1, y) := DFunLike.congr_fun (congrArg Prod.snd h) y
    rw [show (x, y) = (x, 1) * (1, y) by simp]
    simp only [map_mul, hx, hy]
  let : Finite (Three →* UnitsSeven) := Finite.of_injective
    (fun f : Three →* UnitsSeven => (f : Three → UnitsSeven)) DFunLike.coe_injective
  have h3 : Nat.card (Three →* UnitsSeven) ≤ 3 :=
    (card_cyclic_units_seven_homs_le Three).trans (by rw [show Nat.card Three = 3 from Nat.card_zmod 3]; decide)
  exact ((Nat.card_le_card_of_injective encode hinj).trans_eq (Nat.card_prod _ _)).trans
    (Nat.mul_le_mul h3 h3)

private theorem card_signed_product_units_le {F I : Type} [Group F] [Finite F] [CommGroup I]
    [Finite I] (hI : ¬ 2 ∣ Nat.card I) {b : ℕ} (hF : Nat.card (F →* UnitsSeven) ≤ b) :
    Nat.card (SignedProduct F I →* UnitsSeven) ≤ b * 2 := by
  have hTwo : Nat.card (Two →* UnitsSeven) ≤ 2 :=
    (card_cyclic_units_seven_homs_le Two).trans (by rw [show Nat.card Two = 2 from Nat.card_zmod 2]; decide)
  exact (card_signed_product_homs_le F I hI).trans (Nat.mul_le_mul hF hTwo)

private def actionBudget : Fin 5 → ℕ := ![2, 2, 6, 6, 18]

private theorem complement_units_bound (i : Fin 5) :
    Nat.card (complementModel i →* UnitsSeven) ≤ actionBudget i := by
  have hUnit : Nat.card (PUnit →* UnitsSeven) ≤ 1 :=
    (card_cyclic_units_seven_homs_le PUnit).trans (by simp)
  have h3 : Nat.card (Three →* UnitsSeven) ≤ 3 :=
    (card_cyclic_units_seven_homs_le Three).trans (by rw [show Nat.card Three = 3 from Nat.card_zmod 3]; decide)
  have h9 : Nat.card (Nine →* UnitsSeven) ≤ 3 :=
    (card_cyclic_units_seven_homs_le Nine).trans (by rw [show Nat.card Nine = 9 from Nat.card_zmod 9]; decide)
  have hPlane : Nat.card Plane = 9 := by
    change Nat.card (ZMod 3 × ZMod 3) = 9
    rw [Nat.card_prod, Nat.card_zmod]
  fin_cases i
  · change Nat.card (SignedProduct PUnit Nine →* UnitsSeven) ≤ 2
    exact card_signed_product_units_le (by rw [show Nat.card Nine = 9 from Nat.card_zmod 9]; decide) hUnit
  · change Nat.card (SignedProduct PUnit Plane →* UnitsSeven) ≤ 2
    exact card_signed_product_units_le (by rw [hPlane]; decide) hUnit
  · change Nat.card (SignedProduct Three Three →* UnitsSeven) ≤ 6
    exact card_signed_product_units_le (by rw [show Nat.card Three = 3 from Nat.card_zmod 3]; decide) h3
  · change Nat.card (SignedProduct Nine PUnit →* UnitsSeven) ≤ 6
    exact card_signed_product_units_le (by simp) h9
  · change Nat.card (SignedProduct Plane PUnit →* UnitsSeven) ≤ 18
    exact card_signed_product_units_le (by simp) card_plane_units_seven_homs_le

private noncomputable def sevenAutEquiv : MulAut Seven ≃* UnitsSeven :=
  cast (congrArg (fun n => MulAut Seven ≃* (ZMod n)ˣ) (Nat.card_zmod 7))
    (IsCyclic.mulAutMulEquiv Seven)

private theorem complement_aut_bound (i : Fin 5) :
    Nat.card (complementModel i →* MulAut Seven) ≤ actionBudget i := by
  let encode (f : complementModel i →* MulAut Seven) := sevenAutEquiv.toMonoidHom.comp f
  have hinj : Function.Injective encode := by
    intro f g h
    exact MonoidHom.ext fun x => sevenAutEquiv.injective (DFunLike.congr_fun h x)
  let : Finite (complementModel i →* UnitsSeven) := Finite.of_injective
    (fun f : complementModel i →* UnitsSeven => (f : _ → _)) DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective encode hinj).trans (complement_units_bound i)

/-- The five complement models give at most 34 groups of order 126. -/
theorem g_one_hundred_twenty_six_le : g 126 ≤ 34 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Finite (MulAut Seven) := Finite.of_injective
    (fun e : MulAut Seven => (e : Seven → Seven)) DFunLike.coe_injective
  let (i : Fin 5) : Finite (complementModel i →* MulAut Seven) :=
    Finite.of_injective (fun f : complementModel i →* MulAut Seven => (f : _ → _)) DFunLike.coe_injective
  let (i : Fin 5) (φ : complementModel i →* MulAut Seven) : Finite (Seven ⋊[φ] complementModel i) :=
    Finite.of_equiv (Seven × complementModel i) SemidirectProduct.equivProd.symm
  let model (x : Σ i : Fin 5, complementModel i →* MulAut Seven) :=
    cls (FiniteGrp.of (Seven ⋊[x.2] complementModel x.1))
  have hcount (d : ℕ) (hd : d ∣ 18) (hm : d ≡ 1 [MOD 7]) : d = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 18) hd
    have h : ∀ n : Fin 19, (n : ℕ) ∣ 18 → (n : ℕ) ≡ 1 [MOD 7] → (n : ℕ) = 1 := by decide +kernel
    exact h ⟨d, Nat.lt_succ_of_le hle⟩ hd hm
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 126} ⊆ Set.range model := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hNormal, hN⟩ := exists_normal_prime_of_unique_sylow_count Nat.prime_seven
      (by decide : Nat.Coprime 7 18) hcount hG
    let : N.Normal := hNormal
    have hindex : N.index = 18 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : Nat.Coprime (Nat.card N) N.index := by rw [hN, hindex]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hQcard : Nat.card Q = 18 := hQ.symm.index_eq_card.symm.trans hindex
    obtain ⟨i, ⟨eQ⟩⟩ := complementModel_cover Q hQcard
    let eN : N ≃* Seven := mulEquivOfPrimeCardEq hN (Nat.card_zmod 7)
    have hnormalizes : Q ≤ Subgroup.normalizer (N : Set G) := N.normalizer_eq_top ▸ le_top
    let φ := N.normalizerMonoidHom.comp (Subgroup.inclusion hnormalizes)
    let ψ := (MulAut.congr eN).toMonoidHom.comp (φ.comp eQ.symm.toMonoidHom)
    let e := (SemidirectProduct.mulEquivSubgroup hQ).symm.trans
      (SemidirectProduct.congr' (φ₁ := φ) eN eQ)
    exact ⟨⟨i, ψ⟩, ((cls_eq_iff G _).2 ⟨e⟩).symm⟩
  calc
    g 126 ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (Σ i : Fin 5, complementModel i →* MulAut Seven) :=
      Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ i : Fin 5, Nat.card (complementModel i →* MulAut Seven) := Nat.card_sigma
    _ ≤ ∑ i : Fin 5, actionBudget i := Finset.sum_le_sum fun i _ => complement_aut_bound i
    _ = 34 := by decide +kernel

/-- info: 'Erdos1160.g_one_hundred_twenty_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_twenty_six_le

end Erdos1160
