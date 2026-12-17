module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.OrderEightPrimeActions
public import Erdos1160.OrderFortyEightNormalThree
public import Erdos1160.OrderOneHundredTwelveSylow
public import Erdos1160.SevenReflectionObstruction
public import Erdos1160.SixteenAutomorphismOrder

/-!
# A bound for groups of order one hundred twelve

One of the two Sylow subgroups is normal. The normal Sylow seven case
has forty-two marked complement models. The normal Sylow two case has
at most two semidirect product types per Sylow two group.
-/

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

private theorem split_of_normal_sylow_two_order_one_hundred_twelve {G : Type} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] (P : Sylow 2 G) (hG : Nat.card G = 112)
    (hn : (P : Subgroup G).Normal) :
    ∃ φ : Multiplicative (ZMod 7) →* MulAut P, Nonempty (G ≃* P ⋊[φ] Multiplicative (ZMod 7)) := by
  let : (P : Subgroup G).Normal := hn
  have hP : Nat.card P = 16 ∧ P.index = 7 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 7) hG (by decide)
  have hcop : Nat.Coprime (Nat.card P) P.index := by rw [hP.1, hP.2]; decide
  obtain ⟨K, hk⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hkcard : Nat.card K = 7 := hk.symm.index_eq_card.symm.trans hP.2
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let e : K ≃* Multiplicative (ZMod 7) := mulEquivOfPrimeCardEq hkcard (by simp)
  exact ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hk).symm.trans
    (SemidirectProduct.congr' (MulEquiv.refl P) e)⟩⟩

private theorem normal_sylow_two_one_hundred_twelve_classes_le :
    gWith HasNormalSylowTwo 112 ≤ 2 * g 16 := by
  classical
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 16}
  let : Fintype X := (classes_finite 16).fintype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hp (x : X) : Nat.card (P x) = 16 := x.property.choose_spec.1
  have hcls (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  let C := Multiplicative (ZMod 7)
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hC : Nat.card C = 7 := by simp [C]
  have hactions (x : X) := exists_prime_action_representatives hC
    (forty_nine_not_dvd_card_mulAut_order_sixteen (hp x))
  let ψ (x : X) := (hactions x).choose
  let (K : Type) [Group K] [Finite K] (φ : C →* MulAut K) : Finite (K ⋊[φ] C) :=
    Finite.of_equiv (K × C) SemidirectProduct.equivProd.symm
  let F (s : X × Bool) := cls (FiniteGrp.of (P s.1 ⋊[(if s.2 then ψ s.1 else 1)] C))
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsub : classesWith HasNormalSylowTwo 112 ⊆ Set.range F := by
    rintro _ ⟨G, ⟨hG, P₀, hP₀⟩, rfl⟩
    obtain ⟨φ, ⟨e⟩⟩ := split_of_normal_sylow_two_order_one_hundred_twelve P₀ hG hP₀
    let P' := FiniteGrp.of P₀
    have hP' : Nat.card P' = 16 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P₀ (a := 4) (k := 7) hG (by decide)).1
    let x : X := ⟨cls P', P', hP', rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff P' (P x)).mp (hcls x).symm
    let v := SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl C)
    let φ' : C →* MulAut (P x) :=
      (MulAut.congr u).toMonoidHom.comp (φ.comp (MulEquiv.refl C).symm)
    obtain ⟨b, ⟨w⟩⟩ := (hactions x).choose_spec φ'
    exact ⟨⟨x, b⟩, (cls_eq_iff _ _).2 ⟨((e.trans v).trans w).symm⟩⟩
  calc
    gWith HasNormalSylowTwo 112 ≤ (Set.range F).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card (X × Bool) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 2 * g 16 := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm,
        Nat.card_coe_set_eq]
      rfl

private theorem normal_seven_one_hundred_twelve_classes_le [Fact (Nat.Prime 7)] :
    gWith (HasNormalPrime 7) 112 ≤ 42 := by
  classical
  let C := CyclicPrime 7
  let A := MulAut C
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite A := Finite.of_injective (fun e : A => (e : C → C)) DFunLike.coe_injective
  have hC : Nat.card C = 7 := by simp [C]
  have hA : Nat.card A = 6 := by
    rw [IsCyclic.card_mulAut, hC]
    decide
  let u := IsCyclic.mulAutMulEquiv C
  let : CommGroup A :=
    { (inferInstance : Group A) with mul_comm := fun a b => u.injective (by simp [mul_comm]) }
  let S : Sylow 2 A := default
  have hS : Nat.card S = 2 := by
    exact (sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 3) hA (by decide)).1
  let : Unique (Sylow 2 A) := S.unique_of_normal inferInstance
  have hTwo : Nat.card CentralTwo = 2 := by simp
  let μ : S ≃* CentralTwo := mulEquivOfPrimeCardEq hS hTwo
  let act (j : Fin 42) :=
    (S : Subgroup A).subtype.comp (μ.symm.toMonoidHom.comp (orderSixteenMarkedCharacter j))
  let (P : Type) [Group P] [Finite P] (φ : P →* MulAut C) : Finite (C ⋊[φ] P) :=
    Finite.of_equiv (C × P) SemidirectProduct.equivProd.symm
  let code (j : Fin 42) := cls (FiniteGrp.of (C ⋊[act j] (OrderSixteenMarkedRep j)))
  have hcover : classesWith (HasNormalPrime 7) 112 ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    let P : Sylow 2 G := default
    have hP : Nat.card P = 16 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 7) hG (by decide)).1
    have hc : N.IsComplement' (P : Subgroup G) :=
      Subgroup.isComplement'_of_coprime (by rw [hN, hP, hG]) (by rw [hN, hP]; decide)
    let eN : N ≃* C := mulEquivOfPrimeCardEq hN hC
    let φ := N.normalizerMonoidHom.comp
      (Subgroup.inclusion (show (P : Subgroup G) ≤ Subgroup.normalizer (N : Set G) from
        N.normalizer_eq_top ▸ le_top))
    let φ' : P →* A := (MulAut.congr eN).toMonoidHom.comp
      (φ.comp (MulEquiv.refl P).symm.toMonoidHom)
    let f := (SemidirectProduct.mulEquivSubgroup hc).symm.trans
      (SemidirectProduct.congr' (φ₁ := φ) eN (MulEquiv.refl P))
    have hφp : IsPGroup 2 φ'.range :=
      P.isPGroup'.of_surjective φ'.rangeRestrict φ'.rangeRestrict_surjective
    obtain ⟨T, hT⟩ := hφp.exists_le_sylow
    have hle : φ'.range ≤ (S : Subgroup A) := Subsingleton.elim T S ▸ hT
    let φS : P →* S := φ'.codRestrict S fun x => hle ⟨x, rfl⟩
    obtain ⟨j, e, he⟩ := order_sixteen_marked_cover P hP (μ.toMonoidHom.comp φS)
    have hact (x : P) : act j (e x) = φ' x := by
      change ((μ.symm (orderSixteenMarkedCharacter j (e x)) : S) : A) = φ' x
      rw [he x]
      change ((μ.symm (μ (φS x)) : S) : A) = φ' x
      rw [μ.symm_apply_apply]
      rfl
    let m := SemidirectProduct.congr (φ₁ := φ') (φ₂ := act j)
      (MulEquiv.refl C) e fun x => by
        rw [hact]
        exact MulEquiv.ext fun _ => rfl
    exact ⟨j, (cls_eq_iff _ _).2 ⟨(f.trans m).symm⟩⟩
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range code)
    _ ≤ Nat.card (Fin 42) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 42 := Nat.card_fin 42

/-- At most seventy isomorphism classes have order one hundred twelve. -/
theorem g_one_hundred_twelve_le_seventy : g 112 ≤ 70 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let A := classesWith (HasNormalPrime 7) 112
  let B := classesWith HasNormalSylowTwo 112
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 112} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_one_hundred_twelve_sylow_or_dihedral_action hG with h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
    · obtain ⟨K, τ, σ, hK, hτ, hσ, hconj⟩ := h
      exact (no_dihedral_seven_action_on_eight hK hτ hσ hconj).elim
  have hA : A.ncard ≤ 42 := normal_seven_one_hundred_twelve_classes_le
  have hB : B.ncard ≤ 28 :=
    normal_sylow_two_one_hundred_twelve_classes_le.trans (Nat.mul_le_mul_left 2 g_sixteen_le_fourteen)
  have hfin : (A ∪ B).Finite :=
    (classesWith_finite (HasNormalPrime 7) 112).union (classesWith_finite HasNormalSylowTwo 112)
  exact (Set.ncard_le_ncard hsub hfin).trans
    ((Set.ncard_union_le A B).trans (Nat.add_le_add hA hB))

/-- The order-one-hundred-twelve count fits the pointwise budget of 252. -/
theorem g_one_hundred_twelve_le_two_hundred_fifty_two : g 112 ≤ 252 :=
  g_one_hundred_twelve_le_seventy.trans (by decide)

/-- info: 'Erdos1160.g_one_hundred_twelve_le_seventy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_twelve_le_seventy

/-- info: 'Erdos1160.g_one_hundred_twelve_le_two_hundred_fifty_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_twelve_le_two_hundred_fifty_two

end Erdos1160
