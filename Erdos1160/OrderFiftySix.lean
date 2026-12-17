module

public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.NormalPrime
public import Erdos1160.PrimeSylowElements
public import Erdos1160.OrderEight
public import Erdos1160.OrderEightPrimeActions

/-!
# Groups of order fifty-six

Eight Sylow seven subgroups leave at most eight elements of order other
than seven. These eight elements then form the unique Sylow two subgroup.
The semidirect product counts from the two normal Sylow cases give the bound.
-/

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

/-- At order fifty-six there is a normal Sylow subgroup of order seven or eight. -/
theorem order_fifty_six_has_normal_sylow (G : FiniteGrp.{0}) (hG : Nat.card G = 56) :
    HasNormalPrime 7 G ∨ HasNormalSylowTwo G := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q : Sylow 7 G := Classical.choice inferInstance
  have hQ : Nat.card Q = 7 ∧ Q.index = 8 :=
    sylow_card_index_of_card_eq_two_pow_mul_prime Q (by decide) (a := 3) hG
  have hle : Nat.card (Sylow 7 G) ≤ 8 :=
    Nat.le_of_dvd (by decide) (hQ.2 ▸ Q.card_dvd_index)
  have hmod := card_sylow_modEq_one (p := 7) (G := G)
  change Nat.card (Sylow 7 G) % 7 = 1 % 7 at hmod
  have hcases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by omega
  rcases hcases with h | h
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨Q, Q.normal_of_subsingleton, hQ.1⟩
  · let S : Set G := {g | orderOf g ≠ 7}
    have hS : S.ncard ≤ 8 := by
      rw [← Nat.card_coe_set_eq]
      exact card_orderOf_ne_seven_le_of_card_eq_fiftySix hG h
    have heq (P : Sylow 2 G) : ((P : Subgroup G) : Set G) = S := by
      have hP : Nat.card P = 8 :=
        (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 7) hG (by decide)).1
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ S.toFinite
      · intro x hx he
        have hd := (P : Subgroup G).orderOf_dvd_natCard hx
        rw [he, hP] at hd
        exact ((by decide : ¬ 7 ∣ 8) hd)
      · have hc : ((P : Subgroup G) : Set G).ncard = 8 := hP
        exact hc ▸ hS
    let : Subsingleton (Sylow 2 G) :=
      ⟨fun P P' => Sylow.ext (SetLike.coe_injective ((heq P).trans (heq P').symm))⟩
    let P : Sylow 2 G := Classical.choice inferInstance
    exact Or.inr ⟨P, P.normal_of_subsingleton⟩

private theorem split_of_normal_sylow_two_order_fifty_six {G : Type} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] (P : Sylow 2 G) (hG : Nat.card G = 56)
    (hn : (P : Subgroup G).Normal) :
    ∃ φ : Multiplicative (ZMod 7) →* MulAut P, Nonempty (G ≃* P ⋊[φ] Multiplicative (ZMod 7)) := by
  let : (P : Subgroup G).Normal := hn
  have hP : Nat.card P = 8 ∧ P.index = 7 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 7) hG (by decide)
  have hcop : Nat.Coprime (Nat.card P) P.index := by rw [hP.1, hP.2]; decide
  obtain ⟨K, hk⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hkcard : Nat.card K = 7 := hk.symm.index_eq_card.symm.trans hP.2
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let e : K ≃* Multiplicative (ZMod 7) := mulEquivOfPrimeCardEq hkcard (by simp)
  exact ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hk).symm.trans
    (SemidirectProduct.congr' (MulEquiv.refl P) e)⟩⟩

private theorem normal_sylow_two_fifty_six_classes_le : gWith HasNormalSylowTwo 56 ≤ 2 * g 8 := by
  classical
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 8}
  let : Fintype X := (classes_finite 8).fintype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hp (x : X) : Nat.card (P x) = 8 := x.property.choose_spec.1
  have hcls (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  let C := Multiplicative (ZMod 7)
  have hactions (x : X) := exists_seven_action_representatives (P x) (hp x)
  let ψ (x : X) := (hactions x).choose
  let (K : Type) [Group K] [Finite K] (φ : C →* MulAut K) : Finite (K ⋊[φ] C) :=
    Finite.of_equiv (K × C) SemidirectProduct.equivProd.symm
  let F (s : X × Bool) := cls (FiniteGrp.of (P s.1 ⋊[(if s.2 then ψ s.1 else 1)] C))
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsub : classesWith HasNormalSylowTwo 56 ⊆ Set.range F := by
    rintro _ ⟨G, ⟨hG, P₀, hP₀⟩, rfl⟩
    obtain ⟨φ, ⟨e⟩⟩ := split_of_normal_sylow_two_order_fifty_six P₀ hG hP₀
    let P' := FiniteGrp.of P₀
    have hP' : Nat.card P' = 8 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P₀ (a := 3) (k := 7) hG (by decide)).1
    let x : X := ⟨cls P', P', hP', rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff P' (P x)).mp (hcls x).symm
    let v := SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl C)
    let φ' : C →* MulAut (P x) := (MulAut.congr u).toMonoidHom.comp (φ.comp (MulEquiv.refl C).symm)
    obtain ⟨b, ⟨w⟩⟩ := (hactions x).choose_spec φ'
    exact ⟨⟨x, b⟩, (cls_eq_iff _ _).2 ⟨((e.trans v).trans w).symm⟩⟩
  calc
    gWith HasNormalSylowTwo 56 ≤ (Set.range F).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card (X × Bool) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 2 * g 8 := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm,
        Nat.card_coe_set_eq]
      rfl

/-- There are at most fifty isomorphism classes of groups of order fifty-six. -/
theorem g_fifty_six_le_fifty : g 56 ≤ 50 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let A := classesWith (HasNormalPrime 7) 56
  let B := classesWith HasNormalSylowTwo 56
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 56} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_fifty_six_has_normal_sylow G hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 40 :=
    (normal_prime_classes_le 7 8 (by decide)).trans (Nat.mul_le_mul_left 8 g_eight_le_five)
  have hB : B.ncard ≤ 10 :=
    normal_sylow_two_fifty_six_classes_le.trans (Nat.mul_le_mul_left 2 g_eight_le_five)
  have hfin : (A ∪ B).Finite :=
    (classesWith_finite (HasNormalPrime 7) 56).union (classesWith_finite HasNormalSylowTwo 56)
  exact (Set.ncard_le_ncard hsub hfin).trans
    ((Set.ncard_union_le A B).trans (Nat.add_le_add hA hB))

end Erdos1160

/-- info: 'Erdos1160.g_fifty_six_le_fifty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_fifty_six_le_fifty
