module

public import Erdos1160.Classes
public import Erdos1160.OddPartThreeCore
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

/-- A finite group has a normal Sylow two-subgroup. -/
def HasNormalSylowTwo (G : FiniteGrp.{0}) : Prop :=
  ∃ P : Sylow 2 G, (P : Subgroup G).Normal

/-- An action of the cyclic group of order three is determined by the image
of a generator, whose cube must be the identity. -/
theorem card_three_actions_le {P : Type*} [Group P] [Finite P] :
    Nat.card (Multiplicative (ZMod 3) →* MulAut P) ≤ Nat.card {e : MulAut P // e ^ 3 = 1} := by
  let C := Multiplicative (ZMod 3)
  have hc : Nat.card C = 3 := by simp [C]
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨z, hz⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_of_prime_card hc)
  have hgen (x : C) : x ∈ Subgroup.zpowers z := by rw [hz]; exact Subgroup.mem_top x
  have hz3 : z ^ 3 = 1 := by simpa only [hc] using (pow_card_eq_one' (x := z))
  let f (φ : C →* MulAut P) : {e : MulAut P // e ^ 3 = 1} :=
    ⟨φ z, by rw [← map_pow, hz3, map_one]⟩
  exact Nat.card_le_card_of_injective f fun φ ψ h =>
    (MonoidHom.eq_iff_eq_on_generator hgen φ ψ).2 (congrArg Subtype.val h)

private theorem split_of_normal_sylow_two_prime {G : Type*} [Group G] [Finite G] {p a : ℕ}
    [Fact p.Prime] (P : Sylow 2 G) (hp2 : p ≠ 2)
    (hP : Nat.card P = 2 ^ a ∧ P.index = p) (hn : (P : Subgroup G).Normal) :
    ∃ φ : Multiplicative (ZMod p) →* MulAut P, Nonempty (G ≃* P ⋊[φ] Multiplicative (ZMod p)) := by
  let : (P : Subgroup G).Normal := hn
  have hcop : Nat.Coprime (Nat.card P) P.index := by
    rw [hP.1, hP.2]
    exact (Nat.coprime_two_left.mpr ((Fact.out : p.Prime).odd_of_ne_two hp2)).pow_left _
  obtain ⟨K, hk⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hkcard : Nat.card K = p := hk.symm.index_eq_card.symm.trans hP.2
  let e : K ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hkcard (by simp)
  exact ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hk).symm.trans
    (SemidirectProduct.congr' (MulEquiv.refl P) e)⟩⟩

/-- A family of action representatives of size at most `B` for each Sylow two-subgroup
bounds the split family. -/
theorem normal_sylow_two_prime_classes_le_of_representatives (p a B : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2)
    (hB : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a →
      ∃ A : Type, ∃ _ : Finite A,
        ∃ ψ : A → (Multiplicative (ZMod p) →* MulAut P),
          Nat.card A ≤ B ∧ ∀ φ : Multiplicative (ZMod p) →* MulAut P, ∃ i,
            Nonempty (P ⋊[φ] Multiplicative (ZMod p) ≃* P ⋊[ψ i] Multiplicative (ZMod p))) :
    gWith HasNormalSylowTwo (p * 2 ^ a) ≤ B * g (2 ^ a) := by
  classical
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ a}
  let : Fintype X := (classes_finite (2 ^ a)).fintype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hp (x : X) : Nat.card (P x) = 2 ^ a := x.property.choose_spec.1
  have hcls (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  let C := Multiplicative (ZMod p)
  choose A hfin ψ hsize hrep using fun x : X => hB (P x) (hp x)
  let (x : X) : Finite (A x) := hfin x
  let (K : Type) [Group K] [Finite K] (φ : C →* MulAut K) : Finite (K ⋊[φ] C) :=
    Finite.of_equiv (K × C) SemidirectProduct.equivProd.symm
  let F (s : Σ x : X, A x) := cls (FiniteGrp.of (P s.1 ⋊[ψ s.1 s.2] C))
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hsub : classesWith HasNormalSylowTwo (p * 2 ^ a) ⊆ Set.range F := by
    rintro _ ⟨G, ⟨hG, P₀, hP₀⟩, rfl⟩
    have hp₀ : Nat.card P₀ = 2 ^ a ∧ P₀.index = p :=
      sylow_card_index_of_card_eq_prime_pow_mul P₀ (hG.trans (mul_comm _ _))
        ((Fact.out : p.Prime).odd_of_ne_two hp2).not_two_dvd_nat
    obtain ⟨φ, ⟨e⟩⟩ := split_of_normal_sylow_two_prime P₀ hp2 hp₀ hP₀
    let P' := FiniteGrp.of P₀
    have hP' : Nat.card P' = 2 ^ a := hp₀.1
    let x : X := ⟨cls P', P', hP', rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff P' (P x)).mp (hcls x).symm
    let φ' := (MulAut.congr u).toMonoidHom.comp (φ.comp (MulEquiv.refl C).symm.toMonoidHom)
    let v := SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl C)
    obtain ⟨i, ⟨w⟩⟩ := hrep x φ'
    exact ⟨⟨x, i⟩, (cls_eq_iff _ _).2 ⟨((e.trans v).trans w).symm⟩⟩
  have hcard : Fintype.card X = g (2 ^ a) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  calc
    gWith HasNormalSylowTwo (p * 2 ^ a) ≤ (Set.range F).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card (Σ x : X, A x) := by
      rw [← Set.image_univ, ← Set.ncard_univ]
      exact Set.ncard_image_le
    _ = ∑ x : X, Nat.card (A x) := Nat.card_sigma
    _ ≤ ∑ _ : X, B := Finset.sum_le_sum fun x _ => hsize x
    _ = B * g (2 ^ a) := by simp [hcard, mul_comm]

/-- A family of action representatives of size at most `B` for each Sylow two-subgroup
bounds the split family. -/
theorem normal_sylow_two_three_classes_le_of_representatives (a B : ℕ)
    (hB : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a →
      ∃ A : Type, ∃ _ : Finite A,
        ∃ ψ : A → (Multiplicative (ZMod 3) →* MulAut P),
          Nat.card A ≤ B ∧ ∀ φ : Multiplicative (ZMod 3) →* MulAut P, ∃ i,
            Nonempty (P ⋊[φ] Multiplicative (ZMod 3) ≃* P ⋊[ψ i] Multiplicative (ZMod 3))) :
    gWith HasNormalSylowTwo (3 * 2 ^ a) ≤ B * g (2 ^ a) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact normal_sylow_two_prime_classes_le_of_representatives 3 a B (by decide) hB

/-- A uniform bound on the number of elements with cube equal to one in the
automorphism groups of the Sylow two-subgroups bounds the split family. -/
theorem normal_sylow_two_three_classes_le (a B : ℕ)
    (hB : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a → Nat.card {e : MulAut P // e ^ 3 = 1} ≤ B) :
    gWith HasNormalSylowTwo (3 * 2 ^ a) ≤ B * g (2 ^ a) := by
  apply normal_sylow_two_three_classes_le_of_representatives a B
  intro P hP
  let C := Multiplicative (ZMod 3)
  let : Finite (MulAut P) := Finite.of_injective (fun e : MulAut P => (e : P → P))
    DFunLike.coe_injective
  let : Finite (C →* MulAut P) := Finite.of_injective (fun φ : C →* MulAut P => (φ : C → MulAut P))
    DFunLike.coe_injective
  exact ⟨C →* MulAut P, inferInstance, id, card_three_actions_le.trans (hB P hP),
    fun φ => ⟨φ, ⟨MulEquiv.refl _⟩⟩⟩

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_three_classes_le_of_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_three_classes_le_of_representatives

/-- info: 'Erdos1160.normal_sylow_two_three_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_three_classes_le
