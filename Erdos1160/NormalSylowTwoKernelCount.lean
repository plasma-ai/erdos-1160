module

public import Erdos1160.OddPartThreeSylowSplitCount
public import Erdos1160.FrattiniSylowThree

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

/-- The specified predicate holds on a normal Sylow two-subgroup. -/
def HasNormalSylowTwoKernel (K : FiniteGrp.{0} → Prop) (G : FiniteGrp.{0}) : Prop :=
  ∃ P : Sylow 2 G, (P : Subgroup G).Normal ∧ K (FiniteGrp.of P)

/-- Bound split extension classes for a prescribed family of Sylow two-subgroups. -/
theorem normal_sylow_two_kernel_classes_le_of_sylow_three
    (K : FiniteGrp.{0} → Prop) (a B : ℕ)
    (hB : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a → K P →
      ∃ S : Sylow 3 (MulAut P), (Nat.card S.toSubgroup + 1) / 2 ≤ B) :
    gWith (HasNormalSylowTwoKernel K) (3 * 2 ^ a) ≤ B * gWith K (2 ^ a) := by
  classical
  let X := classesWith K (2 ^ a)
  let : Fintype X := (classesWith_finite K (2 ^ a)).fintype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hp (x : X) : Nat.card (P x) = 2 ^ a := x.property.choose_spec.1.1
  have hK (x : X) : K (P x) := x.property.choose_spec.1.2
  have hcls (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  choose S hsize using fun x : X => hB (P x) (hp x) (hK x)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let (x : X) : Finite (MulAut (P x)) :=
    Finite.of_injective (fun e : MulAut (P x) => (e : P x → P x)) DFunLike.coe_injective
  let (x : X) : Finite (Subgroup (S x).toSubgroup) :=
    Finite.of_injective (fun H : Subgroup (S x).toSubgroup => (H : Set (S x).toSubgroup))
      SetLike.coe_injective
  let C := Multiplicative (ZMod 3)
  have hC : Nat.card C = 3 := by simp [C]
  choose ψ hrep using fun x : X => exists_prime_action_representatives_in_sylow hC (S x)
  let A (x : X) := Option {H : Subgroup (S x).toSubgroup // Nat.card H = 3}
  let (H : Type) [Group H] [Finite H] (φ : C →* MulAut H) : Finite (H ⋊[φ] C) :=
    Finite.of_equiv (H × C) SemidirectProduct.equivProd.symm
  let F (s : Σ x : X, A x) := cls (FiniteGrp.of (P s.1 ⋊[ψ s.1 s.2] C))
  have hcover : classesWith (HasNormalSylowTwoKernel K) (3 * 2 ^ a) ⊆ Set.range F := by
    rintro _ ⟨G, ⟨hG, P₀, hP₀, hK₀⟩, rfl⟩
    obtain ⟨φ, ⟨e⟩⟩ := odd_part_three_split_of_normal_sylow_two P₀ hG hP₀
    let P' := FiniteGrp.of P₀
    have hP' : Nat.card P' = 2 ^ a := (sylow_two_order_and_index_of_card_three_mul P₀ hG).1
    let x : X := ⟨cls P', P', ⟨hP', hK₀⟩, rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff P' (P x)).mp (hcls x).symm
    let φ' := (MulAut.congr u).toMonoidHom.comp (φ.comp (MulEquiv.refl C).symm.toMonoidHom)
    let v := SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl C)
    obtain ⟨i, ⟨w⟩⟩ := hrep x φ'
    exact ⟨⟨x, i⟩, (cls_eq_iff _ _).2 ⟨((e.trans v).trans w).symm⟩⟩
  have hA (x : X) : Nat.card (A x) ≤ B := by
    change Nat.card (Option {H : Subgroup (S x).toSubgroup // Nat.card H = 3}) ≤ B
    rw [Finite.card_option]
    have hc := three_subgroups_card_bound (G := (S x).toSubgroup)
    have hBx := hsize x
    omega
  have hcard : Fintype.card X = gWith K (2 ^ a) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  calc
    gWith (HasNormalSylowTwoKernel K) (3 * 2 ^ a) ≤ (Set.range F).ncard :=
      Set.ncard_le_ncard hcover (Set.finite_range F)
    _ ≤ Nat.card (Σ x : X, A x) := by
      rw [← Set.image_univ, ← Set.ncard_univ]
      exact Set.ncard_image_le
    _ = ∑ x : X, Nat.card (A x) := Nat.card_sigma
    _ ≤ ∑ _ : X, B := Finset.sum_le_sum fun x _ => hA x
    _ = B * gWith K (2 ^ a) := by simp [hcard, mul_comm]

/-- The Frattini quotient bounds split extensions with kernels in a fixed rank range. -/
theorem normal_sylow_two_kernel_classes_le_of_frattini
    (K : FiniteGrp.{0} → Prop) (a B : ℕ)
    (hB : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a → K P →
      (3 ^ (Higman.glCard (Group.rank P)).factorization 3 + 1) / 2 ≤ B) :
    gWith (HasNormalSylowTwoKernel K) (3 * 2 ^ a) ≤ B * gWith K (2 ^ a) := by
  apply normal_sylow_two_kernel_classes_le_of_sylow_three
  intro P hP hK
  let S : Sylow 3 (MulAut P) := default
  have hS := Nat.le_of_dvd (by positivity)
    (card_sylow_three_mulAut_dvd_gl_three_part (IsPGroup.of_card hP) S)
  exact ⟨S, (Nat.div_le_div_right (Nat.add_le_add_right hS 1)).trans (hB P hP hK)⟩

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_kernel_classes_le_of_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_kernel_classes_le_of_frattini
