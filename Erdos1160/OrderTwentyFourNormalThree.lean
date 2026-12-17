module

public import Erdos1160.NormalPrime
public import Erdos1160.OrderEight
import Erdos1160.SylowCore
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Actions on a normal subgroup of order three

The square of every element lies in the kernel of an action on a group of
order three. For a group of order eight with a nontrivial square this
bounds the number of actions by four.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem card_aut_three : Nat.card (MulAut (CyclicPrime 3)) = 2 := by
  have h : Nat.card (CyclicPrime 3) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [IsCyclic.card_mulAut, h]
  decide

private theorem card_actions_on_three_le_four_of_square_ne_one {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 8) {x : G} (hx : x ^ 2 ≠ 1) :
    Nat.card (G →* MulAut (CyclicPrime 3)) ≤ 4 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 3) => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] : Finite (D →* MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun φ : D →* MulAut (CyclicPrime 3) => (φ : D → MulAut (CyclicPrime 3))) DFunLike.coe_injective
  let K := Subgroup.normalClosure (Subgroup.zpowers (x ^ 2) : Set G)
  have hxK : x ^ 2 ∈ K := Subgroup.subset_normalClosure (Subgroup.mem_zpowers _)
  have hK : 2 ≤ Nat.card K := by
    by_contra! h
    let : Subsingleton K := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact hx (congrArg Subtype.val (Subsingleton.elim (⟨x ^ 2, hxK⟩ : K) 1))
  have hQ : Nat.card (G ⧸ K) ≤ 4 := by
    have hm := Nat.mul_le_mul_right K.index hK
    rw [K.card_mul_index, hG, K.index_eq_card] at hm
    omega
  have hkill (φ : G →* MulAut (CyclicPrime 3)) : K ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    rw [SetLike.coe_subset_coe, Subgroup.zpowers_le, MonoidHom.mem_ker, map_pow]
    apply orderOf_dvd_iff_pow_eq_one.mp
    simpa only [card_aut_three] using orderOf_dvd_natCard (φ x)
  let lift (φ : G →* MulAut (CyclicPrime 3)) := QuotientGroup.lift K φ (hkill φ)
  have hinj : Function.Injective lift := by
    intro f h he
    apply MonoidHom.ext
    intro y
    exact DFunLike.congr_fun he ((QuotientGroup.mk' K) y)
  exact (Nat.card_le_card_of_injective lift hinj).trans ((card_actions_on_prime_le 3 (G ⧸ K)).trans hQ)

private abbrev Three := CyclicPrime 3
private abbrev Eight := Multiplicative (ZMod 8)
private abbrev FourTwo := Multiplicative (ZMod 4 × ZMod 2)
private abbrev ElementaryEight := Multiplicative (Fin 3 → ZMod 2)

private theorem card_actions_on_three_le_two_of_cyclic {G : Type} [Group G] [Finite G]
    [IsCyclic G] : Nat.card (G →* MulAut Three) ≤ 2 := by
  let : Finite (MulAut Three) := Finite.of_injective
    (fun e : MulAut Three => (e : Three → Three)) DFunLike.coe_injective
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  rw [← card_aut_three]
  exact Nat.card_le_card_of_injective (fun f : G →* MulAut Three => f x) fun f h he =>
    (MonoidHom.eq_iff_eq_on_generator (fun y => by rw [hx]; exact Subgroup.mem_top y) f h).mpr he

/-- The normal Sylow three subgroups give at most twenty-two classes at order twenty-four. -/
theorem normal_three_twenty_four_classes_le : gWith HasNormalThree 24 ≤ 22 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut Three) := Finite.of_injective
    (fun e : MulAut Three => (e : Three → Three)) DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] : Finite (D →* MulAut Three) := Finite.of_injective
    (fun φ : D →* MulAut Three => (φ : D → MulAut Three)) DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] (φ : D →* MulAut Three) : Finite (Three ⋊[φ] D) :=
    Finite.of_equiv (Three × D) SemidirectProduct.equivProd.symm
  let M := (Eight →* MulAut Three) ⊕ (FourTwo →* MulAut Three) ⊕
    (ElementaryEight →* MulAut Three) ⊕ (DihedralGroup 4 →* MulAut Three) ⊕
    (QuaternionGroup 2 →* MulAut Three)
  let model : M → FiniteGrp.{0} := fun m =>
    match m with
    | Sum.inl φ => FiniteGrp.of (Three ⋊[φ] Eight)
    | Sum.inr (Sum.inl φ) => FiniteGrp.of (Three ⋊[φ] FourTwo)
    | Sum.inr (Sum.inr (Sum.inl φ)) => FiniteGrp.of (Three ⋊[φ] ElementaryEight)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl φ))) => FiniteGrp.of (Three ⋊[φ] (DihedralGroup 4))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr φ))) => FiniteGrp.of (Three ⋊[φ] (QuaternionGroup 2))
  have hcover : classesWith HasNormalThree 24 ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG, N, hNor, hN⟩, rfl⟩
    let : N.Normal := hNor
    let P : Sylow 2 G := Classical.choice inferInstance
    have hP : Nat.card P = 8 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 3) hG (by decide)).1
    have hThree : Nat.card Three = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    let e := mulEquivOfPrimeCardEq hN hThree
    have hc : N.IsComplement' (P : Subgroup G) :=
      Subgroup.isComplement'_of_coprime (by rw [hN, hP, hG]) (by rw [hN, hP]; decide)
    let f := SemidirectProduct.mulEquivSubgroup hc
    rcases order_eight_models P hP with j | j | j | j | j <;> obtain ⟨j⟩ := j
    · exact ⟨Sum.inl _, ((cls_eq_iff G _).mpr ⟨f.symm.trans (SemidirectProduct.congr' e j)⟩).symm⟩
    · exact ⟨Sum.inr (Sum.inl _), ((cls_eq_iff G _).mpr ⟨f.symm.trans (SemidirectProduct.congr' e j)⟩).symm⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl _)),
        ((cls_eq_iff G _).mpr ⟨f.symm.trans (SemidirectProduct.congr' e j)⟩).symm⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl _))),
        ((cls_eq_iff G _).mpr ⟨f.symm.trans (SemidirectProduct.congr' e j)⟩).symm⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr _))),
        ((cls_eq_iff G _).mpr ⟨f.symm.trans (SemidirectProduct.congr' e j)⟩).symm⟩
  have h8 : Nat.card (Eight →* MulAut (CyclicPrime 3)) ≤ 2 :=
    card_actions_on_three_le_two_of_cyclic
  have h42 := card_actions_on_three_le_four_of_square_ne_one (G := FourTwo)
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod])
    (x := Multiplicative.ofAdd (1, 0)) (by decide +kernel)
  have he := card_actions_on_prime_le 3 ElementaryEight
  have heCard : Nat.card ElementaryEight = 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    decide
  rw [heCard] at he
  have hd := card_actions_on_three_le_four_of_square_ne_one (G := DihedralGroup 4)
    DihedralGroup.nat_card (x := DihedralGroup.r 1) (by decide +kernel)
  have hq := card_actions_on_three_le_four_of_square_ne_one (G := QuaternionGroup 2)
    (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]) (x := QuaternionGroup.a 1) (by decide +kernel)
  change (classesWith HasNormalThree 24).ncard ≤ 22
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card M := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ 22 := by simp only [M, Nat.card_sum, Three]; omega

/-- info: 'Erdos1160.normal_three_twenty_four_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_three_twenty_four_classes_le

end Erdos1160
