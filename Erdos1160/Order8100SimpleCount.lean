module

public import Erdos1160.Order8100CosetData
public import Erdos1160.PrimeOrderPermutationInventory
import Erdos1160.OrderEightyOneCount
import Erdos1160.Order2268SubgroupAlphabet

public section

open Finset Equiv Subgroup MulAction
namespace Erdos1160.SeedThirteen

private theorem sigma_le {I : Type*} [Finite I] (F : I → Type*) [∀ i, Finite (F i)]
    {b : ℕ} (h : ∀ i, Nat.card (F i) ≤ b) : Nat.card (Sigma F) ≤ Nat.card I * b := by
  let := Fintype.ofFinite I
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  calc
    ∑ i, Nat.card (F i) ≤ ∑ _i : I, b := Finset.sum_le_sum fun i _ => h i
    _ = Fintype.card I * b := by simp

open Order8100
private theorem card_mover {A : Type} [Group A] [Finite A] (d : CosetData A) :
    Nat.card d.Mover ≤ Nat.card {z : Perm (Fin d.degree) // orderOf z = 5} := by
  classical
  by_cases hn : Nonempty d.Mover
  swap
  · let : IsEmpty d.Mover := not_nonempty_iff.mp hn
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  let e := (Finite.equivFin d.Space).trans (finCongr hn.some.property.2)
  let f (t : d.Mover) : {z : Perm (Fin d.degree) // orderOf z = 5} :=
    ⟨e.permCongrHom t.val, (orderOf_injective e.permCongrHom.toMonoidHom e.permCongrHom.injective t.val).trans t.property.1⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (e.permCongrHom.injective (congrArg Subtype.val h)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem card_codes (A : Type) [Group A] [Finite A] (hA : Nat.card A = 81) :
    Nat.card (Σ d : CosetData A, d.Mover) ≤ 81 * 14662555575762335280624 + 136 ^ 2 * 1425925698624 := by
  classical
  let B := Fin 2 → {H : Subgroup A // Nat.card H = 9}
  let : Finite (Subgroup A) := Finite.of_injective (fun H : Subgroup A => (H : Set A)) SetLike.coe_injective
  have h27 : Nat.card {z : Perm (Fin 27) // orderOf z = 5} ≤ 14662555575762335280624 := by
    have h := card_prime_order_permutations_le_type_sum (d := 27) Nat.prime_five
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  have h18 : Nat.card {z : Perm (Fin 18) // orderOf z = 5} ≤ 1425925698624 := by
    have h := card_prime_order_permutations_le_type_sum (d := 18) Nat.prime_five
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  have hB : Nat.card B ≤ 136 ^ 2 := by
    rw [Nat.card_fun, Nat.card_fin]
    exact Nat.pow_le_pow_left (card_order_nine_subgroups_of_order_eighty_one_le hA) 2
  rw [Nat.card_congr (Equiv.sumSigmaDistrib fun d : CosetData A => d.Mover), Nat.card_sum]
  exact Nat.add_le_add
    ((sigma_le _ (fun a : A => (card_mover (.inl a : CosetData A)).trans h27)).trans_eq (by rw [hA]))
    ((sigma_le _ (fun b : B => (card_mover (.inr b : CosetData A)).trans h18)).trans (Nat.mul_le_mul_right _ hB))

theorem gWith_order8100_simple_le : gWith (fun G => IsSimpleGroup G) 8100 ≤ 17815005420160063192200720 := by
  classical
  let C := cls '' {G : FiniteGrp.{0} | Nat.card G = 81}
  let : Finite C := (classes_finite 81).to_subtype
  have hrep (c : C) : ∃ R : FiniteGrp.{0}, Nat.card R = 81 ∧ cls R = c.val := c.property
  let A (c : C) := (hrep c).choose
  let (c : C) : Finite (Subgroup (A c)) := Finite.of_injective
    (fun H : Subgroup (A c) => (H : Set (A c))) SetLike.coe_injective
  let I := Σ c : C, Σ d : CosetData (A c), d.Mover
  let model (i : I) := FiniteGrp.of ↥((toPermHom (A i.1) i.2.1.Space).range ⊔ zpowers i.2.2.val)
  have hsub : classesWith (fun G => IsSimpleGroup G) 8100 ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG, hs⟩, rfl⟩
    let : IsSimpleGroup G := hs
    let T : Sylow 3 G := default
    let c : C := ⟨cls (FiniteGrp.of T), FiniteGrp.of T, Order8100.three_card hG T, rfl⟩
    obtain ⟨m⟩ := (cls_eq_iff _ _).mp (hrep c).choose_spec.2
    change A c ≃* T at m
    obtain ⟨d,t,he⟩ := CosetData.exists_model hG T m
    exact ⟨⟨c,d,t⟩, ((cls_eq_iff G _).mpr he).symm⟩
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ Nat.card C * (81 * 14662555575762335280624 + 136 ^ 2 * 1425925698624) :=
      sigma_le _ fun c => card_codes (A c) (hrep c).choose_spec.1
    _ ≤ 15 * (81 * 14662555575762335280624 + 136 ^ 2 * 1425925698624) :=
      Nat.mul_le_mul_right _ (show Nat.card C ≤ 15 from g_eighty_one_le_15)
    _ = _ := by decide

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.gWith_order8100_simple_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.gWith_order8100_simple_le
