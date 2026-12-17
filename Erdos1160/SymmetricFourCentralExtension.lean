module

public import Erdos1160.Classes
public import Mathlib.Data.Finite.Perm
import Erdos1160.TwoThreeFourPresentation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Two parameters for central extensions of the symmetric group on four letters

Lift a transposition and a three-cycle from a generating pair, and choose the
three-cycle lift to have cube one. The square of the first lift and the fourth
power of their product each lie in the kernel of order two.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

private inductive LiftGenerator where
  | two | three | kernel
  deriving DecidableEq

private def liftedRelator (a b : Bool) (i : Fin 6) : FreeGroup LiftGenerator :=
  let x := FreeGroup.of LiftGenerator.two
  let y := FreeGroup.of LiftGenerator.three
  let z := FreeGroup.of LiftGenerator.kernel
  ![z ^ 2, x * z * (z * x)⁻¹, y * z * (z * y)⁻¹, x ^ 2 * (z ^ a.toNat)⁻¹,
    y ^ 3, (x * y) ^ 4 * (z ^ b.toNat)⁻¹] i

private abbrev LiftGroup (a b : Bool) := PresentedGroup (Set.range (liftedRelator a b))

private theorem liftGroup_relations (a b : Bool) :
    let x : LiftGroup a b := PresentedGroup.of LiftGenerator.two
    let y : LiftGroup a b := PresentedGroup.of LiftGenerator.three
    let z : LiftGroup a b := PresentedGroup.of LiftGenerator.kernel
    z ^ 2 = 1 ∧ x * z = z * x ∧ y * z = z * y ∧
      x ^ 2 = z ^ a.toNat ∧ y ^ 3 = 1 ∧ (x * y) ^ 4 = z ^ b.toNat := by
  dsimp only
  have h (i : Fin 6) : PresentedGroup.mk (Set.range (liftedRelator a b)) (liftedRelator a b i) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_range_self i)
  refine ⟨?_, eq_of_mul_inv_eq_one ?_, eq_of_mul_inv_eq_one ?_, eq_of_mul_inv_eq_one ?_,
    ?_, eq_of_mul_inv_eq_one ?_⟩
  · simpa [liftedRelator, PresentedGroup.of] using h 0
  · simpa [liftedRelator, PresentedGroup.of] using h 1
  · simpa [liftedRelator, PresentedGroup.of] using h 2
  · simpa [liftedRelator, PresentedGroup.of] using h 3
  · simpa [liftedRelator, PresentedGroup.of] using h 4
  · simpa [liftedRelator, PresentedGroup.of] using h 5

private def twoPermutation : Perm (Fin 4) := swap 2 3
private def threePermutation : Perm (Fin 4) := swap 0 1 * swap 1 2

private def generatorWords : Fin 24 → List Bool :=
  ![[], [false], [true], [false, true], [true, false], [true, true],
    [false, true, false], [false, true, true], [true, false, true], [true, true, false],
    [false, true, false, true], [false, true, true, false], [true, false, true, false],
    [true, false, true, true], [true, true, false, true], [false, true, false, true, false],
    [false, true, false, true, true], [false, true, true, false, true],
    [true, false, true, true, false], [true, true, false, true, false],
    [false, true, false, true, true, false], [false, true, true, false, true, false],
    [true, false, true, true, false, true], [false, true, false, true, true, false, true]]

private theorem generatorWords_cover (g : Perm (Fin 4)) :
    ∃ i : Fin 24, ((generatorWords i).map (fun b => if b then threePermutation else twoPermutation)).prod = g := by
  exact (by decide +kernel : ∀ g : Perm (Fin 4), ∃ i : Fin 24,
    ((generatorWords i).map (fun b => if b then threePermutation else twoPermutation)).prod = g) g

private theorem twoPermutation_sq : twoPermutation ^ 2 = 1 := by decide +kernel
private theorem threePermutation_cube : threePermutation ^ 3 = 1 := by decide +kernel
private theorem two_mul_threePermutation_fourth : (twoPermutation * threePermutation) ^ 4 = 1 := by decide +kernel

private theorem liftGroup_card_le (a b : Bool) :
    Finite (LiftGroup a b) ∧ Nat.card (LiftGroup a b) ≤ 48 := by
  classical
  let G := LiftGroup a b
  let x : G := PresentedGroup.of LiftGenerator.two
  let y : G := PresentedGroup.of LiftGenerator.three
  let z : G := PresentedGroup.of LiftGenerator.kernel
  obtain ⟨hz, hxz, hyz, hx, hy, hxy⟩ := liftGroup_relations a b
  let L := Subgroup.zpowers z
  have hcentralizer : Subgroup.centralizer ({z} : Set G) = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of (Set.range (liftedRelator a b)), Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    cases g
    · exact hxz
    · exact hyz
    · rfl
  have hzcenter : z ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g =>
    Subgroup.mem_centralizer_singleton_iff.mp (hcentralizer ▸ Subgroup.mem_top g)
  let : L.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hzcenter)
  have hzk : (QuotientGroup.mk' L) z = 1 := (QuotientGroup.eq_one_iff (N := L) z).mpr (Subgroup.mem_zpowers z)
  let q := QuotientGroup.mk' L
  let H := Subgroup.closure ({q x, q y} : Set (G ⧸ L))
  have hgen : H = ⊤ := by
    have hcomap : H.comap q = ⊤ := by
      rw [eq_top_iff, ← PresentedGroup.closure_range_of (Set.range (liftedRelator a b)), Subgroup.closure_le]
      rintro _ ⟨g, rfl⟩
      change q (PresentedGroup.of g) ∈ H
      cases g
      · change q x ∈ H
        exact Subgroup.subset_closure (by simp)
      · change q y ∈ H
        exact Subgroup.subset_closure (by simp)
      · change q z ∈ H
        rw [hzk]
        exact H.one_mem
    rw [eq_top_iff]
    intro u _
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective L u
    exact show v ∈ H.comap q from hcomap ▸ Subgroup.mem_top v
  have hqx : q x ^ 2 = 1 := by rw [← map_pow, hx, map_pow, hzk, one_pow]
  have hqy : q y ^ 3 = 1 := by rw [← map_pow, hy, map_one]
  have hqxy : (q x * q y) ^ 4 = 1 := by rw [← map_mul, ← map_pow, hxy, map_pow, hzk, one_pow]
  obtain ⟨hfinite, hcard⟩ := finite_and_card_le_of_two_three_four (q x) (q y) hqx hqy hqxy hgen
  let : Finite (G ⧸ L) := hfinite
  have hdz : orderOf z ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hz
  have hLcard : Nat.card L ≤ 2 := (Nat.card_zpowers z).le.trans (Nat.le_of_dvd (by decide) hdz)
  have hLpos : Nat.card L ≠ 0 := by
    rw [Nat.card_zpowers]
    intro h
    rw [h] at hdz
    norm_num at hdz
  let : Finite L := Nat.finite_of_card_ne_zero hLpos
  let : Finite G := Finite.of_equiv ((G ⧸ L) × L) (Subgroup.groupEquivQuotientProdSubgroup (s := L)).symm
  refine ⟨inferInstanceAs (Finite G), ?_⟩
  change Nat.card G ≤ 48
  rw [← L.card_mul_index, L.index_eq_card]
  exact Nat.mul_le_mul hLcard hcard

private theorem repr_liftGroup {G : Type} [Group G] [Finite G]
    (f : G →* Perm (Fin 4)) (hf : Function.Surjective f) (hcard : Nat.card f.ker = 2) :
    ∃ a b : Bool, ∃ φ : LiftGroup a b →* G, Function.Surjective φ := by
  classical
  obtain ⟨z, hzne, hzunique⟩ := (Nat.card_eq_two_iff' (1 : f.ker)).mp hcard
  have hzne' : (z : G) ≠ 1 := fun h => hzne (Subtype.ext h)
  have hz : f (z : G) = 1 := MonoidHom.mem_ker.mp z.property
  have hzpow : (z : G) ^ 2 = 1 := by
    have hp := pow_card_eq_one' (x := z)
    rw [hcard] at hp
    exact congrArg Subtype.val hp
  have hker_cases (v : G) (hv : f v = 1) : v = 1 ∨ v = z := by
    by_cases hv1 : v = 1
    · exact Or.inl hv1
    · exact Or.inr (congrArg Subtype.val (hzunique ⟨v, hv⟩ (fun h => hv1 (congrArg Subtype.val h))))
  have hzcomm (g : G) : Commute g (z : G) := by
    have hk : f (g * z * g⁻¹) = 1 := by simp [hz]
    rcases hker_cases _ hk with h | h
    · have h' : (z : G) = 1 := by
        calc
          (z : G) = g⁻¹ * (g * z * g⁻¹) * g := by group
          _ = 1 := by simp only [h, mul_one, inv_mul_cancel]
      exact (hzne' h').elim
    · exact (mul_inv_eq_iff_eq_mul.mp h : g * (z : G) = z * g)
  obtain ⟨x, hx⟩ := hf twoPermutation
  obtain ⟨y₀, hy₀⟩ := hf threePermutation
  have hy₀ker : f (y₀ ^ 3) = 1 := by rw [map_pow, hy₀, threePermutation_cube]
  have hyexists : ∃ y : G, f y = threePermutation ∧ y ^ 3 = 1 := by
    rcases hker_cases _ hy₀ker with h | h
    · exact ⟨y₀, hy₀, h⟩
    · refine ⟨y₀ * z, by rw [map_mul, hy₀, hz, mul_one], ?_⟩
      rw [(hzcomm y₀).mul_pow, h, pow_succ, hzpow, one_mul]
      simpa [pow_two] using hzpow
  obtain ⟨y, hy, hypow⟩ := hyexists
  have hxker : f (x ^ 2) = 1 := by rw [map_pow, hx, twoPermutation_sq]
  have hxyker : f ((x * y) ^ 4) = 1 := by rw [map_pow, map_mul, hx, hy, two_mul_threePermutation_fourth]
  have hcode (v : G) (hv : f v = 1) : ∃ c : Bool, v = (z : G) ^ c.toNat := by
    rcases hker_cases v hv with h | h
    · exact ⟨false, by simpa using h⟩
    · exact ⟨true, by simpa using h⟩
  obtain ⟨a, hxa⟩ := hcode _ hxker
  obtain ⟨b, hxyb⟩ := hcode _ hxyker
  let eval : LiftGenerator → G := fun g => match g with
    | .two => x
    | .three => y
    | .kernel => z
  have hrels : ∀ r ∈ Set.range (liftedRelator a b), FreeGroup.lift eval r = 1 := by
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [liftedRelator, eval, hzpow, (hzcomm x).eq, (hzcomm y).eq, hxa, hypow, hxyb]
  let φ : LiftGroup a b →* G := PresentedGroup.toGroup hrels
  refine ⟨a, b, φ, ?_⟩
  have hxr : x ∈ φ.range := ⟨PresentedGroup.of LiftGenerator.two, PresentedGroup.toGroup.of hrels⟩
  have hyr : y ∈ φ.range := ⟨PresentedGroup.of LiftGenerator.three, PresentedGroup.toGroup.of hrels⟩
  have hzr : (z : G) ∈ φ.range := ⟨PresentedGroup.of LiftGenerator.kernel, PresentedGroup.toGroup.of hrels⟩
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  intro g _
  obtain ⟨i, hi⟩ := generatorWords_cover (f g)
  let w := ((generatorWords i).map (fun j => if j then y else x)).prod
  have hw : f w = f g := by
    rw [show w = _ from rfl, map_list_prod, List.map_map, ← hi]
    apply congrArg List.prod
    apply List.map_congr_left
    intro j _
    cases j <;> simp [hx, hy]
  have hwr : w ∈ φ.range := by
    apply Subgroup.list_prod_mem
    intro e he
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    cases j <;> simpa
  have hgk : f (g * w⁻¹) = 1 := by rw [map_mul, map_inv, hw, mul_inv_cancel]
  have hgkr : g * w⁻¹ ∈ φ.range := by
    rcases hker_cases _ hgk with h | h
    · rw [h]; exact φ.range.one_mem
    · rwa [h]
  simpa only [inv_mul_cancel_right] using φ.range.mul_mem hgkr hwr

/-- A quotient isomorphic to the symmetric group on four letters whose kernel
has order two. -/
def HasSymmetricFourQuotientWithKernelTwo (G : FiniteGrp.{0}) : Prop :=
  ∃ f : G →* Perm (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 2

/-- At most four isomorphism classes of groups of order forty-eight have a
quotient isomorphic to the symmetric group on four letters. -/
theorem symmetric_four_quotient_classes_le :
    gWith HasSymmetricFourQuotientWithKernelTwo 48 ≤ 4 := by
  classical
  let model (c : Bool × Bool) : FiniteGrp.{0} :=
    have : Finite (LiftGroup c.1 c.2) := (liftGroup_card_le c.1 c.2).1
    FiniteGrp.of (LiftGroup c.1 c.2)
  have hcover : classesWith HasSymmetricFourQuotientWithKernelTwo 48 ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, ⟨hG, f, hf, hcard⟩, rfl⟩
    obtain ⟨a, b, φ, hφ⟩ := repr_liftGroup f hf hcard
    obtain ⟨hFinite, hle⟩ := liftGroup_card_le a b
    let : Finite (LiftGroup a b) := hFinite
    let : Fintype (LiftGroup a b) := Fintype.ofFinite _
    let : Fintype G := Fintype.ofFinite _
    have hge := Nat.card_le_card_of_surjective φ hφ
    have hsize : Fintype.card (LiftGroup a b) = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      omega
    let e := MulEquiv.ofBijective φ ((Fintype.bijective_iff_surjective_and_card φ).2 ⟨hφ, hsize⟩)
    exact ⟨(a, b), (cls_eq_iff (model (a, b)) G).2 ⟨e⟩⟩
  change (classesWith HasSymmetricFourQuotientWithKernelTwo 48).ncard ≤ 4
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (Bool × Bool) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 4 := by rw [Nat.card_prod, Nat.card_eq_fintype_card]; decide

/-- info: 'Erdos1160.symmetric_four_quotient_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symmetric_four_quotient_classes_le

end Erdos1160
