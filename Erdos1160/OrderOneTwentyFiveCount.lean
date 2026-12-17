module

public import Erdos1160.PrimeCubeCount
import all Erdos1160.PrimeCubeChart
import Erdos1160.AbelianCount
import Erdos1160.QuinaryFrattini
import Erdos1160.TwiceOddOrderCount

/-!
# Groups of order one hundred twenty-five

The nonabelian groups have a plane quotient by a central subgroup of order five.
A change of coordinates turns their power and commutator data into two models.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev Cyclic125 := Multiplicative (ZMod 125)

private abbrev Cyclic25Times5 := Multiplicative (ZMod 25) × Multiplicative (ZMod 5)

private abbrev ElementaryAbelian125 := Fin 3 → Multiplicative (ZMod 5)

private def castZMod {n m : ℕ} (h : n = m) :
    Multiplicative (ZMod n) ≃* Multiplicative (ZMod m) :=
  AddEquiv.toMultiplicative (ZMod.ringEquivCongr h).toAddEquiv

private theorem product_order_one_twenty_five (r : ℕ) (b : Fin r → ℕ)
    (hb : ∀ i, 1 ≤ b i) (hs : ∑ i, b i = 3) (hr : r ≤ 3) :
    let P := (i : Fin r) → Multiplicative (ZMod (5 ^ b i))
    Nonempty (P ≃* Cyclic125) ∨ Nonempty (P ≃* Cyclic25Times5) ∨
      Nonempty (P ≃* ElementaryAbelian125) := by
  dsimp only
  interval_cases r
  · simp at hs
  · left
    have h0 : b (0 : Fin 1) = 3 := by simpa using hs
    have hd : b (default : Fin 1) = 3 := by
      rw [show (default : Fin 1) = 0 from Subsingleton.elim _ _, h0]
    exact ⟨(MulEquiv.piUnique _).trans (castZMod (by rw [hd]; rfl))⟩
  · right
    left
    have hsum : b 0 + b 1 = 3 := by simpa only [Fin.sum_univ_two] using hs
    have h0 := hb 0
    have h1 := hb 1
    have hcases : (b 0 = 2 ∧ b 1 = 1) ∨ (b 0 = 1 ∧ b 1 = 2) := by omega
    let M (i : Fin 2) := Multiplicative (ZMod (5 ^ b i))
    let e : ((i : Fin 2) → M i) ≃* M 0 × M 1 :=
      { piFinTwoEquiv M with map_mul' := fun _ _ => rfl }
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨e.trans (MulEquiv.prodCongr
        (castZMod (by rw [h0]; rfl)) (castZMod (by rw [h1]; rfl)))⟩
    · let swap : M 0 × M 1 ≃* M 1 × M 0 := MulEquiv.prodComm
      exact ⟨e.trans (swap.trans (MulEquiv.prodCongr
        (castZMod (by rw [h1]; rfl)) (castZMod (by rw [h0]; rfl))))⟩
  · right
    right
    have hsum : b 0 + b 1 + b 2 = 3 := by simpa only [Fin.sum_univ_three] using hs
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    have hb1 (i : Fin 3) : b i = 1 := by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
        fin_cases i <;> decide
      rcases hi with rfl | rfl | rfl <;> omega
    exact ⟨MulEquiv.piCongrRight fun i => castZMod (by rw [hb1 i, pow_one])⟩

/-- An abelian group of order one hundred twenty-five is cyclic, mixed cyclic, or elementary abelian. -/
theorem abelian_order_one_twenty_five_models (G : FiniteGrp.{0})
    (hG : Nat.card G = 125) (hab : IsAbelian G) :
    Nonempty (G ≃* Multiplicative (ZMod 125)) ∨
      Nonempty (G ≃* (Multiplicative (ZMod 25) × Multiplicative (ZMod 5))) ∨
      Nonempty (G ≃* (Fin 3 → Multiplicative (ZMod 5))) := by
  classical
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hab }
  obtain ⟨ι, _, f, hf, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hprod : ∏ i, f i = 5 ^ 3 := by
    rw [show 5 ^ 3 = 125 from rfl, ← hG, Nat.card_congr e.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : NeZero (f i) := ⟨by have := hf i; omega⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hpow : ∀ i, ∃ a ≤ 3, f i = 5 ^ a := fun i =>
    (Nat.dvd_prime_pow Nat.prime_five).1 (hprod ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i))
  choose a _ hfa using hpow
  have ha (i : ι) : 1 ≤ a i := by
    by_contra! hi
    have hz : a i = 0 := by omega
    have h := hf i
    rw [hfa i, hz, pow_zero] at h
    omega
  have hs : ∑ i, a i = 3 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 5)
    change 5 ^ (∑ i, a i) = 5 ^ 3
    rw [← Finset.prod_pow_eq_pow_sum]
    simpa only [← hfa] using hprod
  have hr : Fintype.card ι ≤ 3 := by
    rw [← hs, ← Finset.card_univ]
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => ha i)
  let σ := Fintype.equivFin ι
  let b (j : Fin (Fintype.card ι)) := a (σ.symm j)
  have hbs : ∑ j, b j = 3 :=
    (Fintype.sum_equiv σ a b (by intro i; simp [b])).symm.trans hs
  let reindex : ((i : ι) → Multiplicative (ZMod (f i))) ≃*
      ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (f (σ.symm j)))) :=
    { Equiv.piCongrLeft' (fun i => Multiplicative (ZMod (f i))) σ with
      map_mul' := fun _ _ => rfl }
  let recast : ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (f (σ.symm j)))) ≃*
      ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (5 ^ b j))) :=
    MulEquiv.piCongrRight fun j => castZMod (hfa (σ.symm j))
  let e' := e.trans (reindex.trans recast)
  rcases product_order_one_twenty_five _ b (fun i => ha (σ.symm i)) hbs hr with
    hC | hD | hE
  · obtain ⟨eC⟩ := hC
    exact Or.inl ⟨e'.trans eC⟩
  · obtain ⟨eD⟩ := hD
    exact Or.inr (Or.inl ⟨e'.trans eD⟩)
  · obtain ⟨eE⟩ := hE
    exact Or.inr (Or.inr ⟨e'.trans eE⟩)

private theorem gWith_abelian_one_twenty_five_le : gWith IsAbelian 125 ≤ 3 := by
  classical
  let C := FiniteGrp.of Cyclic125
  let D := FiniteGrp.of Cyclic25Times5
  let E := FiniteGrp.of ElementaryAbelian125
  have hcover : classesWith IsAbelian 125 ⊆ {cls C, cls D, cls E} := by
    rintro _ ⟨G, ⟨hG, hab⟩, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, cls_eq_iff]
    exact abelian_order_one_twenty_five_models G hG hab
  exact (Set.ncard_le_ncard hcover
    ((Set.finite_singleton _).insert _ |>.insert _)).trans
    ((Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans_eq (by simp)) _))

private abbrev FiveCoordinates := Fin 5 × Fin 5 × Fin 5

private abbrev fiveProduct := primeCubeProduct (by decide : 0 < 5)

private def fivePow (a b c : Fin 5) (u : FiveCoordinates) : ℕ → FiveCoordinates
  | 0 => (0, 0, 0)
  | n + 1 => fiveProduct a b c (fivePow a b c u n) u

private def normalizedFirst (a b : Fin 5) : FiveCoordinates :=
  if a = 0 ∧ b ≠ 0 then (0, 1, 0) else (1, 0, 0)

private def inverseFive (a : Fin 5) : Fin 5 :=
  if a = 2 then 3 else if a = 3 then 2 else a

private def normalizedSecond (a b c : Fin 5) : FiveCoordinates :=
  let t := -b * inverseFive c
  let r := a * inverseFive c
  if a = 0 then
    if b = 0 then (0, 1, 0) else (t, 0, 0)
  else
    (t, r, 0)

private def normalizedCentralExponent (a b c : Fin 5) : Fin 5 :=
  if a = 0 then (if b = 0 then c else b) else a

private def normalizedThird (a b c : Fin 5) : FiveCoordinates :=
  (0, 0, normalizedCentralExponent a b c)

private def normalizedParameter (a b : Fin 5) : Fin 2 :=
  if a = 0 ∧ b = 0 then 0 else 1

private def normalizedWord (a b c : Fin 5) (u : FiveCoordinates) : FiveCoordinates :=
  fiveProduct a b c
    (fiveProduct a b c
      (fivePow a b c (normalizedFirst a b) u.1.val)
      (fivePow a b c (normalizedSecond a b c) u.2.1.val))
    (fivePow a b c (normalizedThird a b c) u.2.2.val)

private def normalizedWordInverse (a b c : Fin 5) (u : FiveCoordinates) : FiveCoordinates :=
  let v := normalizedSecond a b c
  let t := v.1
  let r := v.2.1
  let i := u.1
  let j := u.2.1
  let (x, y) := if a = 0 then
    (if b = 0 then (i, j) else (j, i * inverseFive t))
    else (i - t * (j * inverseFive r), j * inverseFive r)
  let w := normalizedWord a b c (x, y, 0)
  let z := (u.2.2 - w.2.2) * inverseFive (normalizedCentralExponent a b c)
  (x, y, z)

private theorem normalized_relations : ∀ a b c : Fin 5, c ≠ 0 →
    let u := normalizedFirst a b
    let v := normalizedSecond a b c
    let w := normalizedThird a b c
    fivePow a b c w 5 = (0, 0, 0) ∧
    fivePow a b c u 5 = fivePow a b c w (normalizedParameter a b : ℕ) ∧
    fivePow a b c v 5 = (0, 0, 0) ∧
    fiveProduct a b c v u = fiveProduct a b c (fiveProduct a b c w u) v := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem normalized_left_inverse : ∀ a b c : Fin 5, c ≠ 0 →
    Function.LeftInverse (normalizedWordInverse a b c) (normalizedWord a b c) := by
  decide +kernel

private theorem PrimeCubeChart.fivePow_apply {G : Type*} [Group G] {a b c : Fin 5}
    (S : PrimeCubeChart 5 a b c G) (u : FiveCoordinates) (n : ℕ) :
    primeCubeWord S.x S.y S.z (fivePow a b c u n) = primeCubeWord S.x S.y S.z u ^ n := by
  induction n with
  | zero => simp [fivePow, primeCubeWord]
  | succ n ih =>
    rw [fivePow, ← S.word_product (by decide), ih, pow_succ]

private theorem order125_normalized_chart {G : Type*} [Group G] {a b c : Fin 5}
    (S : PrimeCubeChart 5 a b c G) (hc : c ≠ 0) :
    ∃ k : Fin 2, Nonempty (PrimeCubeChart 5 ⟨k, k.isLt.trans (by decide)⟩ 0 1 G) := by
  let e := primeCubeWord (p := 5) S.x S.y S.z
  have hmul (u v : FiveCoordinates) : e (fiveProduct a b c u v) = e u * e v :=
    (S.word_product (by decide) u v).symm
  have hpow (u : FiveCoordinates) (n : ℕ) : e (fivePow a b c u n) = e u ^ n :=
    S.fivePow_apply u n
  have hone : e (0, 0, 0) = 1 := by simp [e, primeCubeWord]
  let u := normalizedFirst a b
  let v := normalizedSecond a b c
  let w := normalizedThird a b c
  have hcentral (t : G) : Commute (e w) t := by
    simpa [e, w, normalizedThird, primeCubeWord] using
      (S.central t).pow_left (normalizedCentralExponent a b c : ℕ)
  obtain ⟨hz, hx, hy, hxy⟩ := normalized_relations a b c hc
  let k := normalizedParameter a b
  refine ⟨k, ⟨⟨e u, e v, e w, hcentral, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · simpa only [hpow, hone] using congrArg e hz
  · simpa only [hpow] using congrArg e hx
  · simpa only [hpow, hone, Fin.val_zero, pow_zero] using congrArg e hy
  · simpa only [hmul, Fin.val_one, pow_one] using congrArg e hxy
  · have he : primeCubeWord (p := 5) (e u) (e v) (e w) =
        e ∘ normalizedWord a b c := by
      funext t
      simp only [Function.comp_apply, normalizedWord, hmul, hpow, primeCubeWord, u, v, w]
    rw [he]
    exact S.bijective.comp (Finite.injective_iff_bijective.mp (normalized_left_inverse a b c hc).injective)

private theorem PrimeCubeChart.isMulCommutative_of_zero {G : Type*} [Group G] {a b : Fin 5}
    (S : PrimeCubeChart 5 a b 0 G) : IsMulCommutative G := by
  have hxy : Commute S.x S.y := by
    simpa only [Commute, SemiconjBy, Fin.val_zero, pow_zero, one_mul] using S.exchange.symm
  refine ⟨⟨fun g h => ?_⟩⟩
  obtain ⟨⟨i, j, k⟩, rfl⟩ := S.bijective.surjective g
  obtain ⟨⟨i', j', k'⟩, rfl⟩ := S.bijective.surjective h
  change Commute (S.x ^ (i : ℕ) * S.y ^ (j : ℕ) * S.z ^ (k : ℕ))
    (S.x ^ (i' : ℕ) * S.y ^ (j' : ℕ) * S.z ^ (k' : ℕ))
  have hx := (((Commute.refl S.x).pow_pow (i : ℕ) (i' : ℕ)).mul_right
    (hxy.pow_pow _ (j' : ℕ))).mul_right ((S.central (S.x ^ (i : ℕ))).symm.pow_right (k' : ℕ))
  have hy := ((hxy.symm.pow_pow (j : ℕ) (i' : ℕ)).mul_right
    ((Commute.refl S.y).pow_pow _ (j' : ℕ))).mul_right
      ((S.central (S.y ^ (j : ℕ))).symm.pow_right (k' : ℕ))
  exact (hx.mul_left hy).mul_left ((S.central _).pow_left _)

private theorem order125_chart_exists {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 125) (hnc : ¬ IsMulCommutative G) :
    ∃ k : Fin 2, Nonempty (PrimeCubeChart 5 ⟨k, k.isLt.trans (by decide)⟩ 0 1 G) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨Z, hcenter, hZ, hQ⟩ := exists_central_prime_square_quotient Nat.prime_five hG
  let : Z.Normal := Subgroup.normal_of_le_center hcenter
  rcases mulEquiv_prime_square_models Nat.prime_five hQ with he | he
  · obtain ⟨e⟩ := he
    let f := QuotientGroup.mk' Z
    let : IsCyclic (G ⧸ Z) := e.isCyclic.mpr inferInstance
    have hf : f.ker ≤ Subgroup.center G := (QuotientGroup.ker_mk' Z).symm ▸ hcenter
    exact (hnc (f.isMulCommutative_of_isCyclic_of_ker_le_center hf)).elim
  obtain ⟨e⟩ := he
  let f := e.toMonoidHom.comp (QuotientGroup.mk' Z)
  have hf := e.surjective.comp (QuotientGroup.mk'_surjective Z)
  have hker : f.ker = Z := by
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  obtain ⟨a, b, c, ⟨S⟩⟩ := hasPrimeCubeChart_of_elementary_quotient hG f hf
    (hker.symm ▸ hZ) (hker.symm ▸ hcenter)
  have hc : c ≠ 0 := fun h => by subst c; exact hnc S.isMulCommutative_of_zero
  exact order125_normalized_chart S hc

private theorem gWith_nonabelian_one_twenty_five_le : gWith (fun G => ¬ IsAbelian G) 125 ≤ 2 := by
  classical
  let X := classesWith (fun G => ¬ IsAbelian G) 125
  have hrep (x : X) : ∃ (G : FiniteGrp.{0}) (k : Fin 2),
      Nonempty (PrimeCubeChart 5 ⟨k, k.isLt.trans (by decide)⟩ 0 1 G) ∧ cls G = x.val := by
    obtain ⟨G, ⟨hG, hnc⟩, hcls⟩ := x.property
    obtain ⟨k, hk⟩ := order125_chart_exists hG (fun h => hnc h.is_comm.comm)
    exact ⟨G, k, hk, hcls⟩
  choose G code hchart hcls using hrep
  have hinj : Function.Injective code := by
    intro x y h
    have hs : Nonempty (PrimeCubeChart 5 ⟨code y, (code y).isLt.trans (by decide)⟩ 0 1 (G x)) :=
      h ▸ hchart x
    obtain ⟨S⟩ := hs
    obtain ⟨T⟩ := hchart y
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).mpr
      (S.mulEquiv (by decide) T)).trans (hcls y)))
  exact (Nat.card_le_card_of_injective code hinj).trans (by simp)

/-- At most five classes have order one hundred twenty-five. -/
theorem g_one_hundred_twenty_five_le_five : g 125 ≤ 5 := by
  rw [g_eq_abelian_add_nonabelian]
  exact Nat.add_le_add gWith_abelian_one_twenty_five_le gWith_nonabelian_one_twenty_five_le

/-- The five kernel classes and their involutive actions bound the order-250 count. -/
theorem g_two_hundred_fifty_le_640 : g 250 ≤ 640 := by
  let K₀ := FiniteGrp.of (Multiplicative (ZMod 125))
  have hK₀ : Nat.card K₀ = 125 := by
    change Nat.card (Multiplicative (ZMod 125)) = 125
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have h := g_two_mul_odd_le_of_sylow_with_exception (k := 125) (B := 128) (E := 0)
    (by decide) K₀ hK₀ (fun K hK => by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let S : Sylow 2 (MulAut K) := Classical.choice inferInstance
      have hS : Nat.card {a : S // a ^ 2 = 1} ≤ 128 :=
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
          (card_sylow_two_mulAut_order_one_hundred_twenty_five_le hK S)
      exact ⟨S, hS, fun _ => hS⟩)
  exact h.trans (by simpa using Nat.mul_le_mul_left 128 g_one_hundred_twenty_five_le_five)

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_twenty_five_le_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_twenty_five_le_five

/-- info: 'Erdos1160.g_two_hundred_fifty_le_640' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_fifty_le_640
