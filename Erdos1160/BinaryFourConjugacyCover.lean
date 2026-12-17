module

public import Erdos1160.BinarySwapOrbitCounts
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases

/-!
# A conjugacy cover in binary dimension four

Each representative is in companion form. The images of the cyclic seed
vectors determine a commuting automorphism. The resulting centralizer
upper bounds give disjoint orbits whose sizes exhaust the group.
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

abbrev BinaryFourSource := Fin 4 → ZMod 2

private abbrev V := BinaryFourSource
private abbrev A := AddAut V
private abbrev G := Multiplicative A

private def std (i : Fin 4) : V := Pi.single i 1

/-- The four coordinates of a vector stored as bits of a natural number. -/
def binaryFourWord (n : ℕ) : BinaryFourSource := fun j => if n.testBit j.val then 1 else 0

/-- The standard binary columns of the four-dimensional representatives. -/
def binaryFourColumns (i : Fin 14) : Fin 4 → BinaryFourSource :=
  fun j => binaryFourWord (![![2, 4, 8, 1], ![2, 4, 8, 3], ![2, 4, 8, 5], ![2, 4, 8, 7],
    ![2, 4, 8, 9], ![2, 4, 8, 11], ![2, 4, 8, 13], ![2, 4, 8, 15], ![2, 1, 8, 4],
    ![2, 3, 8, 12], ![2, 4, 1, 8], ![2, 4, 7, 8], ![2, 1, 4, 8], ![1, 2, 4, 8]] i j)

/-- Apply a binary matrix given by its standard basis columns. -/
def binaryFourApplyColumns (c : Fin 4 → BinaryFourSource) (x : BinaryFourSource) : BinaryFourSource :=
  ∑ j : Fin 4, x j • c j

/-- Apply a binary matrix as a linear map. -/
def binaryFourLinearColumns (c : Fin 4 → BinaryFourSource) :
    BinaryFourSource →ₗ[ZMod 2] BinaryFourSource where
  toFun := binaryFourApplyColumns c
  map_add' x y := by simp only [binaryFourApplyColumns, Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' a x := by simp only [binaryFourApplyColumns, Pi.smul_apply, smul_eq_mul, smul_sum, mul_smul, RingHom.id_apply]

private theorem apply_std (c : Fin 4 → V) (i : Fin 4) : binaryFourApplyColumns c (std i) = c i := by
  classical
  simp [binaryFourApplyColumns, std, Pi.single_apply, ite_smul]

private theorem source_injective (i : Fin 14) : Function.Injective (binaryFourLinearColumns (binaryFourColumns i)) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  change ∀ x : V, binaryFourApplyColumns (binaryFourColumns i) x = 0 → x = 0
  revert i
  decide +kernel

/-- Four-dimensional binary representatives, specified by their columns. -/
noncomputable def binaryFourRepresentative (i : Fin 14) : AddAut BinaryFourSource :=
  (LinearEquiv.ofBijective (binaryFourLinearColumns (binaryFourColumns i)) ⟨by exact source_injective i, by
    exact Finite.surjective_of_injective (source_injective i)⟩).toAddEquiv

theorem binaryFourRepresentative_apply (i : Fin 14) (x : BinaryFourSource) :
    binaryFourRepresentative i x = binaryFourApplyColumns (binaryFourColumns i) x := rfl

/-- Expected sizes of the fourteen conjugacy classes. -/
def binaryFourOrbitSize (i : Fin 14) : ℕ :=
  ![2520, 1344, 1680, 2880, 1344, 3360, 2880, 1344, 210, 112, 1120, 1260, 105, 1] i

private def stabCap (i : Fin 14) : ℕ :=
  ![8, 15, 12, 7, 15, 6, 7, 15, 96, 180, 18, 16, 192, 20160] i

private def seedCount (i : Fin 14) : ℕ := ![1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 4] i

private def seedPosition (i : Fin 14) (r : Fin (seedCount i)) : Fin 4 :=
  (![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 2, 0, 0], ![0, 2, 0, 0],
    ![0, 3, 0, 0], ![0, 3, 0, 0], ![0, 2, 3, 0], ![0, 1, 2, 3]] i) ⟨r, by
      have h : seedCount i ≤ 4 := by revert i; decide +kernel
      exact r.isLt.trans_le h⟩

private def blockCode (i : Fin 14) (j : Fin 4) : ℕ :=
  (![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 1],
    ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 1, 2], ![0, 1, 2, 3]] i) j

private def block (i : Fin 14) (j : Fin 4) : Fin (seedCount i) :=
  ⟨blockCode i j, by revert i j; decide +kernel⟩

private def offset (i : Fin 14) (j : Fin 4) : ℕ :=
  (![![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3],
    ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 0, 1], ![0, 1, 0, 1],
    ![0, 1, 2, 0], ![0, 1, 2, 0], ![0, 1, 0, 0], ![0, 0, 0, 0]] i) j

private theorem basis_iterate (i : Fin 14) (j : Fin 4) :
    ((binaryFourApplyColumns (binaryFourColumns i))^[offset i j]) (std (seedPosition i (block i j))) = std j := by
  revert i j
  decide +kernel

private def recovered (i : Fin 14) (s : Fin (seedCount i) → V) (j : Fin 4) : V :=
  ((binaryFourApplyColumns (binaryFourColumns i))^[offset i j]) (s (block i j))

private abbrev GoodCode (i : Fin 14) :=
  {s : Fin (seedCount i) → V //
    (∀ v : V, binaryFourApplyColumns (recovered i s) v = 0 → v = 0) ∧
    ∀ j : Fin 4,
      binaryFourApplyColumns (recovered i s) (binaryFourColumns i j) = binaryFourApplyColumns (binaryFourColumns i) (recovered i s j)}

private noncomputable abbrev Stab (i : Fin 14) :=
  MulAction.stabilizer (ConjAct G) (Multiplicative.ofAdd (binaryFourRepresentative i))

private abbrev underlying (f : ConjAct G) : A :=
  Multiplicative.toAdd (ConjAct.ofConjAct f)

private theorem code_injective (i : Fin 14) : Nat.card (Stab i) ≤ Nat.card (GoodCode i) := by
  let encode (f : Stab i) (r : Fin (seedCount i)) := underlying f.val (std (seedPosition i r))
  have hcomm (f : Stab i) : Function.Commute (underlying f.val) (binaryFourApplyColumns (binaryFourColumns i)) := by
    intro v
    have h := MulAction.mem_stabilizer_iff.mp f.property
    rw [ConjAct.smul_def, mul_inv_eq_iff_eq_mul] at h
    exact congrArg (fun t : G => Multiplicative.toAdd t v) h
  have hrecover (f : Stab i) (j : Fin 4) : recovered i (encode f) j = underlying f.val (std j) := by
    change ((binaryFourApplyColumns (binaryFourColumns i))^[offset i j])
      (underlying f.val (std (seedPosition i (block i j)))) = _
    rw [← (hcomm f).iterate_right (offset i j), basis_iterate]
  have hlin (f : Stab i) : binaryFourLinearColumns (recovered i (encode f)) =
      (underlying f.val).toAddMonoidHom.toZModLinearMap 2 := by
    apply (Pi.basisFun (ZMod 2) (Fin 4)).ext
    intro j
    rw [Pi.basisFun_apply]
    change binaryFourApplyColumns (recovered i (encode f)) (std j) = underlying f.val (std j)
    rw [apply_std, hrecover]
  let f (u : Stab i) : GoodCode i := ⟨encode u, by
    constructor
    · intro v hv
      change binaryFourLinearColumns (recovered i (encode u)) v = 0 at hv
      rw [hlin] at hv
      simpa using hv
    · intro j
      change binaryFourLinearColumns (recovered i (encode u)) (binaryFourColumns i j) = _
      rw [hlin, hrecover]
      change underlying u.val (binaryFourColumns i j) = _
      simpa only [apply_std] using hcomm u (std j)⟩
  apply Nat.card_le_card_of_injective f
  intro x y he
  have hxy : encode x = encode y := congrArg Subtype.val he
  apply Subtype.ext
  apply ConjAct.ofConjAct.injective
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro v
  rw [← show binaryFourLinearColumns (recovered i (encode x)) v = underlying x.val v from
    DFunLike.congr_fun (hlin x) v,
    ← show binaryFourLinearColumns (recovered i (encode y)) v = underlying y.val v from
      DFunLike.congr_fun (hlin y) v, hxy]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem code_card_le (i : Fin 13) :
    i ≠ 8 → i ≠ 12 → Fintype.card (GoodCode i.castSucc) ≤ stabCap i.castSucc := by
  fin_cases i <;> intro h8 h12 <;> first | contradiction | decide +kernel

private def evalMask (f : V → V) (m : ℕ) (v : V) : V :=
  ∑ j : Fin 5, if m.testBit j.val then (f^[j.val]) v else 0

private def distinguishingMask (j : Fin 6) : ℕ := ![3, 5, 7, 11, 19, 25] j

private def signatureTable (i : Fin 14) : Fin 6 → ℕ :=
  ![![2, 4, 1, 1, 1, 1], ![1, 1, 1, 1, 16, 1], ![1, 1, 4, 1, 1, 1],
    ![2, 2, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 16], ![2, 4, 4, 1, 1, 1],
    ![2, 2, 1, 8, 1, 1], ![1, 1, 1, 1, 1, 1], ![4, 16, 1, 1, 1, 1],
    ![1, 1, 16, 1, 1, 1], ![4, 4, 4, 1, 1, 1], ![4, 8, 1, 1, 1, 1],
    ![8, 16, 1, 1, 1, 1], ![16, 16, 1, 1, 1, 1]] i

private theorem source_signature (i : Fin 14) (j : Fin 6) :
    Nat.card {v : V // evalMask (binaryFourRepresentative i) (distinguishingMask j) v = 0} =
      signatureTable i j := by
  change Nat.card {v : V // evalMask (binaryFourApplyColumns (binaryFourColumns i)) (distinguishingMask j) v = 0} = _
  rw [Nat.card_eq_fintype_card]
  revert i j
  decide +kernel

private theorem signatureTable_injective : Function.Injective signatureTable := by
  unfold Function.Injective
  decide +kernel

private theorem evalMask_congr {f g : A} (a : A)
    (h : ∀ v, a (f v) = g (a v)) (m : ℕ) (v : V) :
    a (evalMask f m v) = evalMask g m (a v) := by
  have hiter (n : ℕ) : a ((f^[n]) v) = (g^[n]) (a v) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]
  change a.toAddMonoidHom (evalMask f m v) = _
  rw [evalMask, map_sum]
  apply sum_congr rfl
  intro j _
  split
  · exact hiter _
  · exact a.map_zero

private theorem representative_eq_of_conj (i j : Fin 14)
    (h : IsConj (Multiplicative.ofAdd (binaryFourRepresentative i))
      (Multiplicative.ofAdd (binaryFourRepresentative j))) : i = j := by
  rcases h with ⟨z, hz⟩
  let a : A := (z : G).toAdd
  have hF (v : V) : a (binaryFourRepresentative i v) = binaryFourRepresentative j (a v) :=
    congrArg (fun u : G => u.toAdd v) hz.eq
  apply signatureTable_injective
  funext q
  have hq (v : V) :
      evalMask (binaryFourRepresentative i) (distinguishingMask q) v = 0 ↔
        evalMask (binaryFourRepresentative j) (distinguishingMask q) (a v) = 0 := by
    rw [← evalMask_congr a hF]
    exact ⟨fun hv => by rw [hv, a.map_zero], fun hv => a.injective (hv.trans a.map_zero.symm)⟩
  rw [← source_signature i q, ← source_signature j q]
  exact Nat.card_congr (a.toEquiv.subtypeEquiv hq)

/-- The conjugacy class of one four-dimensional representative. -/
abbrev binaryFourOrbit (i : Fin 14) : Set (Multiplicative (AddAut BinaryFourSource)) :=
  MulAction.orbit (ConjAct (Multiplicative (AddAut BinaryFourSource)))
    (Multiplicative.ofAdd (binaryFourRepresentative i))

private theorem orbit_size_lower (i : Fin 14) : binaryFourOrbitSize i ≤ Nat.card (binaryFourOrbit i) := by
  refine Fin.lastCases ?_ ?_ i
  · change 1 ≤ Nat.card (binaryFourOrbit (Fin.last 13))
    let : Finite A := finite_addAut 4
    let : Nonempty (binaryFourOrbit (Fin.last 13)) :=
      ⟨⟨_, MulAction.mem_orbit_self _⟩⟩
    exact Nat.card_pos
  intro j
  by_cases hj8 : j = 8
  · subst j
    have he : binaryFourRepresentative (8 : Fin 13).castSucc = binaryPermAut binarySwapTwo := by
      apply AddEquiv.ext
      change ∀ v : V, binaryFourApplyColumns (binaryFourColumns 8) v = binaryPermAut binarySwapTwo v
      decide +kernel
    change 210 ≤ Nat.card (MulAction.orbit (ConjAct G)
      (Multiplicative.ofAdd (binaryFourRepresentative (8 : Fin 13).castSucc)))
    rw [he]
    exact card_binarySwapTwo_orbit_ge
  by_cases hj12 : j = 12
  · subst j
    have he : binaryFourRepresentative (12 : Fin 13).castSucc = binaryPermAut binarySwapOne := by
      apply AddEquiv.ext
      change ∀ v : V, binaryFourApplyColumns (binaryFourColumns 12) v = binaryPermAut binarySwapOne v
      decide +kernel
    change 105 ≤ Nat.card (MulAction.orbit (ConjAct G)
      (Multiplicative.ofAdd (binaryFourRepresentative (12 : Fin 13).castSucc)))
    rw [he]
    exact card_binarySwapOne_orbit_ge
  let i := j.castSucc
  have he : Nat.card (binaryFourOrbit i) * Nat.card (Stab i) = 20160 := by
    rw [← Nat.card_prod, Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup
      (ConjAct G) (Multiplicative.ofAdd (binaryFourRepresentative i)))]
    rw [Nat.card_congr (ConjAct.ofConjAct (G := G)).toEquiv,
      Nat.card_congr Multiplicative.toAdd, card_addAut_eq_glCard]
    decide +kernel
  have hc : Nat.card (Stab i) ≤ stabCap i :=
    (code_injective i).trans ((Nat.card_eq_fintype_card).trans_le (code_card_le j hj8 hj12))
  have h := Nat.mul_le_mul_left (Nat.card (binaryFourOrbit i)) hc
  rw [he] at h
  have hi : ∀ k : Fin 14, binaryFourOrbitSize k * stabCap k = 20160 := by decide +kernel
  have hpos : ∀ k : Fin 14, 0 < stabCap k := by decide +kernel
  rw [← hi i] at h
  exact Nat.le_of_mul_le_mul_right h (hpos i)

private theorem binaryFourOrbit_disjoint (i j : Fin 14) (hij : i ≠ j) :
    Disjoint (binaryFourOrbit i) (binaryFourOrbit j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hij (representative_eq_of_conj i j
    ((ConjAct.mem_orbit_conjAct.mp hx).symm.trans (ConjAct.mem_orbit_conjAct.mp hy)))

/-- Sum a function over the four-dimensional binary source automorphisms. -/
noncomputable def quadraticSourceFourSum (f : AddAut BinaryFourSource → ℕ) : ℕ := by
  let : Finite (AddAut BinaryFourSource) := finite_addAut 4
  let : Fintype (AddAut BinaryFourSource) := Fintype.ofFinite _
  exact ∑ a, f a

/-- A pointwise upper bound on each of the fourteen source classes sums with
the verified conjugacy class populations as its weights. -/
theorem binaryFour_sum_le_orbit_bound (f : AddAut BinaryFourSource → ℕ) (b : Fin 14 → ℕ)
    (h : ∀ i, ∀ a : Multiplicative (AddAut BinaryFourSource), a ∈ binaryFourOrbit i → f a.toAdd ≤ b i) :
    quadraticSourceFourSum f ≤ ∑ i : Fin 14, binaryFourOrbitSize i * b i := by
  classical
  let : Finite A := finite_addAut 4
  let : Fintype A := Fintype.ofFinite _
  let : Fintype G := Fintype.ofFinite _
  let O (i : Fin 14) := (binaryFourOrbit i).toFinset
  have hO (i : Fin 14) : #(O i) = Nat.card (binaryFourOrbit i) := by
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  have hD : (↑(univ : Finset (Fin 14)) : Set (Fin 14)).PairwiseDisjoint O := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact Set.disjoint_left.mp (binaryFourOrbit_disjoint i j hij)
      (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hx')
  have hfull : #(univ : Finset G) = 20160 := by
    rw [card_univ, ← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd,
      card_addAut_eq_glCard]
    decide +kernel
  have hpop : ∑ i : Fin 14, binaryFourOrbitSize i = 20160 := by decide +kernel
  have hcard : 20160 ≤ #((univ : Finset (Fin 14)).biUnion O) := by
    rw [card_biUnion hD, ← hpop]
    exact sum_le_sum fun i _ => (orbit_size_lower i).trans_eq (hO i).symm
  have hcover : (univ : Finset (Fin 14)).biUnion O = (univ : Finset G) :=
    eq_of_subset_of_card_le (subset_univ _) (hfull ▸ hcard)
  have hsize (i : Fin 14) : #(O i) ≤ binaryFourOrbitSize i := by
    have hsum := card_biUnion hD
    rw [hcover, hfull] at hsum
    by_contra! hi
    have hlt := sum_lt_sum (s := (univ : Finset (Fin 14)))
      (fun j _ => (orbit_size_lower j).trans_eq (hO j).symm) ⟨i, mem_univ i, hi⟩
    omega
  calc
    _ = ∑ a ∈ (univ : Finset (Fin 14)).biUnion O, f a.toAdd := by
      rw [hcover]
      unfold quadraticSourceFourSum
      exact Fintype.sum_equiv Multiplicative.ofAdd _ _ fun _ => rfl
    _ = ∑ i : Fin 14, ∑ a ∈ O i, f a.toAdd := sum_biUnion hD
    _ ≤ ∑ i : Fin 14, binaryFourOrbitSize i * b i := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _ ∈ O i, b i := sum_le_sum fun a ha => h i a (Set.mem_toFinset.mp ha)
        _ = #(O i) * b i := by rw [sum_const, nsmul_eq_mul]; rfl
        _ ≤ _ := Nat.mul_le_mul_right _ (hsize i)

end Erdos1160.Higman
