module

public import Erdos1160.RankFiveMixedSixteenInversionNormalize
import Erdos1160.RankFiveMixedSixteenParityObstruction
import all Erdos1160.RankFiveMixedSixteenParityObstruction
import Erdos1160.BinaryActionFour
import Erdos1160.ElementaryBinaryWordChart

/-!
# Marking action images that fix the elementary coordinates

Once the elementary coordinates are fixed, the automorphism image is a binary
space of functionals on the parity coordinate and the two elementary coordinates.
Changing the kernel coordinates reduces these images to five prescribed bases.
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "Q₅" => RankFiveInversionBinaryQuotient

local instance topMarkingKernelFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × (Fin 2 → ZMod 2)))
local instance topMarkingKernelDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × (Fin 2 → ZMod 2)))

def topMarkingBit (n k : ℕ) : ZMod 2 :=
  if n.testBit k then 1 else 0

def topMarkingRead (i : Fin 8) (a : N₁₆) : ZMod 2 :=
  topMarkingBit i.val 0 * inversionSixteenParity a +
    topMarkingBit i.val 1 * a.toAdd.2 0 + topMarkingBit i.val 2 * a.toAdd.2 1

def topMarkingMap (i : Fin 8) (a : N₁₆) : N₁₆ :=
  Multiplicative.ofAdd (a.toAdd.1 + 2 * ((topMarkingRead i a).val : ZMod 4), a.toAdd.2)

/-- The eight automorphisms that fix the elementary coordinates pointwise. -/
def topMarkingAut (i : Fin 8) : MulAut N₁₆ where
  toFun := topMarkingMap i
  invFun := topMarkingMap i
  left_inv := (by decide +kernel : ∀ (j : Fin 8) (a : N₁₆), topMarkingMap j (topMarkingMap j a) = a) i
  right_inv := (by decide +kernel : ∀ (j : Fin 8) (a : N₁₆), topMarkingMap j (topMarkingMap j a) = a) i
  map_mul' := (by decide +kernel : ∀ (j : Fin 8) (a b : N₁₆),
    topMarkingMap j (a * b) = topMarkingMap j a * topMarkingMap j b) i

private theorem topMarkingAut_zero : topMarkingAut 0 = 1 :=
  MulEquiv.ext (by decide +kernel : ∀ a : N₁₆, topMarkingMap 0 a = a)

private theorem topMarkingAut_mul (i j : Fin 8) :
    topMarkingAut (i ^^^ j) = topMarkingAut i * topMarkingAut j :=
  MulEquiv.ext ((by decide +kernel : ∀ (k l : Fin 8) (a : N₁₆),
    topMarkingMap (k ^^^ l) a = topMarkingMap k (topMarkingMap l a)) i j)

private def topMarkingGenerator (i : Fin 3) : N₁₆ :=
  ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, ![1, 0]),
    Multiplicative.ofAdd (0, ![0, 1])] i

private theorem topMarkingAut_injective : Function.Injective topMarkingAut := by
  intro i j h
  have e (k : Fin 3) : topMarkingMap i (topMarkingGenerator k) =
      topMarkingMap j (topMarkingGenerator k) :=
    congrArg (fun f : MulAut N₁₆ => f (topMarkingGenerator k)) h
  exact (by decide +kernel : ∀ (a b : Fin 8),
    (∀ k : Fin 3, topMarkingMap a (topMarkingGenerator k) =
      topMarkingMap b (topMarkingGenerator k)) → a = b) i j e

private theorem topMarkingGenerator_represent (a : N₁₆) :
    topMarkingGenerator 0 ^ a.toAdd.1.val *
      topMarkingGenerator 1 ^ (a.toAdd.2 0).val *
      topMarkingGenerator 2 ^ (a.toAdd.2 1).val = a :=
  (by decide +kernel : ∀ a : N₁₆,
    topMarkingGenerator 0 ^ a.toAdd.1.val * topMarkingGenerator 1 ^ (a.toAdd.2 0).val *
      topMarkingGenerator 2 ^ (a.toAdd.2 1).val = a) a

private theorem topMarkingAut_exists (f : MulAut N₁₆)
    (hf : ∀ a, (f a).toAdd.2 = a.toAdd.2) : ∃ k, f = topMarkingAut k := by
  have hpar (a : N₁₆) : inversionSixteenParity (f a) = inversionSixteenParity a :=
    congrArg Multiplicative.toAdd (automorphism_preserves_parity f a)
  have h : ∀ a b c : N₁₆,
      inversionSixteenParity a = 1 → a.toAdd.2 = 0 →
      inversionSixteenParity b = 0 → b.toAdd.2 = ![1, 0] →
      inversionSixteenParity c = 0 → c.toAdd.2 = ![0, 1] →
      ∃ k : Fin 8, topMarkingMap k (topMarkingGenerator 0) = a ∧
        topMarkingMap k (topMarkingGenerator 1) = b ∧ topMarkingMap k (topMarkingGenerator 2) = c := by
    decide +kernel
  obtain ⟨k, h₀, h₁, h₂⟩ := h (f (topMarkingGenerator 0)) (f (topMarkingGenerator 1))
    (f (topMarkingGenerator 2)) ((hpar _).trans (by decide +kernel)) (hf _)
    ((hpar _).trans (by decide +kernel)) (hf _)
    ((hpar _).trans (by decide +kernel)) (hf _)
  refine ⟨k, MulEquiv.ext fun a => ?_⟩
  rw [← topMarkingGenerator_represent a]
  simp only [map_mul, map_pow]
  rw [show (topMarkingAut k) (topMarkingGenerator 0) = f (topMarkingGenerator 0) from h₀,
    show (topMarkingAut k) (topMarkingGenerator 1) = f (topMarkingGenerator 1) from h₁,
    show (topMarkingAut k) (topMarkingGenerator 2) = f (topMarkingGenerator 2) from h₂]

private def topMarkingVec (i : Fin 4) : Fin 2 → ZMod 2 :=
  ![topMarkingBit i.val 0, topMarkingBit i.val 1]

private def topMarkingFrame (k : Fin 24) (a : N₁₆) : N₁₆ :=
  let i := Fin.ofNat 6 k.val
  let v := topMarkingVec (Fin.ofNat 4 (k.val / 6))
  let c₀ := topMarkingVec (![1, 1, 2, 2, 3, 3] i)
  let c₁ := topMarkingVec (![2, 3, 1, 3, 1, 2] i)
  Multiplicative.ofAdd (a.toAdd.1, a.toAdd.2 0 • c₀ + a.toAdd.2 1 • c₁ + inversionSixteenParity a • v)

private noncomputable def topMarkingFrameAut (k : Fin 24) : MulAut N₁₆ :=
  { Equiv.ofBijective (topMarkingFrame k) ((by
      decide +kernel : ∀ j : Fin 24, Function.Bijective (topMarkingFrame j)) k) with
    map_mul' := (by decide +kernel : ∀ (j : Fin 24) (a b : N₁₆),
      topMarkingFrame j (a * b) = topMarkingFrame j a * topMarkingFrame j b) k }

private def topMarkingPullback (k : Fin 24) (i : Fin 8) : Fin 8 :=
  Fin.ofNat 8 (topMarkingRead i (topMarkingFrame k (topMarkingGenerator 0))).val |||
    Fin.ofNat 8 (2 * (topMarkingRead i (topMarkingFrame k (topMarkingGenerator 1))).val) |||
    Fin.ofNat 8 (4 * (topMarkingRead i (topMarkingFrame k (topMarkingGenerator 2))).val)

private theorem topMarkingPullback_surjective (k : Fin 24) :
    Function.Surjective (topMarkingPullback k) :=
  (by decide +kernel : ∀ j : Fin 24, Function.Surjective (topMarkingPullback j)) k

private theorem topMarkingFrame_comm (k : Fin 24) (i : Fin 8) (a : N₁₆) :
    topMarkingAut i (topMarkingFrameAut k a) =
      topMarkingFrameAut k (topMarkingAut (topMarkingPullback k i) a) :=
  (by decide +kernel : ∀ (k : Fin 24) (i : Fin 8) (a : N₁₆),
    topMarkingMap i (topMarkingFrame k a) =
      topMarkingFrame k (topMarkingMap (topMarkingPullback k i) a)) k i a

/-- Canonical basis rows for the five action images in the trivial projected case. -/
def topMarkingRow (j : Fin 5) (i : Fin 5) : Fin 8 :=
  (![![1, 0, 0, 0, 0], ![2, 0, 0, 0, 0], ![2, 1, 0, 0, 0], ![2, 4, 0, 0, 0],
    ![2, 4, 1, 0, 0]] : Fin 5 → Fin 5 → Fin 8) j i

private def topMarkingRank (j : Fin 5) : ℕ := (![1, 1, 2, 2, 3] : Fin 5 → ℕ) j

private abbrev TopMarkingDomain (j : Fin 5) :=
  Multiplicative (Fin (topMarkingRank j) → ZMod 2)

private local instance topMarkingDomainFintype (j : Fin 5) : Fintype (TopMarkingDomain j) :=
  inferInstanceAs (Fintype (Fin (topMarkingRank j) → ZMod 2))
private local instance topMarkingDomainDecidableEq (j : Fin 5) : DecidableEq (TopMarkingDomain j) :=
  inferInstanceAs (DecidableEq (Fin (topMarkingRank j) → ZMod 2))

private def topMarkingComponent (j : Fin 5) (v : TopMarkingDomain j) (i : Fin 5) : Fin 8 :=
  if h : i.val < topMarkingRank j then if v.toAdd ⟨i.val, h⟩ = 1 then topMarkingRow j i else 0 else 0

private def topMarkingRowValue (j : Fin 5) (v : TopMarkingDomain j) : Fin 8 :=
  topMarkingComponent j v 0 ^^^ (topMarkingComponent j v 1 ^^^ topMarkingComponent j v 2)

private def topMarkingRowHom (j : Fin 5) : TopMarkingDomain j →* MulAut N₁₆ where
  toFun v := topMarkingAut (topMarkingRowValue j v)
  map_one' := by
    have h := (by decide +kernel : ∀ r : Fin 5, topMarkingRowValue r 1 = 0) j
    change topMarkingAut (topMarkingRowValue j 1) = 1
    rw [h, topMarkingAut_zero]
  map_mul' v w := by
    have h := (by decide +kernel : ∀ (r : Fin 5) (a b : TopMarkingDomain r),
      topMarkingRowValue r (a * b) = topMarkingRowValue r a ^^^ topMarkingRowValue r b) j v w
    change topMarkingAut (topMarkingRowValue j (v * w)) =
      topMarkingAut (topMarkingRowValue j v) * topMarkingAut (topMarkingRowValue j w)
    rw [h, topMarkingAut_mul]

private theorem topMarkingRowHom_injective (j : Fin 5) :
    Function.Injective (topMarkingRowHom j) := by
  intro v w h
  exact (by decide +kernel : ∀ (r : Fin 5) (a b : TopMarkingDomain r),
    topMarkingRowValue r a = topMarkingRowValue r b → a = b) j v w (topMarkingAut_injective h)

private def topMarkingMask (b : Fin 8 → Bool) : ℕ :=
    (if b 0 then 1 else 0) + (if b 1 then 2 else 0) +
    (if b 2 then 4 else 0) + (if b 3 then 8 else 0) +
    (if b 4 then 16 else 0) + (if b 5 then 32 else 0) +
    (if b 6 then 64 else 0) + (if b 7 then 128 else 0)

private def topMarkingTable (b : Fin 8 → Bool) : Fin 24 × Fin 5 :=
  match topMarkingMask b with
  | 3 => (0, 0)
  | 5 => (0, 1)
  | 9 => (6, 1)
  | 15 => (0, 2)
  | 17 => (2, 1)
  | 33 => (14, 1)
  | 51 => (2, 2)
  | 65 => (1, 1)
  | 85 => (0, 3)
  | 105 => (18, 3)
  | 129 => (7, 1)
  | 153 => (6, 3)
  | 165 => (12, 3)
  | 195 => (1, 2)
  | 255 => (0, 4)
  | _ => (0, 0)

private def topMarkingMember (j : Fin 5) (i : Fin 8) : Bool :=
  (![3, 5, 15, 85, 255] : Fin 5 → ℕ) j |>.testBit i.val

private theorem topMarkingMember_iff (j : Fin 5) (i : Fin 8) :
    topMarkingMember j i = true ↔ ∃ v : TopMarkingDomain j, topMarkingRowValue j v = i :=
  (by decide +kernel : ∀ (r : Fin 5) (t : Fin 8), topMarkingMember r t = true ↔
    ∃ v : TopMarkingDomain r, topMarkingRowValue r v = t) j i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem topMarkingImageTable_check :
    ∀ b : Fin 8 → Bool, b 0 = true → (∃ t, t ≠ 0 ∧ b t = true) →
      (∀ i j, b i = true → b j = true → b (i ^^^ j) = true) →
      ∀ t, b t = topMarkingMember (topMarkingTable b).2 (topMarkingPullback (topMarkingTable b).1 t) := by
  decide +kernel

private theorem topMarkingRank_le_five : ∀ j : Fin 5, topMarkingRank j ≤ 5 := by
  decide +kernel

private theorem topMarkingRow_basis (j : Fin 5) (hDim : topMarkingRank j ≤ 5) (i : Fin 5) :
    topMarkingRowValue j (Multiplicative.ofAdd (fun k : Fin (topMarkingRank j) =>
      (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2) (Fin.castLE hDim k))) = topMarkingRow j i :=
  (by decide +kernel : ∀ (r : Fin 5) (a : Fin 5),
    topMarkingRowValue r (Multiplicative.ofAdd (fun k : Fin (topMarkingRank r) =>
      (Pi.single a (1 : ZMod 2) : Fin 5 → ZMod 2)
      (Fin.castLE (topMarkingRank_le_five r) k))) = topMarkingRow r a) j i

private abbrev topMarkingBasis (i : Fin 5) : Q₅ :=
  Multiplicative.ofAdd (Pi.single i 1)

private theorem topMarkingChange_action {P : Type} [Group P] (S : GroupExtension N₁₆ P Q₅)
    (k : Fin 24) (x : P) (i : Fin 8) (hi : S.conjAct x = topMarkingAut i) :
    (changeKernel (topMarkingFrameAut k) S).conjAct x =
      topMarkingAut (topMarkingPullback k i) := by
  let T := changeKernel (topMarkingFrameAut k) S
  apply MulEquiv.ext
  intro a
  apply T.inl_injective
  rw [T.inl_conjAct_comm]
  change x * S.inl (topMarkingFrameAut k a) * x⁻¹ =
    S.inl (topMarkingFrameAut k (topMarkingAut (topMarkingPullback k i) a))
  rw [← S.inl_conjAct_comm, hi, topMarkingFrame_comm]

private theorem topMarkingRowValue_inversion {j : Fin 5} (h : j = 0)
    (v : TopMarkingDomain j) : topMarkingRowValue j v = 0 ∨ topMarkingRowValue j v = 1 := by
  subst j
  exact (by decide +kernel : ∀ a : TopMarkingDomain 0,
    topMarkingRowValue 0 a = 0 ∨ topMarkingRowValue 0 a = 1) v

private theorem topMarkingAut_one : topMarkingAut 1 = MulEquiv.inv N₁₆ :=
  MulEquiv.ext (by decide +kernel : ∀ a : N₁₆, topMarkingMap 1 a = a⁻¹)

/-- The five canonical markings for a noncentral Frattini extension
whose actions fix both elementary coordinates. -/
theorem rankFiveFourTwoTwo_top_marking {P : Type} [Group P]
    (S : GroupExtension N₁₆ P Q₅) (hΦ : S.inl.range = frattini P)
    (hn : ∃ x : P, S.conjAct x ≠ 1)
    (hact : ∀ x a, (S.conjAct x a).toAdd.2 = a.toAdd.2) :
    ∃ (j : Fin 5) (U : GroupExtension N₁₆ P Q₅) (x : Fin 5 → P),
      U.inl.range = frattini P ∧ Function.Bijective (elementaryExtensionWord U x) ∧
      (∀ i, U.conjAct (x i) = topMarkingAut (topMarkingRow j i)) ∧
      (j = 0 → ∀ y, U.conjAct y = 1 ∨ U.conjAct y = MulEquiv.inv N₁₆) := by
  classical
  have hex (x : P) : ∃ i, S.conjAct x = topMarkingAut i :=
    topMarkingAut_exists _ (hact x)
  let b (i : Fin 8) : Bool := decide (topMarkingAut i ∈ S.conjAct.range)
  have hzero : b 0 = true := by
    apply decide_eq_true
    rw [topMarkingAut_zero]
    exact S.conjAct.range.one_mem
  have hne : ∃ i, i ≠ 0 ∧ b i = true := by
    obtain ⟨x, hx⟩ := hn
    obtain ⟨i, hi⟩ := hex x
    have hi' : i ≠ 0 := by
      intro hi₀
      exact hx (hi.trans (hi₀.symm ▸ topMarkingAut_zero))
    exact ⟨i, hi', decide_eq_true (MonoidHom.mem_range.mpr ⟨x, hi⟩)⟩
  have hclosed (i j : Fin 8) (hi : b i = true) (hj : b j = true) : b (i ^^^ j) = true := by
    apply decide_eq_true
    rw [topMarkingAut_mul]
    exact S.conjAct.range.mul_mem (of_decide_eq_true hi) (of_decide_eq_true hj)
  let k := (topMarkingTable b).1
  let j := (topMarkingTable b).2
  have hj : ∀ t, b t = true ↔ ∃ v, topMarkingRowValue j v = topMarkingPullback k t :=
    fun t => by
      rw [topMarkingImageTable_check b hzero hne hclosed t]
      exact topMarkingMember_iff j (topMarkingPullback k t)
  let T := changeKernel (topMarkingFrameAut k) S
  let φ := T.quotientActionOfCommKernel
  have hφ (x : P) : φ (T.rightHom x) = T.conjAct x := by
    rw [T.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
  have hEq : φ.range = (topMarkingRowHom j).range := by
    ext a
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨x, hx⟩ := T.rightHom_surjective q
      obtain ⟨i, hi⟩ := hex x
      have hb : b i = true := decide_eq_true (MonoidHom.mem_range.mpr ⟨x, hi⟩)
      obtain ⟨v, hv⟩ := (hj i).mp hb
      refine ⟨v, ?_⟩
      change topMarkingAut (topMarkingRowValue j v) = φ q
      rw [hv, ← topMarkingChange_action S k x i hi, ← hx, hφ]
    · rintro ⟨v, rfl⟩
      obtain ⟨i, hi⟩ := topMarkingPullback_surjective k (topMarkingRowValue j v)
      have hb : b i = true := (hj i).mpr ⟨v, hi.symm⟩
      obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp (of_decide_eq_true hb)
      refine ⟨T.rightHom x, ?_⟩
      change φ (T.rightHom x) = topMarkingAut (topMarkingRowValue j v)
      rw [hφ, topMarkingChange_action S k x i hx, hi]
  let e := MonoidHom.ofInjective (topMarkingRowHom_injective j)
  let u : φ.range ≃* TopMarkingDomain j := (MulEquiv.subgroupCongr hEq).trans e.symm
  obtain ⟨hDim, w, hw⟩ := exists_binary_action_coordinates φ u
  have hw' (i : Fin 5) : φ (w (topMarkingBasis i)) = topMarkingAut (topMarkingRow j i) := by
    let q := φ.rangeRestrict (w (topMarkingBasis i))
    have hq : u q = Multiplicative.ofAdd
        (fun l : Fin (topMarkingRank j) => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2)
          (Fin.castLE hDim l)) :=
      Multiplicative.toAdd.injective (funext (hw (Pi.single i 1)))
    have hback : topMarkingRowHom j (u q) = q.val := by
      change topMarkingRowHom j (e.symm (MulEquiv.subgroupCongr hEq q)) = _
      exact congrArg Subtype.val (e.apply_symm_apply _)
    calc
      _ = topMarkingRowHom j (u q) := hback.symm
      _ = topMarkingAut (topMarkingRow j i) := by
        rw [hq]
        exact congrArg topMarkingAut (topMarkingRow_basis j hDim i)
  choose x hx using fun i : Fin 5 => T.rightHom_surjective (w (topMarkingBasis i))
  let U := remarkExtensionQuotient T w.symm
  have hU (i : Fin 5) : U.rightHom (x i) = topMarkingBasis i := by
    change w.symm (T.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  refine ⟨j, U, x, ?_, elementaryExtensionWord_bijective_of_binary_lifts U x hU, ?_, ?_⟩
  · change T.inl.range = frattini P
    rw [T.range_inl_eq_ker_rightHom]
    change S.rightHom.ker = frattini P
    rw [← S.range_inl_eq_ker_rightHom, hΦ]
  · intro i
    rw [remarkExtensionQuotient_conjAct, T.conjAct_eq_quotientActionOfCommKernel_comp,
      MonoidHom.comp_apply, hx i]
    exact hw' i
  · intro hj0 y
    have hy : T.conjAct y ∈ φ.range := MonoidHom.mem_range.mpr ⟨T.rightHom y, hφ y⟩
    rw [hEq] at hy
    obtain ⟨v, hv⟩ := MonoidHom.mem_range.mp hy
    change topMarkingAut (topMarkingRowValue j v) = T.conjAct y at hv
    rw [remarkExtensionQuotient_conjAct, ← hv]
    rcases topMarkingRowValue_inversion hj0 v with h | h
    · exact Or.inl ((congrArg topMarkingAut h).trans topMarkingAut_zero)
    · exact Or.inr ((congrArg topMarkingAut h).trans topMarkingAut_one)

end Erdos1160
