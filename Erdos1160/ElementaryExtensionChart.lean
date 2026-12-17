module

public import Erdos1160.GroupExtensionCount

/-!
# Ordered words for extensions with elementary abelian quotient

A chart is determined by the conjugation actions, squares, and swaps of its
lifted generators. Insertion into an ordered word uses only these data.
-/

@[expose] public section

namespace Erdos1160

open GroupExtension

/-- An ordered word uses each generator at most once. -/
abbrev OrderedExtensionWords (ι : Type*) [LT ι] :=
  {w : List ι // w.Pairwise (· < ·)}

/-- The kernel value followed by the ordered product of the chosen lifts. -/
def elementaryExtensionWord {N E Q ι : Type*} [Group N] [Group E] [Group Q] [LT ι]
    (S : GroupExtension N E Q) (x : ι → E) (p : N × OrderedExtensionWords ι) : E :=
  S.inl p.1 * (p.2.val.map x).prod

variable {N E E' Q ι : Type*} [Group N] [Group E] [Group E'] [Group Q] [LinearOrder ι]

private theorem move_inl {D : Type*} [Group D] (S : GroupExtension N D Q) (g : D) (b : N) :
    S.inl (S.conjAct g b) * g = g * S.inl b := by
  rw [S.inl_conjAct_comm, mul_assoc _ g⁻¹ g, inv_mul_cancel, mul_one]

private theorem insert_ordered_lift (S : GroupExtension N E Q) (T : GroupExtension N E' Q)
    (x : ι → E) (y : ι → E') (hact : ∀ i, S.conjAct (x i) = T.conjAct (y i))
    (hsq : ∀ i, ∃ k : N, x i ^ 2 = S.inl k ∧ y i ^ 2 = T.inl k)
    (hswap : ∀ i j, i < j → ∃ k : N,
      x j * x i = S.inl k * (x i * x j) ∧ y j * y i = T.inl k * (y i * y j))
    (i : ι) (w : List ι) (hw : w.Pairwise (· < ·)) :
    ∃ (k : N) (v : List ι), v.Pairwise (· < ·) ∧
      (∀ a ∈ v, a = i ∨ a ∈ w) ∧
      x i * (w.map x).prod = S.inl k * (v.map x).prod ∧
      y i * (w.map y).prod = T.inl k * (v.map y).prod := by
  induction w with
  | nil => exact ⟨1, [i], by simp, by simp, by simp, by simp⟩
  | cons j w ih =>
    have hw' := List.pairwise_cons.mp hw
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hsorted : (i :: j :: w).Pairwise (· < ·) := by
        refine List.pairwise_cons.mpr ⟨fun a ha => ?_, hw⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hij
        · exact hij.trans (hw'.1 a ha)
      exact ⟨1, i :: j :: w, hsorted, fun a ha => List.mem_cons.mp ha, by simp, by simp⟩
    · obtain ⟨k, hkS, hkT⟩ := hsq i
      refine ⟨k, w, hw'.2, fun a ha => Or.inr (List.mem_cons_of_mem i ha), ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, ← mul_assoc, ← pow_two, hkS]
      · simp only [List.map_cons, List.prod_cons, ← mul_assoc, ← pow_two, hkT]
    · obtain ⟨a, haS, haT⟩ := hswap j i hji
      obtain ⟨b, v, hv, hsub, hbS, hbT⟩ := ih hw'.2
      have hsorted : (j :: v).Pairwise (· < ·) := by
        refine List.pairwise_cons.mpr ⟨fun c hc => ?_, hv⟩
        rcases hsub c hc with rfl | hc
        · exact hji
        · exact hw'.1 c hc
      have hretained : ∀ c ∈ j :: v, c = i ∨ c ∈ j :: w := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Or.inr (List.mem_cons_self)
        · exact (hsub c hc).imp_right (List.mem_cons_of_mem j)
      refine ⟨a * S.conjAct (x j) b, j :: v, hsorted, hretained, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons]
        rw [← mul_assoc, haS, mul_assoc, mul_assoc, hbS, ← mul_assoc (x j),
          ← move_inl S, map_mul, mul_assoc, mul_assoc]
      · simp only [List.map_cons, List.prod_cons]
        rw [← mul_assoc, haT, mul_assoc, mul_assoc, hbT, ← mul_assoc (y j),
          ← move_inl T, hact j, map_mul, mul_assoc, mul_assoc]

/-- The isomorphism given by equal lift data sends every marked word to its corresponding word. -/
theorem exists_mulEquiv_of_same_elementary_lifts (S : GroupExtension N E Q) (T : GroupExtension N E' Q)
    (x : ι → E) (y : ι → E') (hact : ∀ i, S.conjAct (x i) = T.conjAct (y i))
    (hsq : ∀ i, ∃ k : N, x i ^ 2 = S.inl k ∧ y i ^ 2 = T.inl k)
    (hswap : ∀ i j, i < j → ∃ k : N,
      x j * x i = S.inl k * (x i * x j) ∧ y j * y i = T.inl k * (y i * y j))
    (hS : Function.Bijective (elementaryExtensionWord S x))
    (hT : Function.Bijective (elementaryExtensionWord T y)) :
    ∃ e : E ≃* E', ∀ p : N × OrderedExtensionWords ι,
      e (elementaryExtensionWord S x p) = elementaryExtensionWord T y p := by
  let eS := Equiv.ofBijective _ hS
  let eT := Equiv.ofBijective _ hT
  let e := eS.symm.trans eT
  have hword (k : N) (w : OrderedExtensionWords ι) :
      e (S.inl k * (w.val.map x).prod) = T.inl k * (w.val.map y).prod := by
    change eT (eS.symm (eS (k, w))) = eT (k, w)
    rw [eS.symm_apply_apply]
  have hleftKernel (k : N) (g : E) : e (S.inl k * g) = T.inl k * e g := by
    obtain ⟨⟨a, w⟩, rfl⟩ := hS.2 g
    change e (S.inl k * (S.inl a * (w.val.map x).prod)) =
      T.inl k * e (S.inl a * (w.val.map x).prod)
    rw [← mul_assoc, ← map_mul, hword (k * a), hword a, map_mul, mul_assoc]
  have hleftLift (i : ι) (g : E) : e (x i * g) = y i * e g := by
    obtain ⟨⟨a, w⟩, rfl⟩ := hS.2 g
    obtain ⟨b, v, hv, _, hbS, hbT⟩ := insert_ordered_lift S T x y hact hsq hswap i w.val w.property
    let v' : OrderedExtensionWords ι := ⟨v, hv⟩
    change e (x i * (S.inl a * (w.val.map x).prod)) =
      y i * e (S.inl a * (w.val.map x).prod)
    rw [← mul_assoc, ← move_inl S, mul_assoc, hbS, ← mul_assoc, ← map_mul,
      hword _ v', hword a, hact i, map_mul, mul_assoc, ← hbT, ← mul_assoc,
      move_inl T, mul_assoc]
  have hleftList (l : List ι) (g : E) : e ((l.map x).prod * g) = (l.map y).prod * e g := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons, List.prod_cons, mul_assoc, hleftLift, ih]
  refine ⟨{ e with map_mul' := ?_ }, ?_⟩
  · intro a b
    obtain ⟨⟨k, w⟩, rfl⟩ := hS.2 a
    change e ((S.inl k * (w.val.map x).prod) * b) = e (S.inl k * (w.val.map x).prod) * e b
    rw [mul_assoc, hleftKernel, hleftList, hword k, mul_assoc]
  · rintro ⟨k, w⟩
    exact hword k w

/-- Extensions with bijective ordered word charts and equal lift data are isomorphic. -/
theorem mulEquiv_of_same_elementary_lifts (S : GroupExtension N E Q) (T : GroupExtension N E' Q)
    (x : ι → E) (y : ι → E') (hact : ∀ i, S.conjAct (x i) = T.conjAct (y i))
    (hsq : ∀ i, ∃ k : N, x i ^ 2 = S.inl k ∧ y i ^ 2 = T.inl k)
    (hswap : ∀ i j, i < j → ∃ k : N,
      x j * x i = S.inl k * (x i * x j) ∧ y j * y i = T.inl k * (y i * y j))
    (hS : Function.Bijective (elementaryExtensionWord S x))
    (hT : Function.Bijective (elementaryExtensionWord T y)) :
    Nonempty (E ≃* E') := by
  obtain ⟨e, _⟩ := exists_mulEquiv_of_same_elementary_lifts S T x y hact hsq hswap hS hT
  exact ⟨e⟩

end Erdos1160

/-- info: 'Erdos1160.exists_mulEquiv_of_same_elementary_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_mulEquiv_of_same_elementary_lifts

/-- info: 'Erdos1160.mulEquiv_of_same_elementary_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mulEquiv_of_same_elementary_lifts
