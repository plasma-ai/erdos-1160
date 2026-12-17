module

public import Erdos1160.CentralTwoRightProductTransfer
public import Erdos1160.OrderOneHundredTwentyEightPackedIndexedCertificate
public import Erdos1160.OrderThirtyTwoPackedRightProducts

/-!
# Checking isomorphisms between numbered order-sixty-four roots

An explicit inverse label map is checked on the lifted quotient generators
and on the central element of order two. This suffices even when only the
source is initially known to satisfy the cocycle laws.
-/

@[expose] public section

namespace Erdos1160

namespace Order128RootChart

/-- The packed label map reads one six-bit entry per source label. -/
def rootIsoLabel (code : ℕ) (a : Fin 64) : Fin 64 :=
  Fin.ofNat 64 (code >>> (6 * a.val))

/-- The stored order-64 root label and its packed generator columns. -/
abbrev storedRootColumn (c : Order128RootChart) :=
  order128StoredParentColumn c.parentIndex c.rootPosition

/-- The stored column record points to the required order-64 root. -/
def IsStoredRoot (c : Order128RootChart) : Prop :=
  c.rootPosition < (order128StoredParentColumns c.parentIndex).size ∧
    c.storedRootColumn.1 = c.parentRoot

instance (c : Order128RootChart) : Decidable c.IsStoredRoot := by
  unfold IsStoredRoot
  infer_instance

/-- The packed product on labels of the order-64 root. -/
def rootProduct (c : Order128RootChart) : Fin 64 → Fin 64 → Fin 64 :=
  packedOrder64RootProduct c.parentIndex (order32PackedRightProductsCode c.parentIndex) c.storedRootColumn.2

private theorem rootProduct_eq (c : Order128RootChart) (hc : c.IsStoredRoot) :
    c.rootProduct = order64RootTable c.parentIndex c.parentRoot := by
  have hcode := order128StoredParentColumn_spec c.parentIndex ⟨c.rootPosition, hc.1⟩
  change c.storedRootColumn.2 = order64ColumnCode c.parentIndex c.storedRootColumn.1 at hcode
  rw [hc.2] at hcode
  exact packedOrder64RootProduct_eq _ _ _ _ (order32PackedRightProductsCode_valid _) hcode

/-- Include a quotient label at central coordinate zero. -/
def lowLabel (a : Fin 32) : Fin 64 :=
  Fin.castLE (by decide) a

/-- The order-32 generator with central coordinate zero. -/
def liftedRootGenerator (c : Order128RootChart) (i : OrderSixtyFourGenerators c.parentIndex) :
    Fin 64 :=
  lowLabel ((orderThirtyTwoRankChart (order64ParentIndex c.parentIndex)).generators i)

/-- The reverse label map sends the target root's right products to the source products. -/
def RootIsoCheck (source target : Order128RootChart) (forward reverse : ℕ) : Prop :=
  let f := rootIsoLabel forward
  let g := rootIsoLabel reverse
  source.IsStoredRoot ∧ target.IsStoredRoot ∧
    (∀ a, f (g a) = a) ∧ g 0 = 0 ∧
    (∀ a : Fin 32, target.rootProduct 0 (lowLabel a) = lowLabel a) ∧
    (∀ a i, g (target.rootProduct a (target.liftedRootGenerator i)) =
      source.rootProduct (g a) (g (target.liftedRootGenerator i))) ∧
    (∀ a, g (target.rootProduct a 32) = source.rootProduct (g a) (g 32))

instance (source target : Order128RootChart) (forward reverse : ℕ) :
    Decidable (source.RootIsoCheck target forward reverse) := by
  unfold RootIsoCheck
  infer_instance

private theorem rootLabels_low (i : Fin 90) (x : OrderSixtyFourParent i) :
    order64RootLabels i (x, 0) = lowLabel (order64ParentEquiv i x) := by
  apply Fin.ext
  rfl

private theorem rootLabels_gen (c : Order128RootChart) (j : OrderSixtyFourGenerators c.parentIndex) :
    order64RootLabels c.parentIndex ((order64GeneratorWords c.parentIndex).generator j, 0) =
      c.liftedRootGenerator j := by
  rw [rootLabels_low]
  unfold liftedRootGenerator
  congr 1
  change (order64ParentEquiv c.parentIndex)
      ((order64ParentEquiv c.parentIndex).symm _) = _
  exact Equiv.apply_symm_apply _ _

private theorem rootLabels_identity (i : Fin 90) :
    order64RootLabels i (1, 0) = 0 := rfl

private theorem rootLabels_center (i : Fin 90) :
    order64RootLabels i (1, 1) = 32 := rfl

private theorem rootProduct_labels (c : Order128RootChart) (hc : c.IsStoredRoot)
    (x y : OrderSixtyFourParent c.parentIndex × ZMod 2) :
    order64RootLabels c.parentIndex
        (centralTwoProduct (order64DecodedCocycle c.parentIndex c.parentRoot) x y) =
      c.rootProduct (order64RootLabels c.parentIndex x) (order64RootLabels c.parentIndex y) := by
  rw [c.rootProduct_eq hc]
  simp only [order64RootTable, Equiv.symm_apply_apply, order64RootCocycle_eq]

/-- A checked label witness transfers the cocycle laws and supplies a group isomorphism. -/
theorem root_iso_of_check (source target : Order128RootChart) (forward reverse : ℕ)
    (h : source.RootIsoCheck target forward reverse)
    (hsource : IsCentralTwoCocycle (order64DecodedCocycle source.parentIndex source.parentRoot)) :
    ∃ htarget : IsCentralTwoCocycle (order64DecodedCocycle target.parentIndex target.parentRoot),
      Nonempty (centralTwoModel (order64DecodedCocycle source.parentIndex source.parentRoot) hsource ≃*
        centralTwoModel (order64DecodedCocycle target.parentIndex target.parentRoot) htarget) := by
  obtain ⟨hs, ht, hinv, hone, hl, hgen, hcentral⟩ := h
  let src := centralTwoModel (order64DecodedCocycle source.parentIndex source.parentRoot) hsource
  let Q := OrderSixtyFourParent target.parentIndex
  let eS : src ≃ Fin 64 := order64RootLabels source.parentIndex
  let eT : (Q × ZMod 2) ≃ Fin 64 := order64RootLabels target.parentIndex
  have hg : Function.Injective (rootIsoLabel reverse) := (show
      Function.LeftInverse (rootIsoLabel forward) (rootIsoLabel reverse) from hinv).injective
  let g := Equiv.ofBijective (rootIsoLabel reverse) ⟨hg, Finite.injective_iff_surjective.mp hg⟩
  let f := eT.trans (g.trans eS.symm)
  let w := order64GeneratorWords target.parentIndex
  let code := order64ColumnCode target.parentIndex target.parentRoot
  let put (q : Q) (i : OrderSixtyFourGenerators target.parentIndex) :=
    ((order64ColumnIndex target.parentIndex q i).map (BinaryPivot.bit code)).getD 0
  let c := order64DecodedCocycle target.parentIndex target.parentRoot
  have hc : w.columnEval put = c := (order64RootCocycle_eq _ _)
  have hlabel (x : Q × ZMod 2) : eS (f x) = rootIsoLabel reverse (eT x) := by
    change eS (eS.symm (rootIsoLabel reverse (eT x))) = _
    exact eS.apply_symm_apply _
  have hsrc (x y : src) : eS (x * y) = source.rootProduct (eS x) (eS y) :=
    source.rootProduct_labels hs x y
  have htgt (x y : Q × ZMod 2) :
      eT (centralTwoProduct (w.columnEval put) x y) = target.rootProduct (eT x) (eT y) := by
    rw [hc]
    exact target.rootProduct_labels ht x y
  have hid : f (1, 0) = 1 := by
    apply eS.injective
    rw [hlabel]
    exact hone
  have hleft (b : Q) : w.columnEval put 1 b = 0 := by
    have hb := hl (order64ParentEquiv target.parentIndex b)
    have hp : centralTwoProduct (w.columnEval put) (1, 0) (b, 0) = (b, 0) := by
      apply eT.injective
      rw [htgt]
      change target.rootProduct (order64RootLabels target.parentIndex (1, 0))
        (order64RootLabels target.parentIndex (b, 0)) = order64RootLabels target.parentIndex (b, 0)
      rw [rootLabels_identity, rootLabels_low]
      exact hb
    have hs := congrArg Prod.snd hp
    simpa only [centralTwoProduct, zero_add] using hs
  have hgenerator (x : Q × ZMod 2) (i : OrderSixtyFourGenerators target.parentIndex) :
      f (centralTwoProduct (w.columnEval put) x (w.generator i, 0)) =
        f x * f (w.generator i, 0) := by
    apply eS.injective
    rw [hlabel, htgt, hsrc, hlabel, hlabel]
    change rootIsoLabel reverse (target.rootProduct (eT x)
      (order64RootLabels target.parentIndex ((order64GeneratorWords target.parentIndex).generator i, 0))) =
        source.rootProduct (rootIsoLabel reverse (eT x))
          (rootIsoLabel reverse (order64RootLabels target.parentIndex
            ((order64GeneratorWords target.parentIndex).generator i, 0)))
    rw [rootLabels_gen]
    exact hgen (eT x) i
  have hcentre (x : Q × ZMod 2) :
      f (centralTwoProduct (w.columnEval put) x (1, 1)) = f x * f (1, 1) := by
    apply eS.injective
    rw [hlabel, htgt, hsrc, hlabel, hlabel]
    exact hcentral (eT x)
  have hx : ∃ hv : IsCentralTwoCocycle (w.columnEval put),
      Nonempty (centralTwoModel (w.columnEval put) hv ≃* src) :=
    centralTwoCocycle_and_mulEquiv_of_right_products w put f hid hleft hgenerator hcentre
  have hy : ∃ hv : IsCentralTwoCocycle c, Nonempty (centralTwoModel c hv ≃* src) := hc ▸ hx
  obtain ⟨hvalid, ⟨u⟩⟩ := hy
  exact ⟨hvalid, ⟨u.symm⟩⟩

end Order128RootChart
end Erdos1160

/-- info: 'Erdos1160.Order128RootChart.root_iso_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order128RootChart.root_iso_of_check
