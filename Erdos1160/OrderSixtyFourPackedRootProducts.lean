module

public import Erdos1160.OrderOneHundredTwentyEightRootCertificates
public import Erdos1160.OrderSixtyFourQuotientAutomorphisms

/-!
# Order-64 root multiplication from packed generator products

One walk over the second factor computes its product in the order-32
quotient and evaluates the root cocycle. The quotient's right-generator
table is shared by all roots of its chart.
-/

@[expose] public section

namespace Erdos1160

/-- Read a five-bit right-generator product of an order-32 quotient. -/
def packedOrder32RightMul (i : Fin 90) (table : ℕ) (a : Fin 32)
    (g : OrderSixtyFourGenerators i) : Fin 32 :=
  Fin.ofNat 32 (table >>> (5 * (order64ChartRank i * a.val + g.val)))

/-- Walk the generators once, carrying the low product and its cocycle value. -/
def packedRootProductWalk (i : Fin 90) (table code : ℕ) :
    Fin 32 → List (OrderSixtyFourGenerators i) → Fin 32 × ZMod 2
  | a, [] => (a, 0)
  | a, g :: tail =>
    let p := packedRootProductWalk i table code (packedOrder32RightMul i table a g) tail
    (p.1, ((order64TableColumnIndex i a g).map (BinaryPivot.bit code)).getD 0 + p.2)

/-- The right-generator products match those of the existing quotient model. -/
def PackedParentProductsMatch (i : Fin 90) (table : ℕ) : Prop :=
  ∀ a g, packedOrder32RightMul i table a g = order64QuotientTable (order64ParentIndex i) a
    ((orderThirtyTwoRankChart (order64ParentIndex i)).generators g)

instance (i : Fin 90) (table : ℕ) : Decidable (PackedParentProductsMatch i table) := by
  unfold PackedParentProductsMatch
  infer_instance

private theorem packedOrder32RightMul_labels (i : Fin 90) (table : ℕ)
    (ht : PackedParentProductsMatch i table) (a : OrderSixtyFourParent i) (g : OrderSixtyFourGenerators i) :
    packedOrder32RightMul i table (order64ParentEquiv i a) g =
      order64ParentEquiv i (a * (order64GeneratorWords i).generator g) := by
  let e := order64ParentEquiv i
  rw [ht]
  change e (e.symm (e a) * (order64GeneratorWords i).generator g) =
    e (a * (order64GeneratorWords i).generator g)
  rw [e.symm_apply_apply]

private theorem packedRootProductWalk_eq (i : Fin 90) (table code : ℕ)
    (ht : PackedParentProductsMatch i table) (a b : OrderSixtyFourParent i)
    (word : List (OrderSixtyFourGenerators i)) :
    packedRootProductWalk i table code (order64ParentEquiv i (a * b)) word =
      (order64ParentEquiv i (a * b * (word.map (order64GeneratorWords i).generator).prod),
        CentralTwoGeneratorWords.columnWalk (order64GeneratorWords i).generator
          (fun q g => ((order64ColumnIndex i q g).map (BinaryPivot.bit code)).getD 0) a b word) := by
  induction word generalizing b with
  | nil =>
    simp only [packedRootProductWalk, List.map_nil, List.prod_nil, mul_one,
      CentralTwoGeneratorWords.columnWalk]
  | cons g tail ih =>
    rw [packedRootProductWalk, CentralTwoGeneratorWords.columnWalk,
      packedOrder32RightMul_labels i table ht, mul_assoc, ih]
    simp only [List.map_cons, List.prod_cons, mul_assoc, order64ColumnIndex]

/-- Compute an order-64 root product with one walk through its second factor. -/
def packedOrder64RootProduct (i : Fin 90) (table code : ℕ) (a b : Fin 64) : Fin 64 :=
  let e : Fin 2 × Fin 32 ≃ Fin 64 := finProdFinEquiv
  let x := e.symm a
  let y := e.symm b
  let word := (orderThirtyTwoRankChart (order64ParentIndex i)).words y.2
  let p := packedRootProductWalk i table code x.2 word
  e ((ZMod.finEquiv 2).symm (ZMod.finEquiv 2 x.1 + ZMod.finEquiv 2 y.1 + p.2), p.1)

/-- The packed product matches the order-64 root group table. -/
theorem packedOrder64RootProduct_eq (i : Fin 90) (table code k : ℕ)
    (ht : PackedParentProductsMatch i table) (hc : code = order64ColumnCode i k) :
    packedOrder64RootProduct i table code = order64RootTable i k := by
  subst code
  let e := order64RootLabels i
  let f : Fin 2 × Fin 32 ≃ Fin 64 := finProdFinEquiv
  funext a b
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  have he (u : OrderSixtyFourParent i × ZMod 2) :
      f.symm (e u) = ((ZMod.finEquiv 2).symm u.2, order64ParentEquiv i u.1) := by
    change f.symm (f _) = _
    exact f.symm_apply_apply _
  have hwalk :
      packedRootProductWalk i table (order64ColumnCode i k) (order64ParentEquiv i x.1)
        ((orderThirtyTwoRankChart (order64ParentIndex i)).words (order64ParentEquiv i y.1)) =
        (order64ParentEquiv i (x.1 * y.1), order64RootCocycle i k x.1 y.1) := by
    change packedRootProductWalk i table (order64ColumnCode i k) (order64ParentEquiv i x.1)
      ((order64GeneratorWords i).word y.1) = _
    simpa only [mul_one, (order64GeneratorWords i).prod_word, order64RootCocycle,
      CentralTwoGeneratorWords.columnEval] using
      (packedRootProductWalk_eq i table (order64ColumnCode i k) ht x.1 1
        ((order64GeneratorWords i).word y.1))
  change f ((ZMod.finEquiv 2).symm (ZMod.finEquiv 2 (f.symm (e x)).1 +
      ZMod.finEquiv 2 (f.symm (e y)).1 + (packedRootProductWalk i table (order64ColumnCode i k)
        (f.symm (e x)).2 ((orderThirtyTwoRankChart (order64ParentIndex i)).words (f.symm (e y)).2)).2),
      (packedRootProductWalk i table (order64ColumnCode i k)
        (f.symm (e x)).2 ((orderThirtyTwoRankChart (order64ParentIndex i)).words (f.symm (e y)).2)).1) =
    e (centralTwoProduct (order64RootCocycle i k) (e.symm (e x)) (e.symm (e y)))
  rw [he, he, e.symm_apply_apply, e.symm_apply_apply, hwalk]
  simp only [RingEquiv.apply_symm_apply]
  rfl

/-- info: 'Erdos1160.packedOrder64RootProduct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packedOrder64RootProduct_eq

end Erdos1160
