module

public import Erdos1160.BinarySpanningPivots
public import Erdos1160.HigmanSimsRelativeRadices
public import Erdos1160.HigmanSimsSuccessorDefiningPairs

/-!
# Selected defining pairs and their exact ordered radices
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G : Type*} [Group G] [Finite G]

/-- A tuple generating a finite 2-group contains a family of lifts whose
Frattini images are the standard coordinate vectors. -/
theorem exists_simsFrattiniPivots_of_generating_tuple {I : Type*} [Finite I]
    (hG : IsPGroup 2 G) (x : I → G) (hx : closure (Set.range x) = ⊤) :
    ∃ (piv : Fin (Group.rank G) ↪ I)
      (e : (G ⧸ frattini G) ≃* Multiplicative (Fin (Group.rank G) → ZMod 2)), ∀ i,
      e (QuotientGroup.mk' (frattini G) (x (piv i))) = Multiplicative.ofAdd (Pi.single i 1) := by
  obtain ⟨e⟩ := frattini_binary_coordinates hG
  let φ := e.toMonoidHom.comp (QuotientGroup.mk' (frattini G))
  let v (i : I) : Fin (Group.rank G) → ZMod 2 := Multiplicative.toAdd (φ (x i))
  have hφ : Function.Surjective φ := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hg : closure (Set.range (φ ∘ x)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, hx, map_top_of_surjective φ hφ]
  let W := Submodule.span (ZMod 2) (Set.range v)
  have hle : closure (Set.range (φ ∘ x)) ≤ W.toAddSubgroup.toSubgroup := by
    rw [closure_le]
    rintro _ ⟨i, rfl⟩
    change v i ∈ W
    exact Submodule.subset_span (Set.mem_range_self i)
  have hspan : W = ⊤ := by
    rw [hg] at hle
    exact top_unique fun z _ => hle (mem_top (Multiplicative.ofAdd z))
  obtain ⟨piv, A, hA⟩ := exists_binary_spanning_pivots v hspan
  refine ⟨piv, e.trans A.toAddEquiv.toMultiplicative, fun i => ?_⟩
  change Multiplicative.ofAdd (A (v (piv i))) = _
  rw [hA i]

/-- An abelian generating tuple supplies an ordered Frattini selection,
its exact relative index composition, and the evaluated normal form. -/
theorem exists_simsOrderedRadixEncoding_of_generating_tuple {A I : Type*} [CommGroup A] [Finite A]
    [Finite I] {m : ℕ} (marks : I → A) (hgen : closure (Set.range marks) = ⊤)
    (hcard : Nat.card A = 2 ^ m) :
    let d := Group.rank A
    ∃ (pair : Fin d ↪ I) (c : Composition m) (r : Fin d → ℕ),
      let v := marks ∘ pair
      c.blocks = List.ofFn r ∧ (∀ i, 0 < r i) ∧ closure (Set.range v) = ⊤ ∧
      (∀ i : Fin d, generatorPrefix v i.val < generatorPrefix v (i.val + 1)) ∧
      (∀ i : Fin d, (generatorPrefix v i.val).relIndex (generatorPrefix v (i.val + 1)) = 2 ^ r i) ∧
      ∃ e : ((i : Fin d) → Fin (2 ^ r i)) ≃ A,
        ∀ z, e z = relativePrefixWord v (fun i => 2 ^ r i) le_rfl z := by
  let d := Group.rank A
  have hA : IsPGroup 2 A := IsPGroup.of_card hcard
  obtain ⟨pair, e, he⟩ := exists_simsFrattiniPivots_of_generating_tuple hA marks hgen
  let v (i : Fin d) := marks (pair i)
  let basis := Pi.basisFun (ZMod 2) (Fin d)
  have hmarks (i : Fin d) : e (QuotientGroup.mk' (frattini A) (v i)) =
      Multiplicative.ofAdd (basis i) := by
    rw [Pi.basisFun_apply]
    exact he i
  obtain ⟨c, r, hblocks, hpos, hv, hstrict, hradix⟩ :=
    exists_simsRelativeIndexComposition_of_frattini_basis hcard e basis v hmarks
  exact ⟨pair, c, r, hblocks, hpos, hv, hstrict, hradix,
    exists_simsAbelianLayerRelativeNormalForm v r hv hradix⟩

/-- The next layer has an ordered generating chart whose marks are actual
brackets at distinct positions of the predecessor-layer/core pair array.
The recorded radices are exactly the consecutive subgroup indices. -/
theorem exists_simsSuccessorPairRadixEncoding {a b n m : ℕ}
    (u : Fin a → (⊤ : Subgroup G).lowerCentralSeries n) (x : Fin b → G)
    (hx : closure (Set.range x) = ⊤)
    (hu : (⊤ : Subgroup G).lowerCentralSeries n ≤ closure (Set.range fun i => (u i : G)) ⊔
      (⊤ : Subgroup G).lowerCentralSeries (n + 1))
    (hcard : Nat.card (SimsOrdinaryLayer G (n + 1)) = 2 ^ m) :
    let d := Group.rank (SimsOrdinaryLayer G (n + 1))
    ∃ (pair : Fin d ↪ Fin a × Fin b) (c : Composition m) (r : Fin d → ℕ),
      let v (i : Fin d) := simsSuccessorPairMark (u (pair i).1) (x (pair i).2)
      c.blocks = List.ofFn r ∧ (∀ i, 0 < r i) ∧ closure (Set.range v) = ⊤ ∧
      (∀ i : Fin d, generatorPrefix v i.val < generatorPrefix v (i.val + 1)) ∧
      (∀ i : Fin d, (generatorPrefix v i.val).relIndex (generatorPrefix v (i.val + 1)) = 2 ^ r i) ∧
      ∃ e : ((i : Fin d) → Fin (2 ^ r i)) ≃ SimsOrdinaryLayer G (n + 1),
        ∀ z, e z = relativePrefixWord v (fun i => 2 ^ r i) le_rfl z := by
  let A := SimsOrdinaryLayer G (n + 1)
  let : CommGroup A := { (inferInstance : Group A) with
    mul_comm := (simsOrdinaryLayer_isMulCommutative G (n + 1)).is_comm.comm }
  exact exists_simsOrderedRadixEncoding_of_generating_tuple
    (fun p : Fin a × Fin b => simsSuccessorPairMark (u p.1) (x p.2))
    (simsSuccessorPairMarks_generate u x hx hu) hcard

end Erdos1160.Higman
