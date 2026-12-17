module

public import Erdos1160.HigmanSimsCoreGeneration
public import Erdos1160.HigmanSimsSuccessorRadixEncoding

/-!
# Transport of core defining pairs to the actual ambient layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

variable {G : Type*} [Group G] [Group.IsNilpotent G]

/-- An ordinary lower central term with the ambient group at index zero. -/
abbrev simsOrdinaryCentralTerm (G : Type*) [Group G] (n : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries n

/-- Inclusion of the core induces an isomorphism of actual lower central
terms of weight at least two. -/
noncomputable def simsCoreTermEquiv (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2) (n : ℕ) :
    simsOrdinaryCentralTerm C (n + 1) ≃* simsOrdinaryCentralTerm G (n + 1) :=
  ((simsOrdinaryCentralTerm C (n + 1)).equivMapOfInjective C.subtype C.subtype_injective).trans
    (MulEquiv.subgroupCongr ((top_subtype_lowerCentralSeries C (n + 1)).trans
      (simsCore_lowerCentralSeries_eq C h₂ n)))

theorem simsCoreTermEquiv_apply_val (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2) (n : ℕ)
    (v : simsOrdinaryCentralTerm C (n + 1)) : (simsCoreTermEquiv C h₂ n v : G) = ((v : C) : G) := rfl

/-- The core term equivalence preserves the next lower central subgroup. -/
theorem simsCoreTermEquiv_map_next (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2) (n : ℕ) :
    ((simsOrdinaryCentralTerm C (n + 2)).subgroupOf (simsOrdinaryCentralTerm C (n + 1))).map (simsCoreTermEquiv C h₂ n).toMonoidHom =
      (simsOrdinaryCentralTerm G (n + 2)).subgroupOf (simsOrdinaryCentralTerm G (n + 1)) := by
  let A := simsOrdinaryCentralTerm C (n + 1)
  let B := simsOrdinaryCentralTerm G (n + 1)
  have he : B.subtype.comp (simsCoreTermEquiv C h₂ n).toMonoidHom = C.subtype.comp A.subtype := by
    ext v
    exact simsCoreTermEquiv_apply_val C h₂ n v
  have hC : simsOrdinaryCentralTerm C (n + 2) ≤ A :=
    (⊤ : Subgroup C).lowerCentralSeries_antitone (Nat.le_succ (n + 1))
  have hG : simsOrdinaryCentralTerm G (n + 2) ≤ B :=
    (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ (n + 1))
  apply Subgroup.map_injective B.subtype_injective
  rw [Subgroup.map_map, he, ← Subgroup.map_map, map_subgroupOf_eq_of_le hC,
    map_subgroupOf_eq_of_le hG, top_subtype_lowerCentralSeries]
  exact simsCore_lowerCentralSeries_eq C h₂ (n + 1)

/-- The corresponding actual ordinary factors are isomorphic via core inclusion. -/
noncomputable def simsCoreLayerEquiv (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2) (n : ℕ) :
    SimsOrdinaryLayer C (n + 1) ≃* SimsOrdinaryLayer G (n + 1) :=
  QuotientGroup.congr _ _ (simsCoreTermEquiv C h₂ n) (simsCoreTermEquiv_map_next C h₂ n)

/-- Transporting a defining pair preserves both actual input marks and the
resulting ambient commutator. -/
theorem simsCoreLayerEquiv_successorPairMark (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2) (n : ℕ)
    (u : simsOrdinaryCentralTerm C (n + 1)) (x : C) :
    simsCoreLayerEquiv C h₂ (n + 1) (simsSuccessorPairMark u x) =
      simsSuccessorPairMark (simsCoreTermEquiv C h₂ n u) (x : G) := by
  change QuotientGroup.mk' _ (simsCoreTermEquiv C h₂ (n + 1) (simsSuccessorPairLift u x)) =
    QuotientGroup.mk' _ (simsSuccessorPairLift (simsCoreTermEquiv C h₂ n u) (x : G))
  apply congrArg (QuotientGroup.mk' _)
  apply Subtype.ext
  change (simsCoreTermEquiv C h₂ (n + 1) (⟨⁅(u : C), x⁆, _⟩ : simsOrdinaryCentralTerm C (n + 2)) : G) =
    ⁅(simsCoreTermEquiv C h₂ n u : G), (x : G)⁆
  rw [simsCoreTermEquiv_apply_val, simsCoreTermEquiv_apply_val]
  exact map_commutatorElement C.subtype (u : C) x

/-- The preceding marks and fixed core pair array generate the actual
ambient successor layer with the same pair labels. -/
theorem simsCoreSuccessorPairMarks_generate_ambient {I J : Type*} (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2) {n : ℕ}
    (u : I → simsOrdinaryCentralTerm C (n + 1)) (x : J → C) (hx : closure (Set.range x) = ⊤)
    (hu : simsOrdinaryCentralTerm C (n + 1) ≤ closure (Set.range fun i => (u i : C)) ⊔ simsOrdinaryCentralTerm C (n + 2)) :
    closure (Set.range fun p : I × J =>
      simsSuccessorPairMark (simsCoreTermEquiv C h₂ n (u p.1)) (x p.2 : G)) = ⊤ := by
  let E := simsCoreLayerEquiv C h₂ (n + 1)
  have hc := simsSuccessorPairMarks_generate u x hx hu
  have hm := congrArg (Subgroup.map E.toMonoidHom) hc
  rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top_of_surjective E.toMonoidHom E.surjective] at hm
  have he : E.toMonoidHom ∘ (fun p : I × J => simsSuccessorPairMark (u p.1) (x p.2)) =
      fun p => simsSuccessorPairMark (simsCoreTermEquiv C h₂ n (u p.1)) (x p.2 : G) := by
    funext p
    exact simsCoreLayerEquiv_successorPairMark C h₂ n (u p.1) (x p.2)
  rwa [he] at hm

/-- Select actual ambient defining pairs and their exact relative radices
from the previous core layer and the fixed core generating tuple. -/
theorem exists_simsCoreSuccessorPairRadixEncoding_ambient [Finite G] {a b n m : ℕ} (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2)
    (u : Fin a → simsOrdinaryCentralTerm C (n + 1)) (x : Fin b → C) (hx : closure (Set.range x) = ⊤)
    (hu : simsOrdinaryCentralTerm C (n + 1) ≤ closure (Set.range fun i => (u i : C)) ⊔ simsOrdinaryCentralTerm C (n + 2))
    (hcard : Nat.card (SimsOrdinaryLayer G (n + 2)) = 2 ^ m) :
    let d := Group.rank (SimsOrdinaryLayer G (n + 2))
    ∃ (pair : Fin d ↪ Fin a × Fin b) (c : Composition m) (r : Fin d → ℕ),
      let v (i : Fin d) := simsSuccessorPairMark (simsCoreTermEquiv C h₂ n (u (pair i).1))
        (x (pair i).2 : G)
      c.blocks = List.ofFn r ∧ (∀ i, 0 < r i) ∧ closure (Set.range v) = ⊤ ∧
      (∀ i : Fin d, generatorPrefix v i.val < generatorPrefix v (i.val + 1)) ∧
      (∀ i : Fin d, (generatorPrefix v i.val).relIndex (generatorPrefix v (i.val + 1)) = 2 ^ r i) ∧
      ∃ e : ((i : Fin d) → Fin (2 ^ r i)) ≃ SimsOrdinaryLayer G (n + 2),
        ∀ z, e z = relativePrefixWord v (fun i => 2 ^ r i) le_rfl z := by
  let A := SimsOrdinaryLayer G (n + 2)
  let : CommGroup A := { (inferInstance : Group A) with
    mul_comm := (simsOrdinaryLayer_isMulCommutative G (n + 2)).is_comm.comm }
  exact exists_simsOrderedRadixEncoding_of_generating_tuple
    (fun p : Fin a × Fin b => simsSuccessorPairMark (simsCoreTermEquiv C h₂ n (u p.1)) (x p.2 : G))
    (simsCoreSuccessorPairMarks_generate_ambient C h₂ u x hx hu) hcard

end Erdos1160.Higman
