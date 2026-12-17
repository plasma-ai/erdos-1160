module

public import Erdos1160.HigmanSimsFrattiniLift

/-!
# Recovering mixed brackets from selected Sims relators

In Li and Qiao, Lemma 5.7, the fixed core bracket cancels the adjoint
terms of the excess cocycle on a core triple. The resulting identity is
the hypothesis used here.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The cyclic identity on one core triple recovers the omitted mixed entry
when the two earlier mixed entries vanish. -/
theorem simsMixed_apply_eq_zero_of_jacobi {W T : Type*} [AddGroup W] [AddGroup T]
    {s : ℕ} (B : Fin s → Fin s → W) (δ : Fin s → W →+ T) (a b k : Fin s)
    (ha : δ a (B b k) = 0) (hb : δ b (B k a) = 0)
    (hJacobi : δ k (B a b) + δ a (B b k) + δ b (B k a) = 0) :
    δ k (B a b) = 0 := by
  simpa only [ha, hb, add_zero] using hJacobi

/-- Agreement on the selected mixed entries extends to the entire mixed
bracket once the cyclic identity holds on the omitted defining triples. -/
theorem simsMixed_eq_zero_of_selected {W T I : Type*} [AddGroup W] [AddGroup T]
    {s : ℕ} (B : Fin s → Fin s → W) (δ : Fin s → W →+ T) (a b : I → Fin s)
    (hab : ∀ j, a j < b j)
    (hgen : AddSubgroup.closure (Set.range fun j => B (a j) (b j)) = ⊤)
    (hselected : ∀ k j, k ≤ b j → δ k (B (a j) (b j)) = 0)
    (hJacobi : ∀ k j, b j < k →
      δ k (B (a j) (b j)) + δ (a j) (B (b j) k) + δ (b j) (B k (a j)) = 0) :
    ∀ k z, δ k z = 0 := by
  have h : ∀ n, ∀ k : Fin s, k.val = n → ∀ z, δ k z = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k hk z
      have hg (j : I) : δ k (B (a j) (b j)) = 0 := by
        by_cases hsel : k ≤ b j
        · exact hselected k j hsel
        · have hbk : b j < k := lt_of_not_ge hsel
          have hbn : (b j).val < n := hk ▸ hbk
          have han : (a j).val < n := Nat.lt_trans (hab j) hbn
          exact simsMixed_apply_eq_zero_of_jacobi B δ (a j) (b j) k
            (ih _ han _ rfl _) (ih _ hbn _ rfl _) (hJacobi k j hbk)
      have hle : AddSubgroup.closure (Set.range fun j => B (a j) (b j)) ≤ (δ k).ker := by
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨j, rfl⟩
        exact hg j
      rw [hgen] at hle
      exact hle (show z ∈ (⊤ : AddSubgroup W) from AddSubgroup.mem_top z)
  exact fun k => h k.val k rfl

/-- The earlier-block criterion is exactly the zero-based selected-relator
threshold in the flattened defining order. -/
theorem simsDefiningOrder_selected_iff {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W) (l : List V)
    (e : SimsDefiningIndex β l ≃ Fin (Module.finrank (ZMod 2) (simsBracketPrefix β l l.length)))
    (he : ∀ p, (e p).val = Module.finrank (ZMod 2) (simsBracketPrefix β l p.1.val) + p.2.val)
    (k : Fin l.length) (p : SimsDefiningIndex β l) :
    k ≤ p.1 ↔ Module.finrank (ZMod 2) (simsBracketPrefix β l k.val) ≤ (e p).val := by
  let d (n : ℕ) := Module.finrank (ZMod 2) (simsBracketPrefix β l n)
  have hm : Monotone d := by
    intro i j hij
    have hspan : simsPrefix (ZMod 2) l i ≤ simsPrefix (ZMod 2) l j := by
      apply Submodule.span_mono
      intro z hz
      exact List.mem_reverse.mpr
        (List.take_subset_take_left l.reverse hij (List.mem_reverse.mp hz))
    exact Submodule.finrank_mono (Submodule.map₂_le_map₂ hspan hspan)
  have hp : (e p).val < d (p.1.val + 1) := by
    have hj : p.2.val < d (p.1.val + 1) - d p.1.val :=
      p.2.isLt.trans_le (finrank_simsBracketBlock β l p.1).le
    rw [he]
    change d p.1.val + p.2.val < d (p.1.val + 1)
    omega
  constructor
  · intro hk
    rw [he]
    exact (hm hk).trans (Nat.le_add_right _ _)
  · intro hd
    apply le_of_not_gt
    intro hk
    exact (not_lt_of_ge hd) (hp.trans_le (hm hk))

/-- Apply the selected-entry recovery to the actual defining commutators
in a finite 2-group's ordinary second quotient. -/
theorem ordinarySimsMixed_eq_zero_of_selected {G T I : Type*} [Group G] [Finite G] [AddGroup T]
    (hG : IsPGroup 2 G) {s : ℕ} (x : Fin s → G)
    (δ : Fin s → Additive (OrdinarySecondQuotient G) →+ T) (a b : I → Fin s)
    (B : Module.Basis I (ZMod 2) (OrdinaryLeadingSpace G))
    (hB : ∀ j, B j = ordinaryCommutatorClass (x (a j)) (x (b j)))
    (hab : ∀ j, a j < b j)
    (hselected : ∀ k j, k ≤ b j →
      δ k (Additive.ofMul (ordinarySecondCommutator (x (a j)) (x (b j)))) = 0)
    (hJacobi : ∀ k j, b j < k →
      δ k (Additive.ofMul (ordinarySecondCommutator (x (a j)) (x (b j)))) +
        δ (a j) (Additive.ofMul (ordinarySecondCommutator (x (b j)) (x k))) +
        δ (b j) (Additive.ofMul (ordinarySecondCommutator (x k) (x (a j)))) = 0) :
    ∀ k z, δ k z = 0 := by
  let C (i k : Fin s) := Additive.ofMul (ordinarySecondCommutator (x i) (x k))
  have hg := ordinarySimsDefiningBasis_generates hG (x ∘ a) (x ∘ b) B hB
  have hgen : AddSubgroup.closure (Set.range fun j => C (a j) (b j)) = ⊤ := by
    change AddSubgroup.closure (Additive.toMul ⁻¹' Set.range
      (fun j => ordinarySecondCommutator ((x ∘ a) j) ((x ∘ b) j))) = ⊤
    rw [← Subgroup.toAddSubgroup_closure, hg]
    rfl
  exact simsMixed_eq_zero_of_selected C δ a b hab hgen hselected hJacobi

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.ordinarySimsMixed_eq_zero_of_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.ordinarySimsMixed_eq_zero_of_selected

/-- info: 'Erdos1160.Higman.simsDefiningOrder_selected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.simsDefiningOrder_selected_iff
