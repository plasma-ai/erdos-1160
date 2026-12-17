module

public import Erdos1160.PrimeSylowElements

/-!
# Counting disjoint Sylow subgroups at order 756
-/

@[expose] public section

namespace Erdos1160

/-- Twenty-eight pairwise trivially intersecting Sylow three subgroups
and thirty-six Sylow seven subgroups account for too many elements. -/
theorem order756_false_of_disjoint_sylow_three
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 3)] [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 756)
    (hn3 : Nat.card (Sylow 3 G) = 28) (hn7 : Nat.card (Sylow 7 G) = 36)
    (hP : ∀ P : Sylow 3 G, Nat.card P = 27)
    (hQ : ∀ Q : Sylow 7 G, Nat.card Q = 7)
    (hti : ∀ P Q : Sylow 3 G, P ≠ Q →
      Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = 1) : False := by
  classical
  let A := Σ P : Sylow 3 G, {x : P // x ≠ 1}
  have hord (P : Sylow 3 G) (x : P) : orderOf (x : G) ≠ 7 := by
    intro h
    have hd := (P : Subgroup G).orderOf_dvd_natCard x.property
    rw [h, hP P] at hd
    exact (by decide : ¬ (7 : ℕ) ∣ 27) hd
  let f (x : A) : {g : G // orderOf g ≠ 7} := ⟨x.2.val, hord x.1 x.2.val⟩
  have hinj : Function.Injective f := by
    rintro ⟨P, x⟩ ⟨Q, y⟩ h
    have he : (x.val : G) = (y.val : G) := congrArg Subtype.val h
    have hPQ : P = Q := by
      by_contra! hn
      have hh : ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = ⊥ :=
        ((P : Subgroup G) ⊓ (Q : Subgroup G)).eq_bot_of_card_eq (hti P Q hn)
      have hm : (x.val : G) ∈ ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) :=
        ⟨x.val.property, he.symm ▸ y.val.property⟩
      rw [hh, Subgroup.mem_bot] at hm
      exact x.property (Subtype.ext hm)
    subst Q
    exact congrArg (Sigma.mk P) (Subtype.ext (Subtype.ext he))
  have hA : Nat.card A = 728 := by
    have hf (P : Sylow 3 G) : Nat.card {x : P // x ≠ 1} = 26 := by
      let s : Set P := {1}
      have h := Set.ncard_compl s
      rw [Set.ncard_singleton, hP P] at h
      exact h
    let : Fintype (Sylow 3 G) := Fintype.ofFinite _
    change Nat.card (Σ P : Sylow 3 G, {x : P // x ≠ 1}) = 728
    rw [Nat.card_sigma]
    simp only [hf, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, hn3]
  have h3 := Nat.card_le_card_of_injective f hinj
  have h7 := sylow_card_mul_pred_le_card_orderOf hQ
  rw [hA] at h3
  rw [hn7] at h7
  have hadd := Set.ncard_add_ncard_compl ({g : G | orderOf g = 7} : Set G)
  change Nat.card {g : G // orderOf g = 7} + Nat.card {g : G // orderOf g ≠ 7} = Nat.card G at hadd
  omega

end Erdos1160

/-- info: 'Erdos1160.order756_false_of_disjoint_sylow_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order756_false_of_disjoint_sylow_three
