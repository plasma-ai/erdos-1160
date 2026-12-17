module

public import Erdos1160.GroupExtensionKernelCount

@[expose] public section

namespace Erdos1160

/-- A uniform fibre bound can be summed over just the kernel classes satisfying
the specified restriction. -/
theorem gWith_by_restricted_kernel_le (R : FiniteGrp.{0} → Prop)
    (P : FiniteGrp.{0} → FiniteGrp.{0} → Prop) (k n C : ℕ)
    (transport : ∀ N N' E : FiniteGrp.{0}, (N' ≃* N) → P N E → P N' E)
    (hC : ∀ N : FiniteGrp.{0}, Nat.card N = k → R N → gWith (P N) n ≤ C) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ R N ∧ P N E) n ≤
      gWith R k * C := by
  classical
  let K := classesWith R k
  have hrep (x : K) : ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ R N ∧ cls N = x.val := by
    obtain ⟨N, ⟨hN, hR⟩, h⟩ := x.property
    exact ⟨N, hN, hR, h⟩
  let N (x : K) := (hrep x).choose
  let X := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ R N ∧ P N E) n
  let Y (x : K) := classesWith (P (N x)) n
  have hcover (y : X) : ∃ x : K, y.val ∈ Y x := by
    obtain ⟨E, ⟨hE, K₀, hK₀, hR, hP⟩, hcls⟩ := y.property
    let x : K := ⟨cls K₀, ⟨K₀, ⟨hK₀, hR⟩, rfl⟩⟩
    have he : cls (N x) = cls K₀ := (hrep x).choose_spec.2.2
    obtain ⟨e⟩ := (cls_eq_iff _ _).mp he
    exact ⟨x, E, ⟨hE, transport K₀ (N x) E e hP⟩, hcls⟩
  let encode (y : X) : Σ x : K, Y x := ⟨(hcover y).choose, y.val, (hcover y).choose_spec⟩
  have hencode : Function.Injective encode := by
    intro y z h
    exact Subtype.ext (congrArg (fun w : Σ x : K, Y x => w.2.val) h)
  let : Finite K := classesWith_finite R k
  let : Fintype K := Fintype.ofFinite _
  let : ∀ x : K, Finite (Y x) := fun _ => classesWith_finite _ _
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Σ x : K, Y x) := Nat.card_le_card_of_injective encode hencode
    _ = ∑ x : K, Nat.card (Y x) := Nat.card_sigma
    _ ≤ ∑ _ : K, C := Finset.sum_le_sum fun x _ =>
      hC (N x) (hrep x).choose_spec.1 (hrep x).choose_spec.2.1
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl

end Erdos1160

/-- info: 'Erdos1160.gWith_by_restricted_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_by_restricted_kernel_le
