module

public import Erdos1160.ElementaryTwoKernelLayer
public import Erdos1160.FixedSylowAbelianFiber

/-!
# Lifting a fixed subgroup restriction through a normal 2-kernel
-/

@[expose] public section

namespace Erdos1160

universe u v w

private theorem fixed_restriction_fiber_at_card {G : Type u} {C : Type w}
    [Group G] [Finite G] [Group C] (P : Subgroup G) (τ : G →* C) (n : ℕ) :
    ∀ {B : Type v} [Group B] [Finite B] (π : B →* C), Nat.card π.ker = n →
    IsPGroup 2 π.ker → (Nat.card π.ker).Coprime P.index → ∀ ρ : P →* B,
    Nat.card {φ : G →* B // φ.comp P.subtype = ρ ∧ π.comp φ = τ} ≤ Nat.card π.ker := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B _ _ π hn hK hcop ρ
    let X := {φ : G →* B // φ.comp P.subtype = ρ ∧ π.comp φ = τ}
    let : Finite (G →* B) :=
      Finite.of_injective (fun f : G →* B => (f : G → B)) DFunLike.coe_injective
    by_cases hne : 1 < Nat.card π.ker
    · obtain ⟨L, hL, hle, _, ⟨e, ⟨b⟩⟩, hQ, hlt, hmul⟩ :=
        exists_elementary_two_kernel_layer π hK hne
      let q := QuotientGroup.mk' L
      let σ := QuotientGroup.lift L π hle
      have hker : q.ker = L := QuotientGroup.ker_mk' L
      let : IsMulCommutative q.ker := by
        rw [hker]
        exact ⟨⟨fun x y => b.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
      have hcL : (Nat.card q.ker).Coprime P.index := by
        rw [hker]
        exact hcop.coprime_dvd_left ⟨_, hmul.symm.trans (Nat.mul_comm _ _)⟩
      have hcQ : (Nat.card σ.ker).Coprime P.index :=
        hcop.coprime_dvd_left ⟨_, hmul.symm⟩
      let Y := {ψ : G →* B ⧸ L // ψ.comp P.subtype = q.comp ρ ∧ σ.comp ψ = τ}
      let F (y : Y) := {φ : G →* B // φ.comp P.subtype = ρ ∧ q.comp φ = y.val}
      let : Finite (G →* B ⧸ L) :=
        Finite.of_injective (fun f : G →* B ⧸ L => (f : G → B ⧸ L)) DFunLike.coe_injective
      let := Fintype.ofFinite Y
      let reduce (x : X) : Y := ⟨q.comp x.val, congrArg (q.comp ·) x.property.1, x.property.2⟩
      let code (x : X) : Σ y : Y, F y := ⟨reduce x, ⟨x.val, x.property.1, rfl⟩⟩
      have hinj : Function.Injective code := fun _ _ h => Subtype.ext
        (congrArg (fun z : Σ y : Y, F y => z.2.val) h)
      have hY : Nat.card Y ≤ Nat.card σ.ker :=
        ih _ (hn ▸ hlt) σ rfl hQ hcQ (q.comp ρ)
      have hF (y : Y) : Nat.card (F y) ≤ Nat.card L := by
        simpa only [hker] using card_hom_fixed_restriction_and_composite_le P q hcL ρ y.val
      calc
        Nat.card X ≤ Nat.card (Σ y : Y, F y) := Nat.card_le_card_of_injective code hinj
        _ = ∑ y : Y, Nat.card (F y) := Nat.card_sigma
        _ ≤ ∑ _ : Y, Nat.card L := Finset.sum_le_sum fun y _ => hF y
        _ = Nat.card Y * Nat.card L := by simp [Nat.card_eq_fintype_card]
        _ ≤ Nat.card σ.ker * Nat.card L := Nat.mul_le_mul_right _ hY
        _ = Nat.card π.ker := hmul
    · have h1 : Nat.card π.ker = 1 := by have := Nat.card_pos (α := π.ker); omega
      have hinj := π.ker_eq_bot_iff.mp (π.ker.eq_bot_of_card_eq h1)
      rw [h1]
      apply Finite.card_le_one_iff_subsingleton.mpr
      refine ⟨fun x y => Subtype.ext (MonoidHom.ext fun g => hinj ?_)⟩
      exact DFunLike.congr_fun (x.property.2.trans y.property.2.symm) g

/-- Once both the subgroup restriction and the composite are fixed, a normal 2-kernel
costs at most its order whenever its order is coprime to the subgroup index. -/
theorem card_hom_fixed_restriction_and_two_kernel_composite_le {G B C : Type*}
    [Group G] [Finite G] [Group B] [Finite B] [Group C] (P : Subgroup G) (π : B →* C)
    (hK : IsPGroup 2 π.ker) (hcop : (Nat.card π.ker).Coprime P.index)
    (ρ : P →* B) (τ : G →* C) :
    Nat.card {φ : G →* B // φ.comp P.subtype = ρ ∧ π.comp φ = τ} ≤ Nat.card π.ker :=
  fixed_restriction_fiber_at_card P τ _ π rfl hK hcop ρ

/-- With a fixed restriction, each admissible quotient action has at most one
kernel order's worth of lifts. -/
theorem card_hom_fixed_restriction_le_mul_two_kernel {G B C : Type*}
    [Group G] [Finite G] [Group B] [Finite B] [Group C] [Finite C]
    (P : Subgroup G) (π : B →* C) (hK : IsPGroup 2 π.ker)
    (hcop : (Nat.card π.ker).Coprime P.index) (ρ : P →* B) :
    Nat.card {φ : G →* B // φ.comp P.subtype = ρ} ≤
      Nat.card {ψ : G →* C // ψ.comp P.subtype = π.comp ρ} * Nat.card π.ker := by
  classical
  let X := {φ : G →* B // φ.comp P.subtype = ρ}
  let Y := {ψ : G →* C // ψ.comp P.subtype = π.comp ρ}
  let F (y : Y) := {φ : G →* B // φ.comp P.subtype = ρ ∧ π.comp φ = y.val}
  let : Finite (G →* B) :=
    Finite.of_injective (fun f : G →* B => (f : G → B)) DFunLike.coe_injective
  let : Finite (G →* C) :=
    Finite.of_injective (fun f : G →* C => (f : G → C)) DFunLike.coe_injective
  let := Fintype.ofFinite Y
  let reduce (x : X) : Y := ⟨π.comp x.val, congrArg (π.comp ·) x.property⟩
  let code (x : X) : Σ y : Y, F y := ⟨reduce x, ⟨x.val, x.property, rfl⟩⟩
  have hinj : Function.Injective code := fun _ _ h =>
    Subtype.ext (congrArg (fun z : Σ y : Y, F y => z.2.val) h)
  calc
    Nat.card X ≤ Nat.card (Σ y : Y, F y) := Nat.card_le_card_of_injective code hinj
    _ = ∑ y : Y, Nat.card (F y) := Nat.card_sigma
    _ ≤ ∑ _ : Y, Nat.card π.ker := Finset.sum_le_sum fun y _ =>
      card_hom_fixed_restriction_and_two_kernel_composite_le P π hK hcop ρ y.val
    _ = Nat.card Y * Nat.card π.ker := by simp [Nat.card_eq_fintype_card]

end Erdos1160

/-- info: 'Erdos1160.card_hom_fixed_restriction_and_two_kernel_composite_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_hom_fixed_restriction_and_two_kernel_composite_le
