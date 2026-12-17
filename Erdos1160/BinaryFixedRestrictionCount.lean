module

public import Erdos1160.SylowCoinducedSummand
public import Erdos1160.BinaryTernaryInverterBounds

/-! # Counting binary linear actions with a prescribed Sylow restriction -/

@[expose] public section

open Representation

namespace Erdos1160

/-- Evaluation on inverse coset representatives determines the whole coinduced function. -/
theorem card_coinduced_le {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] (P : Subgroup G) (σ : Representation (ZMod 2) P V) :
    Nat.card (coind P.subtype σ).asModule ≤ (Nat.card V) ^ P.index := by
  classical
  let W := (coind P.subtype σ).asModule
  let f (w : W) (x : G ⧸ P) := ((coind P.subtype σ).asModuleEquiv w).1 x.out⁻¹
  have hi : Function.Injective f := by
    intro w z h
    apply (coind P.subtype σ).asModuleEquiv.injective
    apply Subtype.ext
    funext g
    obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul P g⁻¹
    have he := congrFun h (QuotientGroup.mk g⁻¹)
    dsimp only [f] at he
    rw [hp, mul_inv_rev, inv_inv] at he
    have hw := ((coind P.subtype σ).asModuleEquiv w).2 p⁻¹ g
    have hz := ((coind P.subtype σ).asModuleEquiv z).2 p⁻¹ g
    exact (σ.apply_bijective p⁻¹).injective (hw.symm.trans (he.trans hz))
  simpa only [Nat.card_fun, ← P.index_eq_card] using Nat.card_le_card_of_injective f hi

/-- Each isomorphism class of extensions of the restriction costs at most one change of basis. -/
theorem card_binary_aut_fixed_restriction_le_of_compatible_classes
    {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (P : Subgroup G) (ρ : P →* MulAut (Multiplicative V))
    (B : ℕ) (hs : ∀ (J : Type) [Finite J] (S : J → Representation (ZMod 2) G V),
      (∀ j, (S j).comp P.subtype = LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
        ((binaryMulAutLinearEquiv V).toMonoidHom.comp ρ)) →
      (∀ i j, Nonempty ((S i).asModule ≃ₗ[MonoidAlgebra (ZMod 2) G] (S j).asModule) → i = j) → Nat.card J ≤ B) :
    Nat.card {φ : G →* MulAut (Multiplicative V) // φ.comp P.subtype = ρ} ≤
      B * Nat.card (MulAut (Multiplicative V)) := by
  classical
  let X := {φ : G →* MulAut (Multiplicative V) // φ.comp P.subtype = ρ}
  let A := MonoidAlgebra (ZMod 2) G
  let lin : MulAut (Multiplicative V) →* Module.End (ZMod 2) V :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (binaryMulAutLinearEquiv V).toMonoidHom
  let r (x : X) : Representation (ZMod 2) G V := lin.comp x.1
  let s : Setoid X := ⟨fun x y => Nonempty ((r x).asModule ≃ₗ[A] (r y).asModule),
    ⟨fun _ => ⟨LinearEquiv.refl _ _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩⟩
  let J := Quotient s
  let j (x : X) : J := Quotient.mk s x
  let : Finite (MulAut (Multiplicative V)) := Finite.of_injective (fun f : MulAut (Multiplicative V) => (f : _ → _)) DFunLike.coe_injective
  let : Finite X := Finite.of_injective (fun f : X => (f.1 : G → MulAut (Multiplicative V))) (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  have hJ : Nat.card J ≤ B := by
    apply hs J (fun k => r k.out)
    · intro k
      exact show (lin.comp k.out.1).comp P.subtype = lin.comp ρ by rw [MonoidHom.comp_assoc, k.out.2]
    · intro x y h
      exact x.out_eq.symm.trans ((Quotient.sound (s := s) h).trans y.out_eq)
  let E (x : X) : (r x).asModule ≃ₗ[A] (r (j x).out).asModule :=
    (show s x (j x).out from Quotient.exact (j x).out_eq.symm).some
  let e (x : X) := AddEquiv.toMultiplicative (((r x).asModuleEquiv.toAddEquiv.symm.trans (E x).toAddEquiv).trans
    (r (j x).out).asModuleEquiv.toAddEquiv)
  have hc (x : X) (g : G) (v : Multiplicative V) : e x (x.1 g v) = (j x).out.1 g (e x v) := by
    have hm := (E x).map_smul (MonoidAlgebra.of (ZMod 2) G g) ((r x).asModuleEquiv.symm (Multiplicative.toAdd v))
    rw [← (r x).asModuleEquiv_symm_map_rho] at hm
    let w := (E x) ((r x).asModuleEquiv.symm (Multiplicative.toAdd v))
    have hb := (r (j x).out).asModuleEquiv_symm_map_rho g ((r (j x).out).asModuleEquiv w)
    exact congrArg (fun a => Multiplicative.ofAdd ((r (j x).out).asModuleEquiv a)) (hm.trans hb.symm)
  let code (x : X) := (j x, e x)
  have hcode : Function.Injective code := by
    intro x y h
    have hJ : j x = j y := congrArg Prod.fst h
    have he : e x = e y := congrArg Prod.snd h
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    apply MulEquiv.ext
    intro v
    apply (e x).injective
    rw [hc x, he, hc y, hJ]
  exact (Nat.card_le_card_of_injective code hcode).trans
    (by rw [Nat.card_prod]; exact Nat.mul_le_mul_right _ hJ)

/-- Each isomorphism class of extensions of the restriction costs at most one change of basis. -/
theorem card_binary_aut_fixed_restriction_le_of_summand_count
    {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (P : Subgroup G) (ho : Odd P.index) (ρ : P →* MulAut (Multiplicative V))
    (hs : ∀ (W : Type) [AddCommGroup W] [Module (MonoidAlgebra (ZMod 2) G) W] [Finite W]
      (J : Type) [Finite J] (S : J → Type) [∀ j, AddCommGroup (S j)] [∀ j, Module (MonoidAlgebra (ZMod 2) G) (S j)],
      (∀ j, ∃ (i : S j →ₗ[MonoidAlgebra (ZMod 2) G] W) (r : W →ₗ[MonoidAlgebra (ZMod 2) G] S j), r.comp i = LinearMap.id) →
      (∀ i j, Nonempty (S i ≃ₗ[MonoidAlgebra (ZMod 2) G] S j) → i = j) → Nat.card J ≤ Nat.card W) :
    Nat.card {φ : G →* MulAut (Multiplicative V) // φ.comp P.subtype = ρ} ≤
      Nat.card V ^ P.index * Nat.card (MulAut (Multiplicative V)) := by
  classical
  let σ := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ((binaryMulAutLinearEquiv V).toMonoidHom.comp ρ)
  let W := (coind P.subtype σ).asModule
  let : Finite W := Finite.of_injective (fun w : W => ((coind P.subtype σ).asModuleEquiv w).1)
    (Subtype.val_injective.comp (coind P.subtype σ).asModuleEquiv.injective)
  apply card_binary_aut_fixed_restriction_le_of_compatible_classes
  intro J _ S hres hd
  apply (hs W J (fun j => (S j).asModule) (fun j => exists_split_coinduced_restriction P ho σ (S j) (hres j)) hd).trans
  exact card_coinduced_le P σ

end Erdos1160
