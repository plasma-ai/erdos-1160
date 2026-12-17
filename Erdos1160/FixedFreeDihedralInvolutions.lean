module

public import Erdos1160.FixedFreeDihedralFrattiniOrbits
public import Erdos1160.OrderThirtyTwoFrattiniInverters
import Erdos1160.HigmanClassTwoEffective

/-!
# Involutions lifting a binary dihedral inverter

For an elementary central Frattini subgroup of order four, a reflection
fixes at most two of its elements. The lifted basis of its quotient fixed
space then leaves at most two choices for each rotation-orbit seed.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem card_fixed_frattini_inverter_le_two {N : Type*} [Group N] [Finite N]
    (a b : MulAut N) (ha : a ^ 3 = 1) (hf : ∀ x : N, a x = x → x = 1)
    (hba : b * a = a⁻¹ * b) (hΦ : Nat.card (frattini N) = 4) :
    Nat.card {x : frattini N // b (x : N) = (x : N)} ≤ 2 := by
  let Φ := frattini N
  let p : Φ →* N := Φ.subtype
  let F := (b.toMonoidHom.comp p).eqLocus p
  change Nat.card F ≤ 2
  have hd : Nat.card F ∣ 4 := hΦ ▸ F.card_subgroup_dvd_card
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card F ∣ 2 ^ 2 from hd)
  suffices hk' : k ≤ 1 by
    rw [he]
    exact Nat.pow_le_pow_right (by decide) hk'
  by_contra! hk'
  have hk2 : k = 2 := by omega
  have htop : F = ⊤ := F.eq_top_of_card_eq (by rw [he, hk2, hΦ]; decide)
  let : Nontrivial Φ := Finite.one_lt_card_iff_nontrivial.mp (by rw [hΦ]; decide)
  obtain ⟨x, hx⟩ := exists_ne (1 : Φ)
  have hfix (y : Φ) : b (y : N) = y := show y ∈ F from htop.symm ▸ mem_top y
  have hax : a (x : N) ∈ Φ :=
    Subgroup.characteristic_iff_le_comap.mp inferInstance a x.property
  have haba : a (x : N) = a⁻¹ (x : N) := calc
    _ = b (a (x : N)) := (hfix ⟨a x, hax⟩).symm
    _ = a⁻¹ (b (x : N)) := DFunLike.congr_fun hba (x : N)
    _ = _ := by rw [hfix x]
  have ha2x : a (a (x : N)) = x :=
    (congrArg a haba).trans (a.apply_symm_apply x)
  have ha3x : a (a (a (x : N))) = x := DFunLike.congr_fun ha (x : N)
  rw [ha2x] at ha3x
  exact hx (Subtype.ext (hf x ha3x))

private theorem inverter_conj_pow {N : Type*} [Group N] (a b : MulAut N)
    (h : b * a = a⁻¹ * b) (i : ℕ) : b * a ^ i = (a⁻¹) ^ i * b := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc]

/-- At rank six, an involution inverting a fixed-point-free rotation has
at most eight lifts of each involutive Frattini inverter. -/
theorem card_fixed_free_dihedral_involutions_rank_six_le
    {N : Type*} [Group N] [Finite N] (hp : IsPGroup 2 N) (a : MulAut N)
    (ha : orderOf a = 3) (hf : ∀ x : N, a x = x → x = 1)
    (hR : Group.rank N = 6) (hΦ : Nat.card (frattini N) = 4)
    (hΦsq : ∀ x ∈ frattini N, x ^ 2 = 1)
    (hact : ∀ g h : MulAut N, frattiniQuotientMulAut N g = frattiniQuotientMulAut N h →
      ∀ x ∈ frattini N, g x = h x) :
    Nat.card {b : MulAut N // b ^ 2 = 1 ∧ b * a = a⁻¹ * b} ≤ 1395 * 8 := by
  classical
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let φ := frattiniQuotientMulAut N
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let ρ : MulAut Q ≃* (V ≃ₗ[ZMod 2] V) :=
    (MulAut.congr e).trans (binaryMulAutLinearEquiv V)
  let α := ρ (φ a)
  let J := {b : MulAut N // b ^ 2 = 1 ∧ b * a = a⁻¹ * b}
  let K := BinaryInverters α
  let : Finite (MulAut N) := Finite.of_injective (fun b : MulAut N => (b : N → N)) DFunLike.coe_injective
  let : Finite (V ≃ₗ[ZMod 2] V) :=
    Finite.of_injective (fun b : V ≃ₗ[ZMod 2] V => (b : V → V)) DFunLike.coe_injective
  let : Fintype K := Fintype.ofFinite K
  let f (b : J) : K := ⟨ρ (φ b.val), by rw [← map_pow, ← map_pow, b.property.1, map_one, map_one], by
    change ρ (φ b.val) * ρ (φ a) = (ρ (φ a))⁻¹ * ρ (φ b.val)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul, b.property.2]⟩
  have ha3 : a ^ 3 = 1 := ha ▸ pow_orderOf_eq_one a
  have hα : α ^ 3 = 1 := by change (ρ (φ a)) ^ 3 = 1; rw [← map_pow, ← map_pow, ha3, map_one, map_one]
  have hαf (x : V) (hx : α x = x) : x = 0 := by
    let y := e.symm (Multiplicative.ofAdd x)
    have hy : e y = Multiplicative.ofAdd x := e.apply_symm_apply _
    have hyq : φ a y = y := e.injective (by
      change e (φ a (e.symm (Multiplicative.ofAdd x))) = e y
      rw [hy]
      exact congrArg Multiplicative.ofAdd hx)
    obtain ⟨z, hz, hza⟩ := exists_frattini_fixed_lift hp a ha y hyq
    have hy1 : y = 1 := by rw [← hz, hf z hza, map_one]
    exact Multiplicative.ofAdd.injective (by rw [← hy, hy1, map_one]; rfl)
  have hdim : Module.finrank (ZMod 2) V = 6 := by simp [V, Module.finrank_fintype_fun_eq_card, hR]
  have hK : Nat.card K ≤ 1395 := by
    calc
      _ ≤ Nat.card {F : Higman.DimSubspace V 3 // F.val.map α.toLinearMap ≠ F.val} :=
        card_binary_inverters_le_moved_subspaces hα hαf (by decide) hdim
      _ ≤ Nat.card (Higman.DimSubspace V 3) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = _ := by rw [Higman.card_dimSubspace_eq_gaussCard, hdim, ← Higman.gaussProduct_eq_gaussCard]; decide +kernel
  have hfibre (β : K) : Nat.card {b : J // f b = β} ≤ 8 := by
    let F := {b : J // f b = β}
    by_cases hh : Nonempty F
    · obtain ⟨b₀⟩ := hh
      let b := b₀.val.val
      have hb2 : φ b ^ 2 = 1 := by rw [← map_pow, b₀.val.property.1, map_one]
      have hba : b * a = a⁻¹ * b := b₀.val.property.2
      obtain ⟨m, u, hm, hu, hgen⟩ :=
        exists_frattini_orbit_generators_fixed_mod_of_fixed_free_dihedral hp a b ha hf hb2 hba
      have hm3 : m = 3 := by omega
      subst m
      let X := {x : frattini N // b (x : N) = x}
      have hab (g : F) : φ g.val.val = φ b := ρ.injective
        (congrArg Subtype.val (g.property.trans b₀.property.symm))
      let delta (g : F) (i : Fin 3) : frattini N := ⟨g.val.val (u i) / u i,
        QuotientGroup.eq_iff_div_mem.mp (by
          change φ g.val.val (QuotientGroup.mk' (frattini N) (u i)) =
            QuotientGroup.mk' (frattini N) (u i)
          rw [hab g, hu i])⟩
      have hnorm (g : F) (i : Fin 3) : b (delta g i : N) = (delta g i : N) := by
        let c := g.val.val
        have hc2 : c (c (u i)) = u i := DFunLike.congr_fun g.val.property.1 (u i)
        rw [← hact c b (hab g) _ (delta g i).property]
        change c (c (u i) / u i) = c (u i) / u i
        rw [map_div, hc2, ← inv_div]
        exact eq_inv_of_mul_eq_one_right (by simpa only [← pow_two] using hΦsq _ (delta g i).property) |>.symm
      let code (g : F) (i : Fin 3) : X := ⟨delta g i, hnorm g i⟩
      have hi : Function.Injective code := by
        intro g h he
        have hv (i : Fin 3) : g.val.val (u i) = h.val.val (u i) := by
          apply div_left_inj.mp
          exact congrArg (fun x : X => (x.val : N)) (congrFun he i)
        have hHom : g.val.val.toMonoidHom = h.val.val.toMonoidHom := by
          apply MonoidHom.eq_of_eqOn_dense hgen
          rintro _ ⟨⟨j, i⟩, rfl⟩
          change g.val.val ((a ^ (j : ℕ)) (u i)) = h.val.val ((a ^ (j : ℕ)) (u i))
          have h1 := DFunLike.congr_fun (inverter_conj_pow a g.val.val g.val.property.2 j.val) (u i)
          have h2 := DFunLike.congr_fun (inverter_conj_pow a h.val.val h.val.property.2 j.val) (u i)
          exact h1.trans ((congrArg ((a⁻¹) ^ j.val) (hv i)).trans h2.symm)
        exact Subtype.ext (Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun hHom x))
      calc
        _ ≤ Nat.card (Fin 3 → X) := Nat.card_le_card_of_injective code hi
        _ = Nat.card X ^ 3 := by rw [Nat.card_fun, Nat.card_fin]
        _ ≤ 8 := Nat.pow_le_pow_left (card_fixed_frattini_inverter_le_two a b ha3 hf hba hΦ) 3
    · let : IsEmpty F := not_nonempty_iff.mp hh
      change Nat.card F ≤ 8
      simp
  calc
    _ = Nat.card (Σ β : K, {b : J // f b = β}) := Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = ∑ β : K, Nat.card {b : J // f b = β} := Nat.card_sigma
    _ ≤ ∑ _ : K, 8 := Finset.sum_le_sum fun β _ => hfibre β
    _ = Nat.card K * 8 := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hK

end Erdos1160

/-- info: 'Erdos1160.card_fixed_free_dihedral_involutions_rank_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_fixed_free_dihedral_involutions_rank_six_le
