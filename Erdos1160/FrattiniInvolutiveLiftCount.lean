module

public import Erdos1160.BinarySquareZeroCount
public import Erdos1160.FrattiniAutomorphism
public import Erdos1160.FrattiniCoordinates
import Mathlib.Tactic.Linarith

/-!
# Automorphisms with involutive Frattini action

The action on the binary quotient is counted by rank. Each action lifts
to at most the size of the kernel of the Frattini action.
-/

@[expose] public section

namespace Erdos1160

private theorem card_preimage_le_mul_card_ker {G H : Type*} [Group G] [Finite G] [Group H]
    [Finite H] (f : G →* H) (s : Set H) :
    Nat.card (f ⁻¹' s : Set G) ≤ Nat.card s * Nat.card f.ker := by
  classical
  let image (x : (f ⁻¹' s : Set G)) : s := ⟨f x.val, x.property⟩
  let I := Set.range image
  let lift (u : I) := u.property.choose
  let key (x : (f ⁻¹' s : Set G)) : I := ⟨image x, x, rfl⟩
  let code (x : (f ⁻¹' s : Set G)) : I × f.ker :=
    ⟨key x, ⟨x.val / (lift (key x)).val, by
      have h : f (lift (key x)).val = f x.val :=
        congrArg Subtype.val (key x).property.choose_spec
      change f (x.val / (lift (key x)).val) = 1
      rw [map_div, h, div_self']⟩⟩
  have hinj : Function.Injective code := by
    intro x y h
    have hkey : key x = key y := congrArg Prod.fst h
    have he := congrArg (fun a : I × f.ker => a.2.val) h
    change x.val / (lift (key x)).val = y.val / (lift (key y)).val at he
    rw [← hkey, div_eq_mul_inv, div_eq_mul_inv] at he
    exact Subtype.ext (mul_right_cancel he)
  calc
    _ ≤ Nat.card (I × f.ker) := Nat.card_le_card_of_injective code hinj
    _ = Nat.card I * Nat.card f.ker := Nat.card_prod _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
      (fun u : I => (u : s)) Subtype.val_injective)

private theorem twice_rank_complement_le (d r : ℕ) (hr : r ≤ d) :
    2 * (r * (d - r)) ≤ d ^ 2 / 2 := by
  let k := d - r
  have hd : r + k = d := Nat.add_sub_of_le hr
  have hs : 4 * (r * k) ≤ (r + k) ^ 2 := by
    exact_mod_cast (show (4 : ℤ) * ((r : ℤ) * k) ≤ ((r : ℤ) + k) ^ 2 by
      nlinarith only [sq_nonneg ((r : ℤ) - k)])
  rw [hd] at hs
  change 2 * (r * k) ≤ d ^ 2 / 2
  refine (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 ?_
  calc
    2 * (r * k) * 2 = 4 * (r * k) := by ring
    _ ≤ _ := hs

private theorem card_binary_involutions_le (V : Type*) [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] :
    Nat.card {e : V ≃ₗ[ZMod 2] V // Function.Involutive e} ≤
      4 * (Module.finrank (ZMod 2) V + 1) * 2 ^ (Module.finrank (ZMod 2) V ^ 2 / 2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective (fun e : V ≃ₗ[ZMod 2] V => (e : V → V))
    DFunLike.coe_injective
  let d := Module.finrank (ZMod 2) V
  let A := {e : V ≃ₗ[ZMod 2] V // Function.Involutive e}
  let rank (e : A) := Module.finrank (ZMod 2) (e.val.toLinearMap + LinearMap.id).range
  let C (r : Fin (d + 1)) := {e : V ≃ₗ[ZMod 2] V // Function.Involutive e ∧
    Module.finrank (ZMod 2) (e.toLinearMap + LinearMap.id).range = r.val}
  let code (e : A) : Σ r, C r :=
    ⟨⟨rank e, Nat.lt_succ_of_le (Submodule.finrank_le _)⟩, ⟨e.val, e.property, rfl⟩⟩
  have hinj : Function.Injective code := by
    intro e e' h
    exact Subtype.ext (congrArg (fun c : Σ r, C r => c.2.val) h)
  have hcount (r : Fin (d + 1)) : Nat.card (C r) ≤ 4 * 2 ^ (d ^ 2 / 2) :=
    (card_binary_involutive_linear_equiv_rank_le r.val).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (twice_rank_complement_le d r.val (Nat.le_of_lt_succ r.isLt))))
  calc
    Nat.card A ≤ Nat.card (Σ r, C r) := Nat.card_le_card_of_injective code hinj
    _ = ∑ r, Nat.card (C r) := Nat.card_sigma
    _ ≤ ∑ _ : Fin (d + 1), 4 * 2 ^ (d ^ 2 / 2) := Finset.sum_le_sum fun r _ => hcount r
    _ = _ := by
      simp only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      change (d + 1) * (4 * 2 ^ (d ^ 2 / 2)) = 4 * (d + 1) * 2 ^ (d ^ 2 / 2)
      ac_rfl

private theorem card_frattini_involutions_le {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) :
    Nat.card {f : MulAut (P ⧸ frattini P) // f ^ 2 = 1} ≤
      4 * (Group.rank P + 1) * 2 ^ (Group.rank P ^ 2 / 2) := by
  let d := Group.rank P
  let V := Fin d → ZMod 2
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  let t : MulAut (P ⧸ frattini P) ≃* Multiplicative (AddAut V) :=
    (MulAut.congr e).trans (MulAutMultiplicative V)
  let A := {f : MulAut (P ⧸ frattini P) // f ^ 2 = 1}
  let B := {e : V ≃ₗ[ZMod 2] V // Function.Involutive e}
  let code (a : A) : B :=
    ⟨LinearEquiv.ofBijective ((t a.val).toAdd.toAddMonoidHom.toZModLinearMap 2)
        (t a.val).toAdd.bijective, by
      have hs : t a.val * t a.val = 1 := by rw [← pow_two, ← map_pow, a.property, map_one]
      intro x
      exact congrArg (fun z : Multiplicative (AddAut V) => z.toAdd x) hs⟩
  have hinj : Function.Injective code := by
    intro a b h
    apply Subtype.ext
    apply t.injective
    apply AddEquiv.ext
    intro x
    exact congrArg (fun z : B => z.val x) h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective (fun e : V ≃ₗ[ZMod 2] V => (e : V → V))
    DFunLike.coe_injective
  have hdim : Module.finrank (ZMod 2) V = d := by
    change Module.finrank (ZMod 2) (Fin d → ZMod 2) = d
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hcount := card_binary_involutions_le V
  rw [hdim] at hcount
  exact (Nat.card_le_card_of_injective code hinj).trans hcount

/-- Each given Frattini action lifts to at most `2 ^ (d * (n - d))`
automorphisms of a finite 2-group of order `2 ^ n` and rank `d`. -/
theorem card_preimage_frattiniQuotientMulAut_le (P : Type*) [Group P] [Finite P]
    (hP : IsPGroup 2 P) {n : ℕ} (hcard : Nat.card P = 2 ^ n)
    (s : Set (MulAut (P ⧸ frattini P))) :
    Nat.card ((frattiniQuotientMulAut P) ⁻¹' s : Set (MulAut P)) ≤
      Nat.card s * 2 ^ (Group.rank P * (n - Group.rank P)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut P) := Finite.of_injective (fun f : MulAut P => (f : P → P))
    DFunLike.coe_injective
  let K := P ⧸ frattini P
  let : Finite K := Finite.of_surjective (QuotientGroup.mk' (frattini P))
    (QuotientGroup.mk'_surjective _)
  let : Finite (MulAut K) := Finite.of_injective (fun f : MulAut K => (f : K → K))
    DFunLike.coe_injective
  let f := frattiniQuotientMulAut P
  let d := Group.rank P
  obtain ⟨k, hk⟩ := (hP.to_subgroup (frattini P)).exists_card_eq
  have hprod := (frattini P).card_mul_index
  rw [(frattini P).index_eq_card, card_frattini_quotient_two_pow_rank hP, hk, ← pow_add, hcard]
    at hprod
  have hd : k + d = n := Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) hprod
  have hsub : k = n - d := by omega
  have hdiv := card_ker_frattiniQuotientMulAut_dvd P
  rw [hk, hsub, ← pow_mul, mul_comm (n - d) d] at hdiv
  have hkernel : Nat.card f.ker ≤ 2 ^ (d * (n - d)) :=
    Nat.le_of_dvd (by positivity) hdiv
  exact (card_preimage_le_mul_card_ker f s).trans (Nat.mul_le_mul_left _ hkernel)

/-- For a finite 2-group of order `2 ^ n` and rank `d`, the automorphisms
whose Frattini actions square to the identity number at most
`4 * (d + 1) * 2 ^ (d * (n - d) + d ^ 2 / 2)`. -/
theorem card_mulAut_frattini_involutive_le (P : Type*) [Group P] [Finite P]
    (hP : IsPGroup 2 P) {n : ℕ} (hcard : Nat.card P = 2 ^ n) :
    Nat.card {f : MulAut P // frattiniQuotientMulAut P f ^ 2 = 1} ≤
      4 * (Group.rank P + 1) * 2 ^ (Group.rank P * (n - Group.rank P) + Group.rank P ^ 2 / 2) := by
  let K := P ⧸ frattini P
  let f := frattiniQuotientMulAut P
  let s : Set (MulAut K) := {g | g ^ 2 = 1}
  let d := Group.rank P
  calc
    Nat.card (f ⁻¹' s : Set (MulAut P)) ≤ Nat.card s * 2 ^ (d * (n - d)) :=
      card_preimage_frattiniQuotientMulAut_le P hP hcard s
    _ ≤ (4 * (d + 1) * 2 ^ (d ^ 2 / 2)) * 2 ^ (d * (n - d)) :=
      Nat.mul_le_mul_right _ (card_frattini_involutions_le hP)
    _ = 4 * (d + 1) * 2 ^ (d * (n - d) + d ^ 2 / 2) := by
      rw [mul_assoc (4 * (d + 1)), ← pow_add, add_comm (d ^ 2 / 2)]

/-- A size-only form of the Frattini action bound for uniform kernel counts. -/
theorem card_mulAut_frattini_involutive_le_of_card (P : Type*) [Group P] [Finite P]
    (hP : IsPGroup 2 P) {n : ℕ} (hcard : Nat.card P = 2 ^ n) :
    Nat.card {f : MulAut P // frattiniQuotientMulAut P f ^ 2 = 1} ≤
      4 * (n + 1) * 2 ^ (n ^ 2 / 2) := by
  let d := Group.rank P
  have hdiv : 2 ^ d ∣ 2 ^ n := by
    have h := (frattini P).index_dvd_card
    rwa [(frattini P).index_eq_card, card_frattini_quotient_two_pow_rank hP, hcard] at h
  have hd : d ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (Nat.le_of_dvd (by positivity) hdiv)
  let k := n - d
  have hnk : d + k = n := Nat.add_sub_of_le hd
  have hsq : 2 * (d * k) + d ^ 2 ≤ n ^ 2 := by
    rw [← hnk]
    exact_mod_cast (show (2 : ℤ) * ((d : ℤ) * k) + (d : ℤ) ^ 2 ≤ ((d : ℤ) + k) ^ 2 by
      nlinarith only [sq_nonneg (k : ℤ)])
  have he : d * (n - d) + d ^ 2 / 2 ≤ n ^ 2 / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    change (d * k + d ^ 2 / 2) * 2 ≤ n ^ 2
    omega
  exact (card_mulAut_frattini_involutive_le P hP hcard).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hd))
      (Nat.pow_le_pow_right (by decide) he))

end Erdos1160

/-- info: 'Erdos1160.card_mulAut_frattini_involutive_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_mulAut_frattini_involutive_le

/-- info: 'Erdos1160.card_mulAut_frattini_involutive_le_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_mulAut_frattini_involutive_le_of_card
