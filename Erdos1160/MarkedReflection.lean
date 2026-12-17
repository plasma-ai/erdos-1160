module

public import Erdos1160.MarkedInverters
public import Erdos1160.FrattiniAutomorphism
import Mathlib.Tactic.Group

/-! # Lifting a reflection action and its square together -/

@[expose] public section

namespace Erdos1160

variable {N : Type*} [Group N] [Finite N]

abbrev MarkedReflection (a : MulAut N) :=
  {p : MulAut N × N // (frattiniQuotientMulAut N p.1) ^ 2 = 1 ∧
    p.1 * a = a⁻¹ * p.1 ∧ a p.2 = p.2 ∧ p.1 p.2 = p.2}

theorem card_marked_reflection_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : MulAut N) (e : (N ⧸ frattini N) ≃* Multiplicative V) :
    let f := frattiniQuotientMulAut N
    let α := binaryMulAutLinearEquiv V (MulAut.congr e (f a))
    Nat.card (MarkedReflection a) ≤
      Nat.card {p : BinaryInverters α × V // α p.2 = p.2 ∧ p.1.val p.2 = p.2} *
        Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) *
        Nat.card {x : frattini N // a (x : N) = (x : N)} := by
  classical
  let f := frattiniQuotientMulAut N
  let t := (MulAut.congr e).trans (binaryMulAutLinearEquiv V)
  let α := t (f a)
  let u := e.toEquiv.trans Multiplicative.toAdd
  let v (x : N) := u (QuotientGroup.mk x)
  let : Finite (MulAut N) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hv (b : MulAut N) (x : N) (hx : b x = x) : t (f b) (v x) = v x := by
    change (e (f b (e.symm (e (QuotientGroup.mk x))))).toAdd = (e (QuotientGroup.mk x)).toAdd
    rw [e.symm_apply_apply]
    change (e (QuotientGroup.mk (b x))).toAdd = _
    rw [hx]
  let A := MarkedReflection a
  let B := {p : BinaryInverters α × V // α p.2 = p.2 ∧ p.1.val p.2 = p.2}
  let C := (Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker
  let D := {x : frattini N // a (x : N) = (x : N)}
  let q (p : A) : B := ⟨⟨⟨t (f p.val.1), by
    rw [← map_pow, show f p.val.1 ^ 2 = 1 from p.property.1, map_one], by
    change t (f p.val.1) * t (f a) = (t (f a))⁻¹ * t (f p.val.1)
    rw [← map_mul, ← map_mul, p.property.2.1, map_mul, map_inv, map_mul, map_inv]⟩,
    v p.val.2⟩, hv a _ p.property.2.2.1, hv _ _ p.property.2.2.2⟩
  let X := Set.range q
  let r (p : A) : X := ⟨q p, p, rfl⟩
  have hr (x : X) : ∃ p : A, q p = x.val := x.property
  choose s hs using hr
  let b (p : A) := (s (r p)).val.1
  let x (p : A) := (s (r p)).val.2
  let z (p : A) := (b p)⁻¹ * p.val.1
  have hz (p : A) : f (z p) = 1 := by
    have h : f (b p) = f p.val.1 := t.injective (congrArg (fun w : B => w.val.1.val) (hs (r p)))
    unfold z
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hzc (p : A) : z p ∈ Subgroup.centralizer ({a} : Set (MulAut N)) := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have hc : b p * a = a⁻¹ * b p := (s (r p)).property.2.1
    have hcom : (b p)⁻¹ * a⁻¹ = a * (b p)⁻¹ := by
      calc
        _ = (b p)⁻¹ * (a⁻¹ * b p) * (b p)⁻¹ := by group
        _ = _ := by rw [← hc]; group
    unfold z
    rw [mul_assoc, p.property.2.1, ← mul_assoc, hcom, mul_assoc]
  have hx (p : A) : x p / p.val.2 ∈ frattini N :=
    QuotientGroup.eq_iff_div_mem.mp (u.injective (congrArg (fun w : B => w.val.2) (hs (r p))))
  let code (p : A) : X × C × D :=
    ⟨r p, ⟨⟨z p, hz p⟩, hzc p⟩, ⟨⟨x p / p.val.2, hx p⟩, by
      change a (x p / p.val.2) = x p / p.val.2
      rw [map_div, p.property.2.2.1, show a (x p) = x p from (s (r p)).property.2.2.1]⟩⟩
  have hinj : Function.Injective code := by
    intro p w h
    have he : r p = r w := congrArg Prod.fst h
    have hb : z p = z w := congrArg (fun v : X × C × D => v.2.1.val.val) h
    have hy : x p / p.val.2 = x w / w.val.2 := congrArg (fun v : X × C × D => v.2.2.val.val) h
    unfold z b at hb
    unfold x at hy
    rw [he, mul_right_inj] at hb
    rw [he, div_right_inj] at hy
    exact Subtype.ext (Prod.ext hb hy)
  have h := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_prod, Nat.card_prod, ← mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)))

end Erdos1160

/-- info: 'Erdos1160.card_marked_reflection_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_marked_reflection_le
