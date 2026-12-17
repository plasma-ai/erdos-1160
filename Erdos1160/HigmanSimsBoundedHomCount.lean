module

public import Erdos1160.HigmanSimsGeneratingTuples
public import Erdos1160.NormalThreeRankCount
import Erdos1160.DihedralBinaryKernelCount
import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped BigOperators

/-- There are at most 2^(b*(y-b+1)) subgroups of exact order 2^b in a group of order 2^y. -/
theorem card_simsSubgroups_exactOrder_le (Y : Type*) [Group Y] [Finite Y] {y b : ℕ} (hY : Nat.card Y = 2 ^ y)
    (hb : b ≤ y) : Nat.card {K : Subgroup Y // Nat.card K = 2 ^ b} ≤ 2 ^ (b * (y - b + 1)) := by
  classical
  let I := {K : Subgroup Y // Nat.card K = 2 ^ b}
  let T (K : I) := {v : Fin b → K.val // closure (Set.range v) = ⊤}
  let f (x : (K : I) × T K) (j : Fin b) : Y := x.2.val j
  have hf (K : I) (v : T K) : closure (Set.range (f ⟨K, v⟩)) = K.val := by
    change closure (Set.range (K.val.subtype ∘ v.val)) = K.val
    rw [Set.range_comp, ← MonoidHom.map_closure, v.property, Subgroup.map_top, Subgroup.range_subtype]
  have hinj : Function.Injective f := by
    rintro ⟨K, v⟩ ⟨L, w⟩ he
    have hKL : K = L := Subtype.ext ((hf K v).symm.trans ((congrArg (fun z : Fin b → Y => closure (Set.range z)) he).trans (hf L w)))
    subst L
    have hvw : v = w := Subtype.ext (funext (fun j => Subtype.ext (congrFun he j)))
    cases hvw
    rfl
  let _ := Fintype.ofFinite I
  have hcount : Nat.card I * 2 ^ ((b - 1) * b) ≤ 2 ^ (y * b) := calc
    _ = ∑ _ : I, 2 ^ ((b - 1) * b) := by rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ K : I, Nat.card (T K) := Finset.sum_le_sum (fun K _ => card_simsGeneratingTuples_ge K.property)
    _ = Nat.card ((K : I) × T K) := Nat.card_sigma.symm
    _ ≤ Nat.card (Fin b → Y) := Nat.card_le_card_of_injective f hinj
    _ = _ := by rw [Nat.card_fun, Nat.card_fin, hY, pow_mul]
  have hexp : b * (y-b+1) + (b-1)*b = y*b := by
    cases b with
    | zero => simp
    | succ n => rw [Nat.mul_comm (n+1), ← Nat.add_mul]; congr 1; omega
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ ((b - 1) * b)) _ (Nat.two_pow_pos _)
  exact hcount.trans_eq (by rw [← pow_add, hexp])

/-- A homomorphism with small image lands in a subgroup of the prescribed order. -/
theorem card_simsBoundedMonoidHom_le (A Y : Type*) [Group A] [Group Y] [Finite A] [Finite Y]
    {x y b : ℕ} (hA : Nat.card A = 2 ^ x) (hY : Nat.card Y = 2 ^ y) (hb : b ≤ y) :
    Nat.card {f : A →* Y // Nat.card f.range ≤ 2 ^ b} ≤ 2 ^ (b * (x + y - b + 1)) := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let I := {K : Subgroup Y // Nat.card K = 2 ^ b}
  let (K : I) : Finite (A →* K.val) := Finite.of_injective (fun f : A →* K.val => (f : A → K.val)) DFunLike.coe_injective
  let T := {f : A →* Y // Nat.card f.range ≤ 2 ^ b}
  have hcover (f : T) : ∃ K : I, f.val.range ≤ K.val := by
    have hd : Nat.card f.val.range ∣ 2 ^ y := hY ▸ f.val.range.card_subgroup_dvd_card
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hrb : r ≤ b := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hr ▸ f.property)
    obtain ⟨K, hk, hi⟩ := Sylow.exists_subgroup_card_pow_prime_le 2 (by rw [hY]; exact pow_dvd_pow 2 hb) f.val.range hr hrb
    exact ⟨⟨K, hk⟩, hi⟩
  choose K hK using hcover
  let enc (f : T) : (I' : I) × (A →* I'.val) := ⟨K f, f.val.codRestrict (K f).val (fun a => hK f ⟨a, rfl⟩)⟩
  let dec (c : (I' : I) × (A →* I'.val)) : A →* Y := c.1.val.subtype.comp c.2
  have hinj : Function.Injective enc := fun _ _ h => Subtype.ext (congrArg dec h)
  have hsize (K : I) : Nat.card (A →* K.val) ≤ 2 ^ (b*x) := calc
    _ ≤ Nat.card K.val ^ Group.rank A := Erdos1160.card_monoidHom_le_card_pow_rank A K.val
    _ ≤ Nat.card K.val ^ x := Nat.pow_le_pow_right (Nat.card_pos) (rank_le_of_card_two_pow A hA)
    _ = _ := by rw [K.property, pow_mul]
  let _ := Fintype.ofFinite I
  calc
    _ ≤ Nat.card ((I' : I) × (A →* I'.val)) := Nat.card_le_card_of_injective enc hinj
    _ = ∑ K : I, Nat.card (A →* K.val) := Nat.card_sigma
    _ ≤ ∑ _ : I, 2 ^ (b*x) := Finset.sum_le_sum (fun K _ => hsize K)
    _ = Nat.card I * 2 ^ (b*x) := by rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, Nat.cast_id]
    _ ≤ 2 ^ (b*(y-b+1)) * 2 ^ (b*x) := Nat.mul_le_mul_right _ (card_simsSubgroups_exactOrder_le Y hY hb)
    _ = _ := by rw [← pow_add, ← Nat.mul_add]; congr 2; omega

/-- Two finite abelian layers admit this many choices for a graded adjoint of bounded image order. -/
theorem card_simsBoundedAddHom_le (A Y : Type*) [AddCommGroup A] [AddCommGroup Y] [Finite A] [Finite Y]
    {x y b : ℕ} (hA : Nat.card A = 2 ^ x) (hY : Nat.card Y = 2 ^ y) (hb : b ≤ y) :
    Nat.card {f : A →+ Y // Nat.card f.range ≤ 2 ^ b} ≤ 2 ^ (b * (x + y - b + 1)) := by
  let _ : Finite (Multiplicative A →* Multiplicative Y) :=
    Finite.of_injective (fun f : Multiplicative A →* Multiplicative Y => (f : Multiplicative A → Multiplicative Y)) DFunLike.coe_injective
  let enc (f : {f : A →+ Y // Nat.card f.range ≤ 2 ^ b}) :
      {h : Multiplicative A →* Multiplicative Y // Nat.card h.range ≤ 2 ^ b} := ⟨f.val.toMultiplicative, f.property⟩
  have hinj : Function.Injective enc := fun f g h => Subtype.ext (AddMonoidHom.toMultiplicative.injective (congrArg Subtype.val h))
  exact (Nat.card_le_card_of_injective enc hinj).trans (card_simsBoundedMonoidHom_le (Multiplicative A) (Multiplicative Y) hA hY hb)

end Erdos1160.Higman
