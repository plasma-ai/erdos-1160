module

public import Erdos1160.PrimeOrderPermutationInventory

/-! # Permutation counts for the order-five generating partner -/

@[expose] public section

open Equiv Finset

namespace Erdos1160.Order25920

/-- Fixed points are excluded in the degree-40 actions. -/
def FiveMover {Y : Type} (free : Bool) (t : Perm Y) : Prop :=
  orderOf t = 5 ∧ (free = true → ∀ y, t y ≠ y)

theorem fiveMover_conj {Y : Type} {t : Perm Y} {free : Bool} (z : Perm Y) (ht : FiveMover free t) :
    FiveMover free (MulAut.conj z t) := by
  refine ⟨((MulAut.conj z).orderOf_eq t).trans ht.1,?_⟩
  intro h y bad
  apply ht.2 h (z⁻¹ y)
  apply z.injective
  change z (t (z⁻¹ y)) = z (z⁻¹ y)
  exact bad.trans (show z (z⁻¹ y) = y from congrArg (fun p : Perm Y => p y) (mul_inv_cancel z)).symm

def ordinaryDegrees : Finset ℕ := {16,18,20,24,27,30,32,36}

def fiveBudget : ℕ → ℕ
  | 16 => 28478346624
  | 18 => 1425925698624
  | 20 => 189239120970624
  | 24 => 1725747644222610624
  | 27 => 14662555575762335280624
  | 30 => 29477413354747406792640624
  | 32 => 11833963151873965419252090624
  | 36 => 990694911430569789384058384890624
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem ordinary_five_le {Y : Type} [Finite Y] {d : ℕ} (hY : Nat.card Y = d)
    (hd : d ∈ ordinaryDegrees) : Nat.card {t : Perm Y // FiveMover false t} ≤ fiveBudget d := by
  classical
  let e := (Finite.equivFin Y).trans (finCongr hY)
  let f (t : {t : Perm Y // FiveMover false t}) : {z : Perm (Fin d) // orderOf z = 5} :=
    ⟨e.permCongrHom t.val,(e.permCongrHom.orderOf_eq _).trans t.property.1⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext
    (e.permCongrHom.injective (congrArg (fun t : {z : Perm (Fin d) // orderOf z = 5} => t.val) h))
  have cap := card_prime_order_permutations_le_type_sum (d := d) Nat.prime_five
  simp_rw [Perm.card_of_cycleType,Fintype.card_fin] at cap
  apply (Nat.card_le_card_of_injective f inj).trans (cap.trans ?_)
  simp only [ordinaryDegrees,mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 8192 in
/-- A fixed-point-free permutation of order five in degree 40 has eight five-cycles. -/
theorem free_five_le {Y : Type} [Finite Y] (hY : Nat.card Y = 40) :
    Nat.card {t : Perm Y // FiveMover true t} ≤ 51804144968120491069562620291816882176 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let := Fintype.ofFinite Y
  let M : Finset (Perm Y) := {z | z.cycleType = Multiset.replicate 8 5}
  have into (t : {t : Perm Y // FiveMover true t}) : t.val ∈ M := by
    have ord := t.property.1
    have cube := Perm.cycleType_of_pow_prime_eq_one (p := 5) (show t.val^5 = 1 from ord ▸ pow_orderOf_eq_one _)
    have univ : t.val.support = Finset.univ := by
      ext y
      simp [Perm.mem_support,t.property.2 rfl y]
    have sum := t.val.sum_cycleType
    rw [cube,Multiset.sum_replicate,univ,card_univ,← Nat.card_eq_fintype_card,hY] at sum
    have eight : t.val.cycleType.card = 8 := by simp only [nsmul_eq_mul,Nat.cast_id] at sum; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [eight] at cube; exact cube⟩
  let f (t : {t : Perm Y // FiveMover true t}) : M := ⟨t.val,into t⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun q : M => q.val) h)
  have cap := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_finsetCard] at cap
  apply cap.trans
  change #{z : Perm Y | z.cycleType = Multiset.replicate 8 5} ≤ _
  rw [Perm.card_of_cycleType,← Nat.card_eq_fintype_card,hY]
  decide +kernel

end Erdos1160.Order25920
