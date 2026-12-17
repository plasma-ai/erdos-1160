module

public import Erdos1160.AbelianNineInventory
public import Erdos1160.OrderEightyOneInvolutionBudget
import all Erdos1160.SolvableNormalElementary
import Erdos1160.SplitActionCount
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Orbit stabilizer counts for non-elementary groups of order 81 -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order25920

/-- Counting kernels of characters preserves the exponent given by the generator rank. -/
theorem card_index_prime_subgroups_le_rank {V : Type*} [Group V] [Finite V] {p a : ℕ}
    (hp : p.Prime) (hV : Nat.card V = p ^ a) (hmin : (p ^ a).minFac = p) :
    Nat.card {H : Subgroup V // H.index = p} ≤ p ^ Group.rank V / (p - 1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let B := Multiplicative (ZMod p)
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Finite B := inferInstanceAs (Finite (Multiplicative (ZMod p)))
  let : Finite (V →* B) := Finite.of_injective (fun f : V →* B => (f : V → B)) DFunLike.coe_injective
  have hB : Nat.card B = p := by simp [B]
  let T := {H : Subgroup V // H.index = p}
  have hex (t : T) : ∃ f : V →* B, f.ker = t.val ∧ Function.Surjective f := by
    let H := t.val
    let : H.Normal := Subgroup.normal_of_index_eq_minFac_card (t.property.trans (by rw [hV, hmin]))
    have hq : Nat.card (V ⧸ H) = p := H.index_eq_card.symm.trans t.property
    let e : (V ⧸ H) ≃* B := mulEquivOfPrimeCardEq hq hB
    refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' H), ?_, e.surjective.comp (QuotientGroup.mk'_surjective H)⟩
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let φ (t : T) := (hex t).choose
  let f (t : T × MulAut B) := t.2.toMonoidHom.comp (φ t.1)
  have hker (t : T × MulAut B) : (f t).ker = t.1.val :=
    (MonoidHom.ker_comp_of_injective _ _ t.2.injective).trans (hex t.1).choose_spec.1
  have hi : Function.Injective f := by
    rintro ⟨t, a⟩ ⟨s, b⟩ he
    have hh : t = s := Subtype.ext ((hker (t, a)).symm.trans ((congrArg MonoidHom.ker he).trans (hker (s, b))))
    subst s
    have hab : a = b := by
      apply MulEquiv.ext
      intro x
      obtain ⟨y, rfl⟩ := (hex t).choose_spec.2 x
      exact DFunLike.congr_fun he y
    subst b
    rfl
  have hAut : Nat.card (MulAut B) = p - 1 := by
    let : IsCyclic B := isCyclic_of_prime_card hB
    rw [IsCyclic.card_mulAut, hB, Nat.totient_prime hp]
  have hc : Nat.card (V →* B) ≤ Nat.card B ^ Group.rank V := card_monoidHom_le_card_pow_rank
  rw [hB] at hc
  have h := (Nat.card_le_card_of_injective f hi).trans hc
  rw [Nat.card_prod,hAut] at h
  exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.one_lt)).mpr h

/-- The non-elementary order-81 Sylow classes have at most 13 index-three
subgroups and at most 55 index-nine subgroups. -/
theorem non_elementary_inventory {A : Type*} [Group A] [Finite A] (hA : Nat.card A = 81)
    (hne : ¬ Nonempty (A ≃* Multiplicative (Fin 4 → ZMod 3))) :
    Nat.card {H : Subgroup A // H.index = 3} ≤ 13 ∧
      Nat.card {H : Subgroup A // H.index = 9} ≤ 55 := by
  have hrs := rank_order_eighty_one_le_three_of_not_elementary hA hne
  constructor
  · have bound := card_index_prime_subgroups_le_rank Nat.prime_three
      (show Nat.card A = 3 ^ 4 from hA) (by decide +kernel)
    have p := Nat.pow_le_pow_right (by decide : 0 < 3) hrs
    omega
  · have eq : {H : Subgroup A | H.index = 9} = {H : Subgroup A | Nat.card H = 9} := by
      ext H
      have h := H.card_mul_index
      rw [hA] at h
      change H.index = 9 ↔ Nat.card H = 9
      constructor <;> intro he <;> rw [he] at h <;> omega
    change {H : Subgroup A | H.index = 9}.ncard ≤ 55
    rw [eq]
    by_cases comm : IsMulCommutative A
    · let : CommGroup A := { (inferInstance : Group A) with mul_comm := comm.is_comm.comm }
      have move : ∃ x : A, x ^ 3 ≠ 1 := by
        by_contra! h
        let : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by omega)
        let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        obtain ⟨r,_,⟨e⟩⟩ := Erdos1160.finite_commGroup_mulEquiv_elementary 3 h
        have card := Nat.card_congr e.toEquiv
        rw [Nat.card_congr Multiplicative.toAdd,Nat.card_fun,Nat.card_fin,Nat.card_zmod,hA] at card
        have he : r = 4 := Nat.pow_right_injective (by decide : 2 ≤ 3)
          (show 3 ^ r = 3 ^ 4 from card.symm)
        subst r
        exact hne ⟨e⟩
      exact (abelian_order_nine_subgroups_le hA move).trans (by decide)
    · exact nonabelian_order_nine_subgroups_le hA comm

end Erdos1160.Order25920
