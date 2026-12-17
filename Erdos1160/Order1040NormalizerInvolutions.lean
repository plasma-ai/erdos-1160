module

public import Erdos1160.Order1040SylowFixedPoints

import Mathlib.Tactic.Group

/-!
# Noncentralizing involutions in the order-40 Sylow normalizer
-/

@[expose] public section

namespace Erdos1160

/-- Involutions in a subgroup normalizer which do not centralize the subgroup. -/
abbrev NoncentralizingNormalizerInvolution {G : Type*} [Group G] (Q : Subgroup G) :=
  {x : G // orderOf x = 2 ∧ x ∈ Subgroup.normalizer (Q : Set G) ∧
    x ∉ Subgroup.centralizer (Q : Set G)}

private theorem noncentralizing_normalizer_involution_inverts {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (Q : Subgroup G) (hQ : Nat.card Q = p)
    (x : NoncentralizingNormalizerInvolution Q) : InvertsSubgroup (x : G) Q := by
  have horder : orderOf (x : G) = 2 := x.property.1
  have hsq := pow_orderOf_eq_one (x : G)
  rw [horder] at hsq
  exact (involution_centralizes_or_inverts_prime_subgroup Q hQ hsq x.property.2.1).resolve_left
    x.property.2.2

/-- At most twenty involutions in a normalizer of order forty can act
nontrivially on a prime-order subgroup. At equality all noncentralizing
elements of the normalizer are involutions. -/
theorem card_noncentralizing_normalizer_involution_le_twenty {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (Q : Subgroup G) (hQ : Nat.card Q = p)
    (hN : Nat.card (Subgroup.normalizer (Q : Set G)) = 40) :
    Nat.card (NoncentralizingNormalizerInvolution Q) ≤ 20 ∧
      (Nat.card (NoncentralizingNormalizerInvolution Q) = 20 →
        Nat.card (Subgroup.centralizer (Q : Set G)) = 20 ∧
        ∀ x ∈ Subgroup.normalizer (Q : Set G), x ∉ Subgroup.centralizer (Q : Set G) →
          orderOf x = 2) := by
  classical
  let N := Subgroup.normalizer (Q : Set G)
  let C := Subgroup.centralizer (Q : Set G)
  have hCN : C ≤ N := Subgroup.centralizer_le_normalizer _
  by_cases hn : Nonempty (NoncentralizingNormalizerInvolution Q)
  · obtain ⟨t⟩ := hn
    have htn : (t : G) ∈ N := t.property.2.1
    have htc : (t : G) ∉ C := t.property.2.2
    have htI := noncentralizing_normalizer_involution_inverts Q hQ t
    let encode (x : NoncentralizingNormalizerInvolution Q) : C :=
      ⟨(x : G) * (t : G), by
        intro a ha
        symm
        apply mul_inv_eq_iff_eq_mul.mp
        calc
          ((x : G) * (t : G)) * a * ((x : G) * (t : G))⁻¹ =
              (x : G) * ((t : G) * a * (t : G)⁻¹) * (x : G)⁻¹ := by group
          _ = (x : G) * a⁻¹ * (x : G)⁻¹ := by rw [htI a ha]
          _ = a := (noncentralizing_normalizer_involution_inverts Q hQ x _ (Q.inv_mem ha)).trans
            (inv_inv a)⟩
    have he : Function.Injective encode := fun x y h =>
      Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
    have hle := Nat.card_le_card_of_injective encode he
    have hClt : Nat.card C < 40 := by
      rw [← hN]
      exact Subgroup.card_lt_of_lt (lt_of_le_of_ne hCN (fun h => htc (h.symm ▸ htn)))
    have hd : Nat.card C ∣ 40 := hN ▸ Subgroup.card_dvd_of_le hCN
    have hchecked : ∀ d : Fin 40, d.val ∣ 40 → d.val ≤ 20 := by decide +kernel
    have hC := hchecked ⟨Nat.card C, hClt⟩ hd
    refine ⟨hle.trans hC, fun hsat => ?_⟩
    rw [hsat] at hle
    have hC20 : Nat.card C = 20 := le_antisymm hC hle
    let K := C.subgroupOf N
    have hK : Nat.card K = 20 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCN).toEquiv).trans hC20
    let T : Set N := {x | orderOf (x : G) = 2 ∧ x ∉ K}
    let e : NoncentralizingNormalizerInvolution Q ≃ T :=
      { toFun := fun x => ⟨⟨x.val, x.property.2.1⟩, x.property.1, x.property.2.2⟩
        invFun := fun x => ⟨x.val.val, x.property.1, x.val.property, x.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT : T.ncard = 20 := (Nat.card_coe_set_eq T).symm.trans
      ((Nat.card_congr e).symm.trans hsat)
    have hcomp : ((K : Set N)ᶜ).ncard = 20 := by
      have hr := Set.ncard_add_ncard_compl (K : Set N)
      rw [← Nat.card_coe_set_eq] at hr
      change Nat.card K + ((K : Set N)ᶜ).ncard = Nat.card N at hr
      rw [hK, hN] at hr
      omega
    have hEq : T = (K : Set N)ᶜ :=
      Set.eq_of_subset_of_ncard_le (fun _ hx => hx.2) (hcomp.trans hT.symm).le
    refine ⟨hC20, fun x hxN hxC => ?_⟩
    have hx : (⟨x, hxN⟩ : N) ∈ T := hEq.symm ▸ hxC
    exact hx.1
  · let : IsEmpty (NoncentralizingNormalizerInvolution Q) := not_nonempty_iff.mp hn
    simp [Nat.card_of_isEmpty]

/-- A Sylow five normalizer of order 40 has a centralizing involution. -/
theorem exists_centralizing_involution_of_sylow_five_normalizer_order_forty {G : Type*}
    [Group G] [Finite G] [Fact (Nat.Prime 5)] (Q : Sylow 5 G) (hQ : Nat.card Q = 5)
    (hN : Nat.card (Subgroup.normalizer (Q : Set G)) = 40) :
    ∃ x : G, orderOf x = 2 ∧ x ∈ Subgroup.centralizer (Q : Set G) := by
  let C := Subgroup.centralizer (Q : Set G)
  let f := (Q : Subgroup G).normalizerMonoidHom
  let : IsCyclic Q := isCyclic_of_prime_card hQ
  have hA : Nat.card (MulAut Q) = 4 := by rw [IsCyclic.card_mulAut, hQ]; decide
  have hrange : Nat.card f.range ∣ 4 := hA ▸ f.range.card_subgroup_dvd_card
  have hker : Nat.card f.ker = Nat.card C := by
    change Nat.card (Q : Subgroup G).normalizerMonoidHom.ker = Nat.card C
    rw [Subgroup.normalizerMonoidHom_ker]
    exact Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (Q : Set G))).toEquiv
  have hprod := Subgroup.card_ker_mul_card_range f
  change Nat.card f.ker * Nat.card f.range = Nat.card (Subgroup.normalizer (Q : Set G)) at hprod
  rw [hker, hN] at hprod
  have hchecked : ∀ i : Fin 5, i.val ∣ 4 → i.val = 1 ∨ i.val = 2 ∨ i.val = 4 := by
    decide +kernel
  have heven : 2 ∣ Nat.card C := by
    rcases hchecked ⟨Nat.card f.range, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hrange)⟩
      hrange with h | h | h <;>
      change Nat.card f.range = _ at h <;> rw [h] at hprod <;> omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 heven
  exact ⟨x, (Subgroup.orderOf_coe x).trans hx, x.property⟩

end Erdos1160

/-- info: 'Erdos1160.card_noncentralizing_normalizer_involution_le_twenty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_noncentralizing_normalizer_involution_le_twenty
