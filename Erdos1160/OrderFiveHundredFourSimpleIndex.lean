module

public import Erdos1160.OrderSevenOddInverter
public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Low-index subgroups of a simple group of order five hundred four

A faithful permutation action on at most eight points would place the
normalizer of a Sylow seven subgroup inside the even normalizer of a
seven-cycle. The latter has order dividing twenty-one.
-/

@[expose] public section

namespace Erdos1160

open Equiv

private abbrev Ambient := Perm (Fin 8)

private theorem card_normalizer_order_seven_perm_eight_dvd (C : Subgroup Ambient)
    (hC : Nat.card C = 7) : Nat.card (Subgroup.normalizer (C : Set Ambient)) ∣ 42 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : IsCyclic C := isCyclic_of_prime_card hC
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 7 (hC.symm ▸ dvd_rfl)
  have hx' : orderOf (x : Ambient) = 7 := (Subgroup.orderOf_coe x).trans hx
  have hcycle := Perm.isCycle_of_prime_order' (σ := (x : Ambient))
    (hx'.symm ▸ Nat.prime_seven) (by rw [hx', Fintype.card_fin]; decide)
  have htype : (x : Ambient).cycleType = {7} := by rw [hcycle.cycleType, ← hcycle.orderOf, hx']
  have hcentralizer : Nat.card (Subgroup.centralizer ({(x : Ambient)} : Set Ambient)) = 7 := by
    rw [Perm.nat_card_centralizer, htype, Fintype.card_fin]
    decide
  let f := C.normalizerMonoidHom
  have hker : Nat.card f.ker ∣ 7 := by
    change Nat.card C.normalizerMonoidHom.ker ∣ 7
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set Ambient))).toEquiv]
    exact hcentralizer ▸ Subgroup.card_dvd_of_le
      (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr x.property))
  have haut : Nat.card (MulAut C) = 6 := by rw [IsCyclic.card_mulAut, hC]; decide
  have hrange : Nat.card f.range ∣ 6 := haut ▸ f.range.card_subgroup_dvd_card
  rw [← Subgroup.card_ker_mul_card_range f]
  exact Nat.mul_dvd_mul hker hrange

private theorem card_even_normalizer_order_seven_perm_eight_dvd (C : Subgroup Ambient)
    (hC : Nat.card C = 7) :
    Nat.card (Perm.sign.comp (Subgroup.normalizer (C : Set Ambient)).subtype).ker ∣ 21 := by
  let N := Subgroup.normalizer (C : Set Ambient)
  let s := Perm.sign.comp N.subtype
  obtain ⟨r, hr, hsign⟩ := exists_odd_mem_normalizer_order_seven_perm_eight C hC
  have hs : Function.Surjective s := by
    intro a
    rcases Int.units_eq_one_or a with ha | ha
    · exact ⟨1, (map_one s).trans ha.symm⟩
    · exact ⟨⟨r, hr⟩, hsign.trans ha.symm⟩
  have htwo : Nat.card s.range = 2 := by
    rw [MonoidHom.range_eq_top.mpr hs, Subgroup.card_top, Nat.card_eq_fintype_card,
      Fintype.card_units_int]
  have hN := card_normalizer_order_seven_perm_eight_dvd C hC
  change Nat.card N ∣ 42 at hN
  rw [← Subgroup.card_ker_mul_card_range s, htwo] at hN
  exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 2)).mp hN

private theorem simple_group_sign_eq_one {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 504) (f : G →* Ambient) (x : G) : Perm.sign (f x) = 1 := by
  let s := Perm.sign.comp f
  have hk : s.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal s.ker with hbot | htop
    · have hd := Subgroup.card_dvd_of_injective s ((MonoidHom.ker_eq_bot_iff s).mp hbot)
      rw [hG, Nat.card_eq_fintype_card, Fintype.card_units_int] at hd
      exact ((by decide : ¬ 504 ∣ 2) hd).elim
    · exact htop
  have hx : x ∈ s.ker := by rw [hk]; exact Subgroup.mem_top x
  exact MonoidHom.mem_ker.mp hx

private theorem simple_order_five_hundred_four_no_perm_eight {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] (hG : Nat.card G = 504) (f : G →* Ambient)
    (hf : Function.Injective f) : False := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := Classical.choice inferInstance
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)).1
  let C := (P : Subgroup G).map f
  have hC : Nat.card C = 7 := (Subgroup.card_map_of_injective hf).trans hP
  let M := Subgroup.normalizer (P : Set G)
  let N := Subgroup.normalizer (C : Set Ambient)
  let s := Perm.sign.comp N.subtype
  have hle : M.map f ≤ N := Subgroup.le_normalizer_map f
  let v : M →* N := (f.comp M.subtype).codRestrict N fun x =>
    hle ⟨x, x.property, rfl⟩
  let w : M →* s.ker := v.codRestrict s.ker fun x =>
    (MonoidHom.mem_ker).mpr (simple_group_sign_eq_one hG f x)
  have hw : Function.Injective w := by
    intro x y h
    apply Subtype.ext
    apply hf
    exact congrArg (fun x : s.ker => ((x : N) : Ambient)) h
  have hd : Nat.card M ∣ 21 :=
    (Subgroup.card_dvd_of_injective w hw).trans
      (card_even_normalizer_order_seven_perm_eight_dvd C hC)
  have hpM : (P : Subgroup G) ≤ M := Subgroup.le_normalizer
  have hseven : 7 ∣ Nat.card M := hP ▸ Subgroup.card_dvd_of_le hpM
  have hc : Nat.card M = 7 ∨ Nat.card M = 21 := by
    have hm := Nat.le_of_dvd (by decide : 0 < 21) hd
    have hcases : ∀ n : Fin 22, n.val ∣ 21 → 7 ∣ n.val → n.val = 7 ∨ n.val = 21 := by
      decide +kernel
    exact hcases ⟨Nat.card M, by omega⟩ hd hseven
  have hmul := M.card_mul_index
  have hcount : Nat.card (Sylow 7 G) = M.index := P.card_eq_index_normalizer
  rw [← hcount, hG] at hmul
  have hmod := card_sylow_modEq_one 7 G
  change Nat.card (Sylow 7 G) % 7 = 1 at hmod
  rcases hc with h | h <;> rw [h] at hmul <;> omega

/-- Every proper subgroup of a simple group of order five hundred four
has index at least nine. -/
theorem order_five_hundred_four_simple_index_ge_nine {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] (hG : Nat.card G = 504)
    (H : Subgroup G) (hH : H ≠ ⊤) : 9 ≤ H.index := by
  by_contra! hi
  have hcore : H.normalCore = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right fun h =>
      hH (top_le_iff.mp (h ▸ H.normalCore_le))
  have ha : Function.Injective (MulAction.toPermHom G (G ⧸ H)) :=
    (MonoidHom.ker_eq_bot_iff _).mp (H.normalCore_eq_ker.symm.trans hcore)
  let e : G ⧸ H ≃ Fin H.index := (Finite.equivFin _).trans (finCongr H.index_eq_card.symm)
  let j : Fin H.index ↪ Fin 8 := Fin.castLEEmb (by omega)
  let b := (Perm.viaEmbeddingHom j).comp e.permCongrHom.toMonoidHom
  have hb : Function.Injective b :=
    (Perm.viaEmbeddingHom_injective j).comp e.permCongrHom.injective
  exact simple_order_five_hundred_four_no_perm_eight hG (b.comp (MulAction.toPermHom G (G ⧸ H)))
    (hb.comp ha)

end Erdos1160

/-- info: 'Erdos1160.order_five_hundred_four_simple_index_ge_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_five_hundred_four_simple_index_ge_nine
