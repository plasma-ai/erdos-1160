module

public import Erdos1160.Order2160PermutationInventory
public import Erdos1160.Order2160SharedNine
public import Erdos1160.Order2160NonsolvableCount
import Erdos1160.Order1440FiveNormalizer
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Counting the order-2160 groups with a faithful degree-ten action -/

@[expose] public section

open Equiv Finset MulAction Subgroup

namespace Erdos1160

private noncomputable def order2160FiveCycle : Perm (Fin 10) := by
  classical
  exact if h : ∃ s : Perm (Fin 10), s.cycleType = Multiset.replicate 2 5 then h.choose else 1

private theorem order2160_marked_embedding (G : FiniteGrp.{0}) (hG : Nat.card G = 2160)
    (H : Subgroup G) (hc : H.normalCore = ⊥) (hi : H.index = 10) :
    ∃ (f : G →* Perm (Fin 10)) (z : G), Function.Injective f ∧ orderOf z = 5 ∧
      f z = order2160FiveCycle := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let X := G ⧸ H
  have hX : Nat.card X = 10 := H.index_eq_card.symm.trans hi
  let u := MulAction.toPermHom G X
  have hu : Function.Injective u := u.ker_eq_bot_iff.mp (H.normalCore_eq_ker.symm.trans hc)
  let e : X ≃ Fin 10 := (Finite.equivFin X).trans (finCongr hX)
  let v := e.permCongrHom.toMonoidHom.comp u
  have hv : Function.Injective v := e.permCongrHom.injective.comp hu
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [hG]; decide)
  let s := v z
  have horder : orderOf s = 5 := (orderOf_injective v hv z).trans hz
  have hfix (i : Fin 10) : s i ≠ i := by
    intro hh
    let a := e.symm i
    have hidx : (stabilizer G a).index = 10 := by
      rw [index_stabilizer, orbit_eq_univ, Set.ncard_univ, hX]
    have hcard := (stabilizer G a).card_mul_index
    rw [hidx, hG] at hcard
    have hmem : z ∈ stabilizer G a := by
      apply mem_stabilizer_iff.mpr
      apply e.injective
      change e (z • e.symm i) = e (e.symm i)
      rw [e.apply_symm_apply]
      exact hh
    have hdiv := (stabilizer G a).orderOf_dvd_natCard hmem
    rw [hz, show Nat.card (stabilizer G a) = 216 by omega] at hdiv
    norm_num at hdiv
  have hsupp : s.support.card = 10 := by
    rw [Finset.eq_univ_of_forall (fun i => Perm.mem_support.mpr (hfix i)), Finset.card_univ, Fintype.card_fin]
  have hpow : s ^ 5 = 1 := horder ▸ pow_orderOf_eq_one s
  have ht := Perm.cycleType_of_pow_prime_eq_one hpow
  have hs := s.sum_cycleType
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul, hsupp] at hs
  change s.cycleType.card * 5 = 10 at hs
  have htype : s.cycleType = Multiset.replicate 2 5 := by
    simpa only [show s.cycleType.card = 2 by omega] using ht
  have hreal : ∃ t : Perm (Fin 10), t.cycleType = Multiset.replicate 2 5 := ⟨s, htype⟩
  have hstd : order2160FiveCycle.cycleType = Multiset.replicate 2 5 := by
    simpa only [order2160FiveCycle, dite_eq_left hreal] using hreal.choose_spec
  obtain ⟨c, hc'⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr (htype.trans hstd.symm))
  let w := (e.trans c).permCongrHom.toMonoidHom.comp u
  exact ⟨w, z, (e.trans c).permCongrHom.injective.comp hu, hz, hc'⟩

/-- Counting one Sylow subgroup at each of two and three suffices after fixing a five-cycle pair. -/
theorem gWith_order2160_radical_free_le :
    gWith (fun G => solvableRadical G = ⊥) 2160 ≤ 8991025766553600000 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let X := Perm (Fin 10)
  let A := {U : Subgroup X // Nat.card U = 16}
  let B := {V : Subgroup X // Nat.card V = 27}
  let model (c : A × B) :=
    let T : Subgroup X := (c.1.val ⊔ c.2.val) ⊔ zpowers (order2160FiveCycle : X)
    cls (FiniteGrp.of T)
  have hsub : classesWith (fun G => solvableRadical G = ⊥) 2160 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hb⟩, rfl⟩
    have hrad (N : Subgroup G) (hn : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ := by
      let : N.Normal := hn
      let : Group.IsSolvable N := hs
      exact le_antisymm ((le_solvableRadical N).trans_eq hb) bot_le
    obtain ⟨H, hc, hi⟩ := order2160_radical_free_index_ten hG hrad
    obtain ⟨f, z, hf, hz, hmark⟩ := order2160_marked_embedding G hG H hc hi
    let P : Sylow 2 G := default
    let Q : Sylow 3 G := default
    let U := (P : Subgroup G).map f
    let V := (Q : Subgroup G).map f
    let C := zpowers order2160FiveCycle
    have hU : Nat.card U = 16 := (Subgroup.card_map_of_injective hf).trans
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 135) hG (by decide)).1
    have hV : Nat.card V = 27 := (Subgroup.card_map_of_injective hf).trans
      (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 3) (k := 80) hG (by decide)).1
    have hC : Nat.card C = 5 := by
      change Nat.card (zpowers order2160FiveCycle) = 5
      rw [Nat.card_zpowers, ← hmark, orderOf_injective f hf, hz]
    let J := (U ⊔ V) ⊔ C
    have hle : J ≤ f.range := sup_le (sup_le (Subgroup.map_le_range _ _) (Subgroup.map_le_range _ _))
      (Subgroup.zpowers_le_of_mem (show order2160FiveCycle ∈ f.range from ⟨z, hmark⟩))
    have h₁ : 16 ∣ Nat.card J := hU ▸ Subgroup.card_dvd_of_le
      (show U ≤ J from le_sup_left.trans le_sup_left)
    have h₂ : 27 ∣ Nat.card J := hV ▸ Subgroup.card_dvd_of_le
      (show V ≤ J from le_sup_right.trans le_sup_left)
    have h₃ : 5 ∣ Nat.card J := hC ▸ Subgroup.card_dvd_of_le (show C ≤ J from le_sup_right)
    have hdiv : 2160 ∣ Nat.card J := Nat.lcm_dvd (Nat.lcm_dvd h₁ h₂) h₃
    have he := MonoidHom.ofInjective hf
    have hvol : Nat.card f.range = 2160 := (Nat.card_congr he.toEquiv).symm.trans hG
    have hj : J = f.range := Subgroup.eq_of_le_of_card_ge hle
      (by rw [hvol]; exact Nat.le_of_dvd Nat.card_pos hdiv)
    exact ⟨(⟨U, hU⟩, ⟨V, hV⟩),
      ((cls_eq_iff G _).mpr ⟨he.trans (MulEquiv.subgroupCongr hj.symm)⟩).symm⟩
  have hinv := order2160_degree_ten_inventory
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ Nat.card (A × B) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = Nat.card A * Nat.card B := Nat.card_prod _ _
    _ ≤ 2477685672000 * 3628800 := Nat.mul_le_mul hinv.1 hinv.2
    _ = _ := by decide +kernel

/-- At most 8,991,348,581,632,625,328 nonsolvable classes have order 2160. -/
theorem gWith_order2160_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 2160 ≤ 8991348581632625328 :=
  gWith_order2160_nonsolvable_le_radical_free_add.trans (Nat.add_le_add_left gWith_order2160_radical_free_le _)

end Erdos1160
