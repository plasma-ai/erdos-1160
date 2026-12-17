module

public import Erdos1160.PrimePairMarkedCycle
public import Erdos1160.Classes
import all Erdos1160.Order3960RadicalQuotients

import Erdos1160.SylowCore

/-! # The faithful prime-successor action and its marked point stabilizer -/

@[expose] public section

open CategoryTheory Equiv Subgroup MulAction

namespace Erdos1160.SeedFifteen.PrimePairRow

variable (r : PrimePairRow)

/-- The faithful action has the fixed marked point stabilizer. -/
theorem exists_marked_image (G : FiniteGrp.{0}) (hG : Nat.card G = r.order)
    (hn : IsSimpleGroup G) :
    ∃ I : Subgroup (Perm r.Points), Nonempty (G ≃* I) ∧
      r.primeGroup ≤ r.markedStabilizer ∧
      r.markedStabilizer ≤ normalizer (r.primeGroup : Set (Perm r.Points)) ∧
      Nat.card r.markedStabilizer = r.stabilizerOrder ∧
      r.markedStabilizer = I ⊓ stabilizer (Perm r.Points) r.markedPoint ∧
      ∀ i : r.Points, ∃ y ∈ I, y r.markedPoint = i := by
  classical
  let : Fact (Nat.Prime r.p) := ⟨r.prime⟩
  let P : Sylow r.p G := default
  have hP : Nat.card P = r.p :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := r.index)
      (hG.trans (by cases r <;> rfl)) (by cases r <;> decide)).1.trans (pow_one _)
  let : IsSimpleGroup G := hn
  have hd : Nat.card (Sylow r.p G) ∣ r.index :=
    (show P.index = r.index by rw [P.toSubgroup.index_eq_card_div,hP,hG]; cases r <;> decide) ▸ P.card_dvd_index
  have cert : ∀ m ∈ (r.index : ℕ).divisors, m ≡ 1 [MOD r.p] → m = 1 ∨ m = (r.p + 1) := by cases r <;> decide +kernel
  have hcount : Nat.card (Sylow r.p G) = (r.p + 1) := by
    rcases cert _ (Nat.mem_divisors.mpr ⟨hd,by cases r <;> decide⟩) (card_sylow_modEq_one r.p G) with one | done
    · let : Subsingleton (Sylow r.p G) := Finite.card_le_one_iff_subsingleton.mp one.le
      let : P.toSubgroup.Normal := P.normal_of_subsingleton
      rcases Subgroup.Normal.eq_bot_or_eq_top P.toSubgroup with hb | ht
      · rw [hb,card_bot] at hP
        exact (r.prime.one_lt.ne hP).elim
      · rw [ht,card_top,hG] at hP
        exact (show r.order ≠ r.p by cases r <;> decide) hP |>.elim
    · exact done
  have hu := injective_sylow_action_of_simple (show 1 < Nat.card (Sylow r.p G) by rw [hcount]; cases r <;> decide)
  let u := MulAction.toPermHom G (Sylow r.p G)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) r.p (by rw [hP])
  have hz' : orderOf (z : G) = r.p := (Subgroup.orderOf_coe z).trans hz
  have hzP : zpowers (z : G) = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', hP]
  let e : Sylow r.p G ≃ r.Points := (Finite.equivFin (Sylow r.p G)).trans (finCongr hcount)
  let v := e.permCongrHom.toMonoidHom.comp u
  have hv : Function.Injective v := e.permCongrHom.injective.comp hu
  have hvord : orderOf (v z) = r.p := (orderOf_injective v hv (z : G)).trans hz'
  have hvcycle : (v z).IsCycle := Perm.isCycle_of_prime_order'
    (by rw [hvord]; cases r <;> decide) (by rw [hvord, Fintype.card_fin]; cases r <;> decide)
  have htype : (v z).cycleType = r.primeCycle.cycleType := by
    rw [hvcycle.cycleType, ← hvcycle.orderOf, hvord, r.cycleType_primeCycle]
  obtain ⟨c, hc⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr htype)
  let e' := e.trans c
  let f := e'.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := e'.permCongrHom.injective.comp hu
  have hfz : f z = r.primeCycle := hc
  have haction (x : G) (Q : Sylow r.p G) : f x (e' Q) = e' (x • Q) := by
    change (e'.permCongr (u x)) (e' Q) = _
    simp [u]
  have hfix : e' P = r.markedPoint := by
    apply (r.primeCycle_fixed_iff _).mp
    rw [← hfz, haction, Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer z.property)]
  have hfP : (P : Subgroup G).map f = r.primeGroup := by
    rw [← hzP, MonoidHom.map_zpowers, hfz]
    rfl
  let H := normalizer (P : Set G)
  let S := H.map f
  have hC : r.primeGroup ≤ S := hfP ▸ map_mono le_normalizer
  have hSN : S ≤ normalizer (r.primeGroup : Set (Perm r.Points)) :=
    hfP ▸ le_normalizer_map f
  have hH : Nat.card H = r.stabilizerOrder := by
    have hh := H.card_mul_index
    change Nat.card H * (normalizer (P : Set G)).index = _ at hh
    rw [← P.card_eq_index_normalizer, hcount, hG] at hh
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (hh.trans (Nat.mul_right_comm _ _ _))
  have hScard : Nat.card S = r.stabilizerOrder := (Subgroup.card_map_of_injective hf).trans hH
  have hmark : r.markedStabilizer = S := r.marked_stabilizer_eq hC hSN hScard
  have hS : S = f.range ⊓ stabilizer (Perm r.Points) r.markedPoint := by
    ext y
    change (∃ x ∈ H, f x = y) ↔
      (∃ x, f x = y) ∧ y r.markedPoint = r.markedPoint
    have hiff (x : G) : x ∈ H ↔ f x r.markedPoint = r.markedPoint := by
      change x ∈ normalizer (P : Set G) ↔ _
      rw [← hfix, ← Sylow.smul_eq_iff_mem_normalizer, haction]
      exact e'.injective.eq_iff.symm
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, (hiff x).mp hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (hiff x).mpr hx, rfl⟩
  refine ⟨f.range, ⟨MonoidHom.ofInjective hf⟩, hmark.symm ▸ hC, hmark.symm ▸ hSN,
    hmark.symm ▸ hScard, hmark.trans hS, ?_⟩
  intro i
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G P (e'.symm i)
  refine ⟨f x, ⟨x, rfl⟩, ?_⟩
  rw [← hfix, haction, hx, e'.apply_symm_apply]

/-- The marked point stabilizer and a permutation moving the marked point
to zero generate the full image. -/
theorem image_eq_sup_stabilizer {I : Subgroup (Perm r.Points)}
    {y : Perm r.Points} (hS : r.markedStabilizer =
      I ⊓ stabilizer (Perm r.Points) r.markedPoint)
    (hP : r.primeGroup ≤ r.markedStabilizer)
    (hy : y ∈ I) (hy0 : y r.markedPoint = 0) :
    I = r.markedStabilizer ⊔ zpowers y := by
  let S := r.markedStabilizer
  change S = _ at hS
  have hSI : S ≤ I := hS.symm ▸ inf_le_left
  have hleft : S ≤ S ⊔ zpowers y := le_sup_left
  have hright : zpowers y ≤ S ⊔ zpowers y := le_sup_right
  apply le_antisymm ?_ (sup_le hSI (zpowers_le.mpr hy))
  intro g hg
  by_cases hfix : g r.markedPoint = r.markedPoint
  · exact hleft (hS.symm ▸ show g ∈ I ⊓ stabilizer (Perm r.Points) r.markedPoint
      from ⟨hg, hfix⟩)
  obtain ⟨k, hk⟩ := r.isCycle_primeCycle.exists_pow_eq
    (mt (r.primeCycle_fixed_iff 0).mp (by cases r <;> decide))
    (mt (r.primeCycle_fixed_iff (g r.markedPoint)).mp hfix)
  let w := r.primeCycle ^ k * y
  have hw0 : w r.markedPoint = g r.markedPoint := by
    change (r.primeCycle ^ k) (y r.markedPoint) = _
    rw [hy0, hk]
  have hwS : w ∈ S ⊔ zpowers y :=
    (S ⊔ zpowers y).mul_mem
      (hleft (S.pow_mem (hP (mem_zpowers r.primeCycle)) k))
      (hright (mem_zpowers y))
  have hwI := (sup_le hSI (zpowers_le.mpr hy)) hwS
  have hwg : w⁻¹ * g ∈ S := by
    rw [hS]
    refine ⟨I.mul_mem (I.inv_mem hwI) hg, ?_⟩
    change (w⁻¹ * g) r.markedPoint = r.markedPoint
    rw [Perm.mul_apply, ← hw0]
    exact w.symm_apply_apply _
  have h := (S ⊔ zpowers y).mul_mem hwS (hleft hwg)
  rwa [mul_inv_cancel_left] at h

/-- In the faithful marked image, a choice of mover can swap the two points. -/
theorem exists_swap_mover {I : Subgroup (Perm r.Points)}
    (hS : r.markedStabilizer = I ⊓ stabilizer (Perm r.Points) r.markedPoint)
    (hP : r.primeGroup ≤ r.markedStabilizer)
    (htrans : ∀ i : r.Points, ∃ y ∈ I, y r.markedPoint = i) :
    ∃ y ∈ I, y r.markedPoint = 0 ∧ y 0 = r.markedPoint := by
  obtain ⟨t, ht, ht0⟩ := htrans 0
  have hpre : t⁻¹ r.markedPoint ≠ r.markedPoint := by
    intro h
    have htfix := congrArg t h
    rw [show t (t⁻¹ r.markedPoint) = r.markedPoint from t.apply_symm_apply _,
      ht0] at htfix
    exact (by cases r <;> decide : r.markedPoint ≠ 0) htfix
  obtain ⟨k, hk⟩ := r.isCycle_primeCycle.exists_pow_eq
    (mt (r.primeCycle_fixed_iff 0).mp (by cases r <;> decide))
    (mt (r.primeCycle_fixed_iff (t⁻¹ r.markedPoint)).mp hpre)
  let w := r.primeCycle ^ k
  have hw : w ∈ r.markedStabilizer :=
    r.markedStabilizer.pow_mem (hP (mem_zpowers r.primeCycle)) k
  have hwI : w ∈ I := (hS ▸ hw).1
  have hwfix : w r.markedPoint = r.markedPoint := (hS ▸ hw).2
  refine ⟨t * w, I.mul_mem ht hwI, ?_, ?_⟩
  · rw [Perm.mul_apply, hwfix, ht0]
  · change t (w 0) = r.markedPoint
    rw [show w 0 = t⁻¹ r.markedPoint from hk]
    exact t.apply_symm_apply _

end Erdos1160.SeedFifteen.PrimePairRow
