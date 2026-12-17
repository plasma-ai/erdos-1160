module

public import Erdos1160.Order1512ChartImage
public import Erdos1160.Order1512ChartTransporterData

import Erdos1160.Order1512Movers

/-!
# Four mover patterns for the order-1512 charts
-/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

local notation "Ambient" => Perm Order1512Points

/-- The stabilizer used by a marked mover pattern. -/
def order1512MoverChart : Fin 4 → Fin 3 := ![0, 0, 1, 2]

/-- The block of the normalized preimage of the marked point. -/
def order1512MoverOtherBlock : Fin 4 → Fin 5 := ![2, 3, 0, 4]

/-- The coordinate relabeling that turns a mover into a swap of its
two marked fixed points. -/
def order1512MoverCorrection (j : Fin 4) : Ambient :=
  order1512BlockLinearHom
    (swap (order1512ChartMarkedBlock (order1512MoverChart j)) (order1512MoverOtherBlock j), 1)

private theorem map_eq_of_same_cyclic_overgroup1512 {A : Type*} [Group A] [Finite A]
    {D B : Subgroup A} [IsCyclic D] (hBD : B ≤ D) (f : MulAut A)
    (hD : D.map f.toMonoidHom = D) : B.map f.toMonoidHom = B := by
  have hBD' : B.map f.toMonoidHom ≤ D := (Subgroup.map_mono hBD).trans_eq hD
  have he : (B.map f.toMonoidHom).subgroupOf D = B.subgroupOf D := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [Nat.card_congr (subgroupOfEquivOfLe hBD').toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hBD).toEquiv,
      Subgroup.card_map_of_injective f.injective]
  have hh := congrArg (Subgroup.map D.subtype) he
  rwa [Subgroup.map_subgroupOf_eq_of_le hBD', Subgroup.map_subgroupOf_eq_of_le hBD] at hh

private theorem order1512_chart_mover_of_marked_preimage
    {G : FiniteGrp.{0}} {I : Subgroup Ambient} (e : G ≃* I) (j : Fin 4)
    (hN : order1512ChartStabilizer (order1512MoverChart j) = I ⊓ stabilizer Ambient (none : Order1512Points))
    (hmax : ∀ M : Subgroup Ambient, order1512ChartStabilizer (order1512MoverChart j) ≤ M →
      M ≤ I → M = order1512ChartStabilizer (order1512MoverChart j) ∨ M = I)
    (t : Ambient) (ht : t ∈ I)
    (ha : t none = some (order1512ChartMarkedBlock (order1512MoverChart j), 0))
    (hb : t (some (order1512MoverOtherBlock j, 0)) = none) :
    ∃ s : Ambient, s none = some (order1512ChartMarkedBlock (order1512MoverChart j), 0) ∧
      s (some (order1512ChartMarkedBlock (order1512MoverChart j), 0)) = none ∧
      s ∈ normalizer (zpowers (order1512ChartThree (order1512MoverChart j)) : Set Ambient) ∧
      Nonempty (G ≃* ↥(order1512ChartStabilizer (order1512MoverChart j) ⊔
        zpowers (s * (order1512MoverCorrection j)⁻¹))) := by
  let c := order1512MoverChart j
  let a := order1512ChartMarkedBlock c
  let b := order1512MoverOtherBlock j
  let N := order1512ChartStabilizer c
  let D := order1512ChartPairStabilizer c a
  let d := order1512ChartThree c
  let u := order1512MoverCorrection j
  have hblock : order1512ChartBlockLength c b = order1512ChartBlockLength c a := by
    have hh : ∀ k : Fin 4, order1512ChartBlockLength (order1512MoverChart k) (order1512MoverOtherBlock k) =
        order1512ChartBlockLength (order1512MoverChart k)
          (order1512ChartMarkedBlock (order1512MoverChart k)) := by decide +kernel
    exact hh j
  have hpair : order1512ChartPairStabilizer c b = D := by
    dsimp only [D]
    rw [order1512ChartPairStabilizer_eq_zpowers, order1512ChartPairStabilizer_eq_zpowers, hblock]
  have hdMap : D.map (MulAut.conj t).toMonoidHom = D := by
    have h := order1512_map_pair_stabilizer I N hN t ht ha hb
    change (order1512ChartPairStabilizer c b).map (MulAut.conj t).toMonoidHom = D at h
    rwa [hpair] at h
  let : IsCyclic D := by
    let M := zpowers (order1512ChartLinearGenerator c ^ order1512ChartBlockLength c a)
    let : IsCyclic M := isCyclic_zpowers _
    let eD : D ≃* M := MulEquiv.subgroupCongr (order1512ChartPairStabilizer_eq_zpowers c a)
    exact isCyclic_of_injective eD.toMonoidHom eD.injective
  have hdD : zpowers d ≤ D := by
    apply zpowers_le.mpr
    have hl : order1512ChartLinearGenerator c ∈ N := by
      dsimp only [N]
      rw [order1512ChartStabilizer_eq_sup_zpowers]
      have hle : zpowers (order1512ChartLinearGenerator c) ≤
          zpowers order1512SevenShift ⊔ zpowers (order1512ChartLinearGenerator c) := le_sup_right
      exact hle (mem_zpowers _)
    exact ⟨N.pow_mem hl 2, order1512ChartThree_marked c⟩
  have htD : t ∈ normalizer (zpowers d : Set Ambient) :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mpr (map_eq_of_same_cyclic_overgroup1512 hdD _ hdMap)
  have hu : u ∈ normalizer (zpowers d : Set Ambient) := by
    have hc : ∀ k : Fin 4,
        order1512ChartThree (order1512MoverChart k) * order1512MoverCorrection k =
          order1512MoverCorrection k * order1512ChartThree (order1512MoverChart k) := by decide +kernel
    exact centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr (by
      rintro _ ⟨n, rfl⟩
      exact (show Commute d u from hc j).zpow_left n))
  have huNone : u none = none := order1512BlockLinearHom_none _
  have huMark : u (some (a, 0)) = some (b, 0) := by
    change order1512BlockLinearHom (swap a b, (1 : (ZMod 7)ˣ)) (some (a, 0)) = _
    simp only [order1512BlockLinearHom_some, Equiv.swap_apply_left, mul_zero]
  have hNI : N ≤ I := by
    change order1512ChartStabilizer (order1512MoverChart j) ≤ I
    rw [hN]
    exact inf_le_left
  have htN : t ∉ N := by
    intro h
    rw [order1512ChartStabilizer_fixes_none _ h] at ha
    contradiction
  have hgen : N ⊔ zpowers t = I := by
    rcases hmax _ le_sup_left (sup_le hNI (zpowers_le.mpr ht)) with h | h
    · have hle : zpowers t ≤ N ⊔ zpowers t := le_sup_right
      have hm : t ∈ N ⊔ zpowers t := hle (mem_zpowers t)
      change N ⊔ zpowers t = N at h
      exact (htN (h ▸ hm)).elim
    · exact h
  refine ⟨t * u, ?_, ?_, (normalizer (zpowers d : Set Ambient)).mul_mem htD hu, ?_⟩
  · rw [Perm.mul_apply, huNone, ha]
  · rw [Perm.mul_apply, huMark, hb]
  · rw [mul_inv_cancel_right]
    exact ⟨e.trans (MulEquiv.subgroupCongr hgen.symm)⟩

/-- Every radical-free nonsolvable group of order 1512 is generated by its
marked stabilizer and a mover from one of four fixed patterns. -/
theorem exists_order1512_mover_model (G : FiniteGrp.{0}) (hG : Nat.card G = 1512)
    (hn : ¬ Group.IsSolvable G)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    ∃ j : Fin 4, ∃ s : Ambient,
      s none = some (order1512ChartMarkedBlock (order1512MoverChart j), 0) ∧
      s (some (order1512ChartMarkedBlock (order1512MoverChart j), 0)) = none ∧
      s ∈ normalizer (zpowers (order1512ChartThree (order1512MoverChart j)) : Set Ambient) ∧
      Nonempty (G ≃* ↥(order1512ChartStabilizer (order1512MoverChart j) ⊔
        zpowers (s * (order1512MoverCorrection j)⁻¹))) := by
  obtain ⟨I, ⟨e⟩, c, hN, htrans, hmax⟩ := exists_order1512_chart_image G hG hn hrad
  have hPN : zpowers order1512SevenShift ≤ order1512ChartStabilizer c := le_sup_left
  obtain ⟨i, t, ht, ha, hb⟩ := exists_order1512_normalized_mover I _ hN htrans hPN
    (a := some (order1512ChartMarkedBlock c, 0)) (by simp)
  have hpair := order1512_map_pair_stabilizer I _ hN t ht ha hb
  have hcard : Nat.card (order1512ChartPairStabilizer c i) =
      Nat.card (order1512ChartPairStabilizer c (order1512ChartMarkedBlock c)) := by
    change (order1512ChartPairStabilizer c i).map (MulAut.conj t).toMonoidHom =
      order1512ChartPairStabilizer c (order1512ChartMarkedBlock c) at hpair
    rw [← hpair, Subgroup.card_map_of_injective (MulAut.conj t).injective]
  have hcases : ∀ (c : Fin 3) (i : Fin 5),
      6 / order1512ChartBlockLength c i =
        6 / order1512ChartBlockLength c (order1512ChartMarkedBlock c) →
      (c = 0 ∧ (i = 2 ∨ i = 3 ∨ i = 4)) ∨ (c = 1 ∧ (i = 0 ∨ i = 1)) ∨
        (c = 2 ∧ i = 4) := by decide +kernel
  rw [card_order1512ChartPairStabilizer, card_order1512ChartPairStabilizer] at hcard
  rcases hcases c i hcard with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, order1512_chart_mover_of_marked_preimage e 0 hN hmax t ht ha hb⟩
  · exact ⟨1, order1512_chart_mover_of_marked_preimage e 1 hN hmax t ht ha hb⟩
  · let v := order1512BlockLinearHom (swap 3 4, (1 : (ZMod 7)ˣ))
    let f := (MulAut.conj v).toMonoidHom
    have hvN : (order1512ChartStabilizer 0).map f = order1512ChartStabilizer 0 := by
      have hvP : f order1512SevenShift = order1512SevenShift := by decide +kernel
      have hvL : f (order1512ChartLinearGenerator 0) = order1512ChartLinearGenerator 0 := by
        decide +kernel
      simp only [order1512ChartStabilizer_eq_sup_zpowers, Subgroup.map_sup, MonoidHom.map_zpowers,
        hvP, hvL]
    obtain ⟨hN', _, hmax'⟩ := order1512_relabel_marked_image hN htrans hmax v (by decide +kernel)
    rw [hvN] at hN' hmax'
    have hf₁ : f t none = some (order1512ChartMarkedBlock 0, 0) := by
      change (v * t * v⁻¹) none = _
      rw [Perm.mul_apply, Perm.mul_apply, show v⁻¹ none = none by decide +kernel, ha]
      decide +kernel
    have hf₂ : f t (some (3, 0)) = none := by
      change (v * t * v⁻¹) (some (3, 0)) = _
      rw [Perm.mul_apply, Perm.mul_apply, show v⁻¹ (some (3, 0)) = some (4, 0) by decide +kernel, hb]
      rfl
    let e' := e.trans (I.equivMapOfInjective f (MulAut.conj v).injective)
    exact ⟨1, order1512_chart_mover_of_marked_preimage e' 1 hN' hmax' (f t)
      (Subgroup.mem_map_of_mem f ht) hf₁ hf₂⟩
  · exact ⟨2, order1512_chart_mover_of_marked_preimage e 2 hN hmax t ht ha hb⟩
  · let u := order1512ChartLinearGenerator 1
    have huN : u ∈ order1512ChartStabilizer 1 := by
      rw [order1512ChartStabilizer_eq_sup_zpowers]
      have hle : zpowers u ≤ zpowers order1512SevenShift ⊔ zpowers u := le_sup_right
      exact hle (mem_zpowers u)
    have huI : u ∈ I := (hN ▸ huN).1
    have hta : (t * u) none = some (order1512ChartMarkedBlock 1, 0) := by
      rw [Perm.mul_apply, order1512ChartStabilizer_fixes_none _ huN, ha]
    have htb : (t * u) (some (0, 0)) = none := by
      rw [Perm.mul_apply, show u (some (0, 0)) = some (1, 0) by decide +kernel, hb]
    exact ⟨2, order1512_chart_mover_of_marked_preimage e 2 hN hmax (t * u)
      (I.mul_mem ht huI) hta htb⟩
  · exact ⟨3, order1512_chart_mover_of_marked_preimage e 3 hN hmax t ht ha hb⟩

end Erdos1160

/-- info: 'Erdos1160.exists_order1512_mover_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order1512_mover_model
