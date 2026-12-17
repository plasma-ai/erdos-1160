module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Set.Card

/-! # Three cyclic orbits with origins fixed by a common inverter -/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160.Order24864

abbrev Coord := Multiplicative (ZMod 37)
abbrev RotPoints := Unit ⊕ (Fin 3 × Coord)

def shift (a : Coord) : Perm RotPoints :=
  Equiv.sumCongr (Equiv.refl Unit) ((Equiv.refl (Fin 3)).prodCongr (Equiv.mulLeft a))

def mirror : Perm RotPoints :=
  Equiv.sumCongr (Equiv.refl Unit) ((Equiv.refl (Fin 3)).prodCongr (Equiv.inv Coord))

abbrev basePoint : RotPoints := .inl ()
abbrev otherPoint : RotPoints := .inr (0,1)

local instance primeChartPrime : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem free_off_base {G : Type*} [Group G] [Finite G] (P : Sylow 37 G)
    (hp : Nat.card P = 37) (Q : Sylow 37 G) (hne : Q ≠ P) (a : P) (h : a • Q = Q) : a = 1 := by
  by_contra ha
  have ho : orderOf a = 37 := ((Nat.dvd_prime (by decide : Nat.Prime 37)).mp
    ((orderOf_dvd_natCard a).trans (dvd_of_eq hp))).resolve_left (fun h => ha (orderOf_eq_one_iff.mp h))
  have hgen : zpowers (a : G) = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr a.property)
    (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, ho, hp])
  have hsub : P.toSubgroup ≤ normalizer (Q : Set G) :=
    hgen ▸ zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp h)
  have hcon := P.isPGroup'.inf_normalizer_sylow Q
  rw [inf_of_le_left hsub] at hcon
  exact hne (Sylow.ext (P.is_maximal' Q.isPGroup' (hcon.le.trans inf_le_right)))

theorem exists_prime_chart {G : Type*} [Group G] [Finite G] (P : Sylow 37 G)
    (hP : Nat.card P = 37) (hX : Nat.card (Sylow 37 G) = 112)
    (t : G) (htP : t • P = P) (hfix : Nat.card (fixedBy (Sylow 37 G) t) = 4)
    (hinv : ∀ a : P, ∀ Q : Sylow 37 G, t • (a • Q) = a⁻¹ • (t • Q))
    (v : Sylow 37 G) (hv : t • v = v) (hvp : v ≠ P) :
    ∃ (j : Coord ≃* P) (e : RotPoints ≃ Sylow 37 G), e basePoint = P ∧ e otherPoint = v ∧
      (∀ a x, e (shift a x) = j a • e x) ∧ (∀ x, e (mirror x) = t • e x) := by
  classical
  let X := Sylow 37 G
  let U : Set X := fixedBy X t \ {P}
  have hU : Nat.card U = 3 := by
    change U.ncard = 3
    rw [show U = fixedBy X t \ {P} from rfl, Set.ncard_sdiff_singleton_of_mem (mem_fixedBy.mpr htP)]
    change Nat.card (fixedBy X t) - 1 = 3
    rw [show Nat.card (fixedBy X t) = 4 from hfix]
  let v' : U := ⟨v, hv, hvp⟩
  let j' : Fin 3 ≃ U := (Finite.equivFinOfCardEq hU).symm
  let o := (Equiv.swap 0 (j'.symm v')).trans j'
  have ho : o 0 = v' := by simp [o]
  let j : Coord ≃* P := mulEquivOfPrimeCardEq (Nat.card_zmod 37) hP
  let f : RotPoints → X := Sum.elim (fun _ => P) (fun q => j q.2 • (o q.1).val)
  have hne (i : Fin 3) (a : P) : a • (o i).val ≠ P := by
    intro h
    have hpfix : (a : G) • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer a.property)
    exact (o i).property.2 ((smul_left_cancel_iff (a : G)).mp (h.trans hpfix.symm))
  have hi : Function.Injective f := by
    rintro (⟨⟩ | ⟨i,a⟩) (⟨⟩ | ⟨k,b⟩) h
    · rfl
    · exact (hne k (j b) h.symm).elim
    · exact (hne i (j a) h).elim
    · change j a • (o i).val = j b • (o k).val at h
      let c := (j b)⁻¹ * j a
      have hc : c • (o i).val = (o k).val := by
        change ((j b)⁻¹ * j a) • (o i).val = (o k).val
        rw [mul_smul,h,inv_smul_smul]
      have hci : c⁻¹ • (o i).val = (o k).val := by
        have hh := hinv c (o i).val
        rw [hc, show t • (o i).val = (o i).val from (o i).property.1,
          show t • (o k).val = (o k).val from (o k).property.1] at hh
        exact hh.symm
      have hc2 : c ^ 2 = 1 := free_off_base P hP _ (o i).property.2 _ (by
        rw [pow_two, mul_smul, hc, ← hci, smul_inv_smul])
      have htwo := orderOf_dvd_iff_pow_eq_one.mpr hc2
      have h37 : orderOf c ∣ 37 := (orderOf_dvd_natCard c).trans (dvd_of_eq hP)
      have hc1 : c = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd htwo h37))
      have hk : i = k := o.injective (Subtype.ext (by simpa [hc1] using hc))
      have hab : a = b := j.injective (inv_mul_eq_one.mp hc1).symm
      rw [hk, hab]
  have hcard : Nat.card RotPoints = Nat.card X := by
    simp [RotPoints, Coord, hX, X]
  let e := Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,hcard⟩)
  refine ⟨j,e,rfl,?_,?_,?_⟩
  · change j 1 • (o 0).val = v
    rw [map_one, one_smul, ho]
  · rintro a (⟨⟩ | ⟨i,b⟩)
    · exact (Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer (j a).property)).symm
    · change j (a*b) • (o i).val = j a • j b • (o i).val
      rw [map_mul, mul_smul]
  · rintro (⟨⟩ | ⟨i,b⟩)
    · exact htP.symm
    · change j b⁻¹ • (o i).val = t • (j b • (o i).val)
      rw [map_inv, hinv, show t • (o i).val = (o i).val from (o i).property.1]

end Erdos1160.Order24864
