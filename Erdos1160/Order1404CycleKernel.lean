module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.PGroup

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Two-subgroups preserving the marked thirteen-cycles

If a two-element centralizes the marked generator and preserves each of its
cycles, it acts as a translation of odd order on each cycle.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem order1404_centralizer_pow_thirteen_eq_one (z d : Perm (Fin 27))
    (hz : orderOf z = 13) (hcomm : Commute d z)
    (hcycle : ∀ x, z.SameCycle x (d x)) : d ^ 13 = 1 := by
  apply Equiv.ext
  intro x
  obtain ⟨k, hk⟩ := hcycle x
  let q := z ^ k
  have hq : q x = d x := hk
  have hqd : Commute q d := (hcomm.zpow_right k).symm
  have hpow (m : ℕ) : (q ^ m) x = (d ^ m) x := by
    induction m with
    | zero => simp
    | succ m ih =>
        calc
          (q ^ (m + 1)) x = (q ^ m) (q x) := by rw [pow_succ, Perm.mul_apply]
          _ = (q ^ m) (d x) := by rw [hq]
          _ = d ((q ^ m) x) := congrArg (fun u : Perm (Fin 27) => u x) (hqd.pow_left m).eq
          _ = d ((d ^ m) x) := congrArg d ih
          _ = (d ^ (m + 1)) x := by rw [pow_succ', Perm.mul_apply]
  have hq13 : q ^ 13 = 1 := by
    have hdiv := (zpowers z).orderOf_dvd_natCard (zpow_mem_zpowers z k)
    rw [Nat.card_zpowers, hz] at hdiv
    exact orderOf_dvd_iff_pow_eq_one.mp hdiv
  simpa only [hq13] using (hpow 13).symm

/-- A binary subgroup of the normalizer that preserves each marked cycle is cyclic. -/
theorem isCyclic_of_preserves_order1404_cycles (D : Subgroup (Perm (Fin 27)))
    (z : Perm (Fin 27)) (hz : orderOf z = 13) (hD : IsPGroup 2 D)
    (hnorm : D ≤ normalizer (zpowers z : Set (Perm (Fin 27))))
    (hcycle : ∀ d ∈ D, ∀ x, z.SameCycle x (d x)) : IsCyclic D := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let C := zpowers z
  have hC : Nat.card C = 13 := by rw [Nat.card_zpowers, hz]
  let f := C.normalizerMonoidHom.comp (Subgroup.inclusion hnorm)
  have hf : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    apply le_antisymm _ bot_le
    intro d hd
    have hk : Subgroup.inclusion hnorm d ∈ C.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr
      (MonoidHom.mem_ker.mp hd)
    rw [Subgroup.normalizerMonoidHom_ker] at hk
    have hc : (d : Perm (Fin 27)) ∈ centralizer (C : Set (Perm (Fin 27))) := hk
    have hcomm : Commute (d : Perm (Fin 27)) z :=
      (mem_centralizer_iff.mp hc z (mem_zpowers z)).symm
    have hd13 := order1404_centralizer_pow_thirteen_eq_one z d hz hcomm (hcycle d d.property)
    obtain ⟨n, hn⟩ := hD.exists_orderOf_dvd_pow d
    have hd2 : orderOf (d : Perm (Fin 27)) ∣ 2 ^ n := (Subgroup.orderOf_coe d).symm ▸ hn
    have hord := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 13).pow_left n)
      hd2 (orderOf_dvd_iff_pow_eq_one.mpr hd13)
    exact Subgroup.mem_bot.mpr (Subtype.ext (orderOf_eq_one_iff.mp hord))
  let : IsCyclic C := isCyclic_of_prime_card hC
  let : IsCyclic (ZMod (Nat.card C))ˣ := by
    rw [hC]
    exact ZMod.isCyclic_units_prime (by decide)
  let g := IsCyclic.mulAutMulEquiv C
  exact isCyclic_of_injective (g.toMonoidHom.comp f) (g.injective.comp hf)

end Erdos1160
