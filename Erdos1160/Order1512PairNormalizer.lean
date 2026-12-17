module

public import Mathlib.GroupTheory.Perm.Centralizer

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The marked transporter count for the order-1512 action

A mover swaps two fixed points of a marked order-three subgroup. Its
conjugation action has at most two possibilities. After the two points
are removed, the kernel injects into the permutation centralizer.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem perm_mem_compl_pair_iff {α : Type*} [Fintype α] [DecidableEq α]
    (r : Perm α) {x y : α} (hx : r x = x) (hy : r y = y) (z : α) :
    r z ∈ ({x, y} : Finset α)ᶜ ↔ z ∈ ({x, y} : Finset α)ᶜ := by
  have h (a : α) (ha : r a = a) : r z = a ↔ z = a := by
    exact ⟨fun he => r.injective (he.trans ha.symm), fun he => by simpa only [he] using ha⟩
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, h x hx, h y hy]

/-- The permutations that swap two fixed points and normalize a marked
order-three subgroup are bounded by the centralizer on the unmarked points
and the two possible automorphisms of the subgroup. -/
theorem card_order1512_marked_transporters_le {α : Type*} [Fintype α] [DecidableEq α]
    (d : Perm α) (hd : orderOf d = 3) {x y : α} (hxy : x ≠ y) (hx : d x = x) (hy : d y = y)
    {f c : ℕ} (hfixed : Nat.card (Function.fixedPoints d) = f)
    (htype : d.cycleType = Multiset.replicate c 3) :
    Nat.card {t : Perm α // t x = y ∧ t y = x ∧ t ∈ normalizer (zpowers d : Set (Perm α))} ≤
      2 * (f - 2).factorial * 3 ^ c * c.factorial := by
  classical
  let C := zpowers d
  let N := normalizer (C : Set (Perm α))
  let T := {t : Perm α // t x = y ∧ t y = x ∧ t ∈ N}
  change Nat.card T ≤ _
  rcases isEmpty_or_nonempty T with he | hn
  · rw [@Nat.card_of_isEmpty T he]
    exact Nat.zero_le _
  let t₀ : T := hn.some
  let U := N ⊓ (MulAction.stabilizer (Perm α) x ⊓ MulAction.stabilizer (Perm α) y)
  let encode (t : T) : U := ⟨t₀.val⁻¹ * t.val, mem_inf.mpr ⟨
    N.mul_mem (N.inv_mem t₀.prop.2.2) t.prop.2.2, mem_inf.mpr ⟨
      MulAction.mem_stabilizer_iff.mpr (by
        change (t₀.val⁻¹ * t.val) x = x
        rw [Perm.mul_apply, t.prop.1]
        exact t₀.val.symm_apply_eq.mpr t₀.prop.1.symm),
      MulAction.mem_stabilizer_iff.mpr (by
        change (t₀.val⁻¹ * t.val) y = y
        rw [Perm.mul_apply, t.prop.2.1]
        exact t₀.val.symm_apply_eq.mpr t₀.prop.2.1.symm)⟩⟩⟩
  have hencode : Function.Injective encode := by
    intro s t h
    exact Subtype.ext (mul_left_cancel (congrArg (fun u : U => (u : Perm α)) h))
  have hUN : U ≤ N := inf_le_left
  let ρ := C.normalizerMonoidHom.comp (Subgroup.inclusion hUN)
  have hAut : Nat.card (MulAut C) = 2 := by
    let : IsCyclic C := isCyclic_zpowers d
    rw [IsCyclic.card_mulAut, show Nat.card C = 3 from (Nat.card_zpowers d).trans hd]
    decide +kernel
  have hrange : Nat.card ρ.range ≤ 2 := hAut ▸ ρ.range.card_le_card_group
  let B : Finset α := ({x, y} : Finset α)ᶜ
  let dB : Perm B := d.subtypePerm (perm_mem_compl_pair_iff d hx hy)
  have hdBc : dB.cycleType = d.cycleType := by
    have he : Perm.ofSubtype dB = d := by
      apply Perm.ofSubtype_subtypePerm
      intro z hz
      simp only [B, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun he => hz (he.symm ▸ hx), fun he => hz (he.symm ▸ hy)⟩
    exact Perm.cycleType_ofSubtype.symm.trans (congrArg Perm.cycleType he)
  have hsize : Fintype.card B - dB.cycleType.sum = f - 2 := by
    have hf : Fintype.card α - d.cycleType.sum = f := by
      rw [← Perm.card_fixedPoints, ← Nat.card_eq_fintype_card, hfixed]
    have hB : Fintype.card B = Fintype.card α - 2 := by
      rw [Fintype.card_coe, show B = ({x, y} : Finset α)ᶜ from rfl,
        Finset.card_compl, Finset.card_pair hxy]
    rw [hB, hdBc, ← hf]
    omega
  have hcentral : Nat.card (centralizer ({dB} : Set (Perm B))) =
      (f - 2).factorial * 3 ^ c * c.factorial := by
    rw [Perm.nat_card_centralizer, hsize, hdBc, htype]
    cases c with
    | zero => simp
    | succ c =>
      have ht : (Multiset.replicate (c + 1) 3).toFinset = {3} := by
        ext n
        have hc : c + 1 ≠ 0 := by omega
        rw [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
        exact ⟨And.right, fun h => ⟨hc, h⟩⟩
      rw [ht, Finset.prod_singleton, Multiset.count_replicate_self, Multiset.prod_replicate]
  have hkx (k : ρ.ker) : k.val.val x = x :=
    MulAction.mem_stabilizer_iff.mp (mem_inf.mp (mem_inf.mp k.val.prop).2).1
  have hky (k : ρ.ker) : k.val.val y = y :=
    MulAction.mem_stabilizer_iff.mp (mem_inf.mp (mem_inf.mp k.val.prop).2).2
  have hkc (k : ρ.ker) : k.val.val * d = d * k.val.val := by
    have h : Subgroup.inclusion hUN k.val ∈ C.normalizerMonoidHom.ker :=
      MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp k.prop)
    rw [Subgroup.normalizerMonoidHom_ker] at h
    have h' : k.val.val ∈ centralizer (C : Set (Perm α)) := h
    exact (mem_centralizer_iff.mp h' d (mem_zpowers d)).symm
  let restrict (k : ρ.ker) : centralizer ({dB} : Set (Perm B)) :=
    ⟨k.val.val.subtypePerm (perm_mem_compl_pair_iff _ (hkx k) (hky k)),
      mem_centralizer_singleton_iff.mpr (by
        apply Equiv.ext
        intro b
        apply Subtype.ext
        exact congrArg (fun u : Perm α => u b.val) (hkc k))⟩
  have hrestrict : Function.Injective restrict := by
    intro k l h
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro z
    by_cases hzx : z = x
    · subst z
      exact (hkx k).trans (hkx l).symm
    by_cases hzy : z = y
    · subst z
      exact (hky k).trans (hky l).symm
    let b : B := ⟨z, by simpa [B] using And.intro hzx hzy⟩
    exact congrArg (fun u : centralizer ({dB} : Set (Perm B)) => (u.val b).val) h
  have hker : Nat.card ρ.ker ≤ (f - 2).factorial * 3 ^ c * c.factorial :=
    (Nat.card_le_card_of_injective restrict hrestrict).trans_eq hcentral
  calc
    Nat.card T ≤ Nat.card U := Nat.card_le_card_of_injective encode hencode
    _ = Nat.card ρ.ker * Nat.card ρ.range := (Subgroup.card_ker_mul_card_range ρ).symm
    _ ≤ ((f - 2).factorial * 3 ^ c * c.factorial) * 2 := Nat.mul_le_mul hker hrange
    _ = _ := by ac_rfl

end Erdos1160
