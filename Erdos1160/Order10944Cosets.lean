module

public import Erdos1160.SharedSylowDegreeBound

public section

open Equiv Subgroup
namespace Erdos1160.Order10944

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Cosets give a faithful permutation action with three free nineteen-cycles. -/
theorem exists_free_action (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 10944) :
    ∃ ρ : G →* Perm (Fin 57), Function.Injective ρ ∧
      ∀ z : G, orderOf z = 19 → ∀ x, ρ z x ≠ x := by
  classical
  obtain ⟨K, hK, h64, h57⟩ := exists_subgroup_of_shared_sylow_bound
    (p := 2) (a := 6) (m := 171) (u := 64) (v := 32) (D := 57)
    Nat.prime_two hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  let X := G ⧸ K
  let f := MulAction.toPermHom G X
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore).resolve_right
    (fun he => hK (top_le_iff.mp (he ▸ K.normalCore_le)))
  have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (K.normalCore_eq_ker.symm.trans hcore)
  have hd := card_dvd_of_injective f hf
  rw [Nat.card_perm, hG, ← K.index_eq_card] at hd
  have hind := K.card_mul_index
  rw [hG] at hind
  have h171 : K.index ∣ 171 := by
    obtain ⟨u, hu⟩ := h64
    rw [hu, Nat.mul_assoc] at hind
    exact ⟨u, (show u * K.index = 171 by omega).symm.trans (Nat.mul_comm _ _)⟩
  have ht : ∀ d ∈ (171 : ℕ).divisors, d ≤ 57 → (19 ≤ d ∨ 10944 ∣ d.factorial) →
      d = 19 ∨ d = 57 := by decide +kernel
  have hcases := ht _ (Nat.mem_divisors.mpr ⟨h171, by decide⟩) h57 (Or.inr hd)
  have hfree : ¬ 19 ∣ Nat.card K := by
    rcases hcases with h | h <;> rw [h] at hind
    · have h576 : Nat.card K = 576 := by omega
      rw [h576]; decide
    · have h192 : Nat.card K = 192 := by omega
      rw [h192]; decide
  let d := if K.index = 19 then 3 else 1
  let Y := X × Fin d
  have hY : Nat.card Y = 57 := by
    rw [Nat.card_prod, Nat.card_fin, ← K.index_eq_card]
    rcases hcases with h | h <;> simp [d, h]
  let e := (Finite.equivFin Y).trans (finCongr hY)
  let F : G →* Perm Y := {
    toFun := fun g => (f g).prodCongr (Equiv.refl (Fin d))
    map_one' := by rw [map_one]; rfl
    map_mul' := by intro a b; rw [map_mul]; rfl }
  let i : Fin d := ⟨0, by dsimp [d]; split <;> decide⟩
  have hF : Function.Injective F := by
    intro a b he
    exact hf (Equiv.ext fun x => congrArg Prod.fst (congrArg (fun s : Perm Y => s (x,i)) he))
  refine ⟨e.permCongrHom.toMonoidHom.comp F, e.permCongrHom.injective.comp hF, ?_⟩
  intro z hz y he
  have he' : F z (e.symm y) = e.symm y := e.injective (by simpa using he)
  have hx : f z (e.symm y).1 = (e.symm y).1 := congrArg Prod.fst he'
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e.symm y).1
  rw [← hg] at hx
  have hx' := hx.symm
  change (QuotientGroup.mk g : X) = QuotientGroup.mk (z * g) at hx'
  have hm : MulAut.conj g⁻¹ z ∈ K := by
    simpa only [MulAut.conj_apply, inv_inv, mul_assoc] using QuotientGroup.eq.mp hx'
  have ho := ((MulAut.conj g⁻¹).orderOf_eq z).trans hz
  exact hfree (ho ▸ K.orderOf_dvd_natCard hm)

end Erdos1160.Order10944
