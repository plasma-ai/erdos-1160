module

public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.SplitActionCount
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Finite.Perm

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160

/-- A common Sylow subgroup supplies labelled representatives after a change of coordinates. -/
theorem exists_binary_permutation_sylow_representative {T : Type*} [Group T] {q : ℕ}
    (hT : IsPGroup 2 T) (S : Sylow 2 (Equiv.Perm (Fin q))) (φ : T →* Equiv.Perm (Fin q)) :
    ∃ (ψ : T →* S) (e : Equiv.Perm (Fin q)), ∀ g x, e (φ g x) = (ψ g).val (e x) := by
  classical
  have hr : IsPGroup 2 φ.range := hT.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  obtain ⟨P, hp⟩ := hr.exists_le_sylow
  obtain ⟨e, he⟩ := exists_smul_eq (Equiv.Perm (Fin q)) P S
  have hmap := congrArg (fun Q : Sylow 2 (Equiv.Perm (Fin q)) => (Q : Subgroup (Equiv.Perm (Fin q)))) he
  rw [Sylow.coe_subgroup_smul] at hmap
  let χ := (MulAut.conj e).toMonoidHom.comp φ
  have hχ : χ.range ≤ S := by
    change ((MulAut.conj e).toMonoidHom.comp φ).range ≤ S
    rw [MonoidHom.range_comp]
    change (P : Subgroup (Equiv.Perm (Fin q))).map (MulAut.conj e).toMonoidHom = S at hmap
    exact hmap ▸ Subgroup.map_mono hp
  refine ⟨χ.codRestrict S (fun x => hχ ⟨x,rfl⟩), e, ?_⟩
  intro g x
  change e (φ g x) = e (φ g (e.symm (e x)))
  rw [e.symm_apply_apply]

/-- Number of homomorphisms into a fixed Sylow two-subgroup of the symmetric group. -/
theorem card_binary_permutation_sylow_homs_le {T : Type*} [Group T] [Finite T] {u q : ℕ}
    (hT : Nat.card T = 2^u) (S : Sylow 2 (Equiv.Perm (Fin q))) :
    Nat.card (T →* S) ≤ 2^(u*q) := by
  have hs : Nat.card S ≤ 2^q := by
    rw [S.card_eq_multiplicity, Nat.card_perm, Nat.card_fin]
    apply Nat.pow_le_pow_right (by decide)
    simpa using Nat.factorization_factorial_le_div_pred Nat.prime_two q
  calc
    Nat.card (T →* S) ≤ Nat.card S ^ Group.rank T := card_monoidHom_le_card_pow_rank
    _ ≤ (2^q)^u := (Nat.pow_le_pow_left hs _).trans
      (Nat.pow_le_pow_right (by positivity) (rank_le_of_card_two_pow T hT))
    _ = 2^(u*q) := by rw [← pow_mul, Nat.mul_comm]

/-- A finite family of actual representatives, indexed by maps into the common Sylow subgroup. -/
theorem binary_permutation_sylow_atlas {T : Type*} [Group T] [Finite T] {u q : ℕ}
    (hT : Nat.card T = 2^u) (S : Sylow 2 (Equiv.Perm (Fin q))) :
    Finite (T →* S) ∧ Nat.card (T →* S) ≤ 2^(u*q) ∧
      ∀ φ : T →* Equiv.Perm (Fin q), ∃ (ψ : T →* S) (e : Equiv.Perm (Fin q)),
        ∀ g x, e (φ g x) = (ψ g).val (e x) :=
  ⟨Finite.of_injective (fun f : T →* S => (f : T → S)) DFunLike.coe_injective,
    card_binary_permutation_sylow_homs_le hT S,
    exists_binary_permutation_sylow_representative (IsPGroup.of_card hT) S⟩

/-- A bound on permutation actions up to simultaneous relabelling. -/
theorem card_pairwise_nonconjugate_binary_permutation_actions_le {T I : Type*} [Group T] [Finite T]
    {u q : ℕ} (hT : Nat.card T = 2^u) (ρ : I → T →* Equiv.Perm (Fin q))
    (hd : ∀ i j, (∃ e : Equiv.Perm (Fin q), ∀ g x, e (ρ i g x) = ρ j g (e x)) → i = j) :
    Nat.card I ≤ 2^(u*q) := by
  classical
  let S : Sylow 2 (Equiv.Perm (Fin q)) := default
  let : Finite (T →* S) := Finite.of_injective (fun f : T →* S => (f : T → S)) DFunLike.coe_injective
  choose ψ e he using fun i => exists_binary_permutation_sylow_representative (IsPGroup.of_card hT) S (ρ i)
  have hi : Function.Injective ψ := by
    intro i j h
    apply hd i j
    refine ⟨(e i).trans (e j).symm, ?_⟩
    intro g x
    apply (e j).injective
    change e j ((e j).symm (e i (ρ i g x))) = e j (ρ j g ((e j).symm (e i x)))
    rw [(e j).apply_symm_apply, he i, he j, (e j).apply_symm_apply, h]
  exact (Nat.card_le_card_of_injective ψ hi).trans (card_binary_permutation_sylow_homs_le hT S)

end Erdos1160
