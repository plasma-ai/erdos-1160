module

public import Erdos1160.SylowMarkedTwoGenerators
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.SplitActionCount
import Mathlib.GroupTheory.IndexNormal

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Each index-p subgroup in a p-group is the kernel of a homomorphism to the cyclic group of order p. -/
theorem card_index_prime_subgroups_le {V : Type} [Group V] [Finite V] {p a : ℕ} (hp : p.Prime)
    (hV : Nat.card V = p ^ a) (hmin : (p ^ a).minFac = p) :
    Nat.card {H : Subgroup V // H.index = p} ≤ p ^ a / (p - 1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let B := Multiplicative (ZMod p)
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Finite B := inferInstanceAs (Finite (Multiplicative (ZMod p)))
  let : Finite (V →* B) := Finite.of_injective (fun f : V →* B => (f : V → B)) DFunLike.coe_injective
  have hB : Nat.card B = p := by simp [B]
  let T := {H : Subgroup V // H.index = p}
  have hex (t : T) : ∃ f : V →* B, f.ker = t.val ∧ Function.Surjective f := by
    let H := t.val
    let : H.Normal := Subgroup.normal_of_index_eq_minFac_card (t.property.trans (by rw [hV, hmin]))
    have hq : Nat.card (V ⧸ H) = p := H.index_eq_card.symm.trans t.property
    let e : (V ⧸ H) ≃* B := mulEquivOfPrimeCardEq hq hB
    refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' H), ?_, e.surjective.comp (QuotientGroup.mk'_surjective H)⟩
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let φ (t : T) := (hex t).choose
  let f (t : T × MulAut B) := t.2.toMonoidHom.comp (φ t.1)
  have hker (t : T × MulAut B) : (f t).ker = t.1.val :=
    (MonoidHom.ker_comp_of_injective _ _ t.2.injective).trans (hex t.1).choose_spec.1
  have hi : Function.Injective f := by
    rintro ⟨t, a⟩ ⟨s, b⟩ he
    have hh : t = s := Subtype.ext ((hker (t, a)).symm.trans ((congrArg MonoidHom.ker he).trans (hker (s, b))))
    subst s
    have hab : a = b := by
      apply MulEquiv.ext
      intro x
      obtain ⟨y, rfl⟩ := (hex t).choose_spec.2 x
      exact DFunLike.congr_fun he y
    subst b
    rfl
  have hAut : Nat.card (MulAut B) = p - 1 := by
    let : IsCyclic B := isCyclic_of_prime_card hB
    rw [IsCyclic.card_mulAut, hB, Nat.totient_prime hp]
  have hc : Nat.card (V →* B) ≤ Nat.card B ^ Group.rank V := card_monoidHom_le_card_pow_rank
  rw [hB] at hc
  have h := (Nat.card_le_card_of_injective f hi).trans (hc.trans
    (Nat.pow_le_pow_right hp.pos (rank_le_of_card_prime_pow V hp hV)))
  rw [Nat.card_prod, hAut] at h
  exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.one_lt)).mpr h

end Erdos1160
