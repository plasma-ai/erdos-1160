module

public import Erdos1160.RankFivePivotInvolutions
import all Erdos1160.HigmanSimsGeneratingTuples

/-!
# Counting elementary image subgroups containing the pivot
-/

@[expose] public section

open Subgroup Finset

namespace Erdos1160

/-- The coordinate pivot as an automorphism. -/
def rankFivePivotAut : MulAut RankFivePivotKernel where
  toFun := rankFivePivot
  invFun := rankFivePivot
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem pivot_ne_one : rankFivePivotAut ≠ 1 := by
  intro h
  have h' := congrArg (fun f : MulAut RankFivePivotKernel => f (Multiplicative.ofAdd ((1,0),(0,0),0))) h
  exact absurd h' (by decide +kernel)

/-- The elementary action images of order twice 2^k containing the pivot. -/
abbrev RankFivePivotProfile (k : ℕ) := {H : Subgroup (MulAut RankFivePivotKernel) //
  rankFivePivotAut ∈ H ∧ Nat.card H = 2 ^ (k+1) ∧
    ∀ f : H, (∀ x, f.val (rankFivePivot x) = rankFivePivot (f.val x)) ∧ ∀ x, f.val (f.val x) = x}

private instance : Finite (MulAut RankFivePivotKernel) := Finite.of_injective
  (fun a : MulAut RankFivePivotKernel => (a : RankFivePivotKernel → RankFivePivotKernel)) DFunLike.coe_injective

/-- Dividing marked tuples by the multiplicity of bases extending the distinguished pivot. -/
theorem card_rankFivePivotProfile_mul_le (k : ℕ) :
    Nat.card (RankFivePivotProfile k) * (2 ^ k) ^ k ≤ 160 ^ k := by
  classical
  let I := RankFivePivotProfile k
  let A := {f : MulAut RankFivePivotKernel // (∀ x, f (rankFivePivot x) = rankFivePivot (f x)) ∧
    ∀ x, f (f x) = x}
  let p (H : I) : H.val := ⟨rankFivePivotAut, H.property.1⟩
  let U (H : I) := closure ({p H} : Set H.val)
  let D (H : I) := Higman.ExtendingTuples (U H) k
  have hcard (H : I) : 2 ≤ Nat.card (U H) := by
    let v : U H := ⟨p H, subset_closure (Set.mem_singleton _)⟩
    have hne : v ≠ 1 := fun he => pivot_ne_one (congrArg (fun z : U H => z.val.val) he)
    let _ : Nontrivial (U H) := ⟨⟨v,1,hne⟩⟩
    let _ := Fintype.ofFinite (U H)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have htuples (H : I) : (2 ^ k) ^ k ≤ Nat.card (D H) := by
    have hi : (U H).index ≤ 2 ^ k := by
      have hm := (U H).index_mul_card.trans (H.property.2.1.trans (pow_succ 2 k))
      have hle := Nat.mul_le_mul_left (U H).index (hcard H)
      omega
    have ht := Higman.card_extendingTuples_ge k (U H) hi
    have hhalf : Nat.card H.val / 2 = 2 ^ k := by
      calc
        _ = 2 ^ (k+1) / 2 := congrArg (· / 2) H.property.2.1
        _ = _ := by rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact (congrArg (· ^ k) hhalf).symm.trans_le ht
  let enc (x : (H : I) × D H) (i : Fin k) : A := ⟨(x.2.val i).val, x.1.property.2.2 _⟩
  have hdec (x : (H : I) × D H) :
      closure {rankFivePivotAut} ⊔ closure (Set.range (fun i => (enc x i).val)) = x.1.val := by
    have h := congrArg (Subgroup.map x.1.val.subtype) x.2.property
    simp only [Subgroup.map_sup, U, MonoidHom.map_closure, Set.image_singleton, ← Set.range_comp, Subgroup.map_top,
      x.1.val.range_subtype] at h
    exact h
  have hinj : Function.Injective enc := by
    rintro ⟨H,v⟩ ⟨J,w⟩ h
    have he : H = J := Subtype.ext ((hdec ⟨H,v⟩).symm.trans (by rw [h, hdec]))
    subst J
    congr 1
    apply Subtype.ext
    funext i
    exact Subtype.ext (congrArg (fun f : Fin k → A => (f i).val) h)
  let _ := Fintype.ofFinite I
  calc
    _ = ∑ _H : I, (2 ^ k) ^ k := by change Nat.card I * _ = _; simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ H : I, Nat.card (D H) := sum_le_sum fun H _ => htuples H
    _ = Nat.card ((H : I) × D H) := Nat.card_sigma.symm
    _ ≤ Nat.card (Fin k → A) := Nat.card_le_card_of_injective enc hinj
    _ = Nat.card A ^ k := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ _ := Nat.pow_le_pow_left card_rankFivePivotInvolutions_le _

/-- All possible nontrivial images of quotient rank at most five. -/
theorem card_rankFivePivotProfiles_le :
    Nat.card ((j : Fin 5) × RankFivePivotProfile j.val) ≤ 19681 := by
  let _ (j : Fin 5) : Finite (RankFivePivotProfile j.val) := inferInstanceAs (Finite (Subtype _))
  rw [Nat.card_sigma]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ]
  have h₀ := card_rankFivePivotProfile_mul_le 0
  have h₁ := card_rankFivePivotProfile_mul_le 1
  have h₂ := card_rankFivePivotProfile_mul_le 2
  have h₃ := card_rankFivePivotProfile_mul_le 3
  have h₄ := card_rankFivePivotProfile_mul_le 4
  change Nat.card (RankFivePivotProfile 0) * 1 ≤ 1 at h₀
  change Nat.card (RankFivePivotProfile 1) * 2 ≤ 160 at h₁
  change Nat.card (RankFivePivotProfile 2) * 16 ≤ 25600 at h₂
  change Nat.card (RankFivePivotProfile 3) * 512 ≤ 4096000 at h₃
  change Nat.card (RankFivePivotProfile 4) * 65536 ≤ 655360000 at h₄
  change Nat.card (RankFivePivotProfile 0) + (Nat.card (RankFivePivotProfile 1) + (Nat.card (RankFivePivotProfile 2) + (Nat.card (RankFivePivotProfile 3) + Nat.card (RankFivePivotProfile 4)))) ≤ 19681
  exact (fun (a b c d e : ℕ) (ha : a * 1 ≤ 1) (hb : b * 2 ≤ 160) (hc : c * 16 ≤ 25600)
    (hd : d * 512 ≤ 4096000) (he : e * 65536 ≤ 655360000) =>
    show a + (b + (c + (d + e))) ≤ 19681 by omega) _ _ _ _ _ h₀ h₁ h₂ h₃ h₄

end Erdos1160

/-- info: 'Erdos1160.card_rankFivePivotProfiles_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_rankFivePivotProfiles_le
