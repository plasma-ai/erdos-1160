module

public import Erdos1160.AlternatingSimpleOuterCount
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Generating pairs with a prescribed element of order three
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- Conjugating the marked pair by an involution preserves its generated
subgroup. Simplicity identifies that subgroup inside the alternating group. -/
private theorem closure_pair_of_involution {D : Type*} [Group D] (H : Subgroup D)
    [IsSimpleGroup H] (a y : H) (t : D) (ht : t⁻¹ = t)
    (hD : closure ({(a : D), t} : Set D) = ⊤) (hy : (y : D) = t * a * t * (a : D)⁻¹)
    (hy1 : y ≠ 1) : closure ({a, y} : Set H) = ⊤ := by
  let J := closure ({a, y} : Set H)
  let K := J.map H.subtype
  have hK : K = closure ({(a : D), (y : D)} : Set D) := by
    change (closure _).map H.subtype = _
    rw [MonoidHom.map_closure, Set.image_pair]
    rfl
  have ha : (a : D) ∈ K := by rw [hK]; exact subset_closure (by simp)
  have hY : (y : D) ∈ K := by rw [hK]; exact subset_closure (by simp)
  have htt : t * t = 1 := by simpa only [ht] using inv_mul_cancel t
  let f := MulAut.conj t
  have hf (x : D) : f (f x) = x := by
    change t * (t * x * t⁻¹) * t⁻¹ = x
    calc
      _ = (t * t) * x * (t * t)⁻¹ := by group
      _ = x := by simp [htt]
  have hyf : (y : D) = f (a : D) * (a : D)⁻¹ := by
    simpa only [f, MulAut.conj_apply, ht] using hy
  have hfa : f (a : D) = (y : D) * a := by rw [hyf]; group
  have hfy : f (y : D) = (y : D)⁻¹ := by
    rw [hyf, map_mul, map_inv, hf, mul_inv_rev, inv_inv]
  have hc : K ≤ K.comap f.toMonoidHom := by
    conv_lhs => rw [hK]
    apply (closure_le _).mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · change f (a : D) ∈ K
      rw [hfa]
      exact K.mul_mem hY ha
    · obtain rfl := Set.mem_singleton_iff.mp hx
      change f (y : D) ∈ K
      rw [hfy]
      exact K.inv_mem hY
  have htN : t ∈ normalizer (K : Set D) := by
    apply mem_normalizer_iff.mpr
    intro x
    change x ∈ K ↔ f x ∈ K
    exact ⟨fun h => hc h, fun h => (hf x) ▸ (show f (f x) ∈ K from hc h)⟩
  have hN : normalizer (K : Set D) = ⊤ := by
    apply top_unique
    rw [← hD]
    apply (closure_le _).mpr
    exact Set.insert_subset_iff.mpr ⟨Subgroup.le_normalizer ha, Set.singleton_subset_iff.mpr htN⟩
  let : J.Normal := Subgroup.Normal.of_map_subtype (Subgroup.normalizer_eq_top_iff.mp hN)
  apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal J).resolve_left
  intro he
  have hym : y ∈ J := subset_closure (by simp)
  exact hy1 (Subgroup.mem_bot.mp (he ▸ hym))

private def smallSwap (d : ℕ) (hd : 5 ≤ d) : Perm (Fin d) :=
  let x : Fin d := ⟨0, by omega⟩
  swap x (finRotate d x)

private def smallLong (d : ℕ) (hd : 5 ≤ d) : Perm (Fin d) :=
  if d % 2 = 0 then finRotate d * smallSwap d hd else finRotate d

private def smallThree (d : ℕ) (hd : 5 ≤ d) : Perm (Fin d) :=
  let t := smallSwap d hd
  let a := smallLong d hd
  t * a * t * a⁻¹

private def smallThreeAt (d : ℕ) : Perm (Fin d) :=
  if h : 5 ≤ d then smallThree d h else 1

set_option maxRecDepth 4096 in
private theorem smallThree_order {d : ℕ} (hd : 5 ≤ d) (hu : d ≤ 10) :
    smallThreeAt d ^ 3 = 1 ∧ smallThreeAt d ≠ 1 := by
  interval_cases d <;> decide +kernel

/-- Between degrees five and ten, the alternating group has a generating
pair whose second member has order three. In degree eight the first has
order seven. -/
theorem alternating_small_marked_pair {d : ℕ} (hd : 5 ≤ d) (hu : d ≤ 10) :
    ∃ a y : alternatingGroup (Fin d), closure ({a, y} : Set (alternatingGroup (Fin d))) = ⊤ ∧
      orderOf y = 3 ∧ (d = 8 → orderOf a = 7) := by
  let H := alternatingGroup (Fin d)
  let x : Fin d := ⟨0, by omega⟩
  let c := finRotate d
  let t := smallSwap d hd
  let a := smallLong d hd
  let y := smallThree d hd
  have htwo : 2 ≤ d := by omega
  have hmove : c x ≠ x := Perm.mem_support.mp (by
    rw [show c.support = Finset.univ from support_finRotate_of_le htwo]
    exact Finset.mem_univ x)
  have hts : Perm.sign t = -1 := Perm.sign_swap hmove.symm
  have ht : t⁻¹ = t := symm_swap _ _
  have htt : t * t = 1 := swap_mul_self _ _
  have ha : a ∈ H := by
    change Perm.sign (smallLong d hd) = 1
    unfold smallLong
    split <;> simp only [map_mul, sign_finRotate, show Perm.sign (smallSwap d hd) = -1 from hts]
    all_goals interval_cases d <;> first | decide +kernel | omega
  have hy : y ∈ H := by
    change Perm.sign (t * a * t * a⁻¹) = 1
    change Perm.sign a = 1 at ha
    simp [map_mul, map_inv, ha, hts]
  have hD : closure ({a, t} : Set (Perm (Fin d))) = ⊤ := by
    have hgen := Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le htwo)
      (support_finRotate_of_le htwo) x
    apply top_unique
    rw [← hgen]
    apply (closure_le _).mpr
    have hta : t ∈ closure ({a, t} : Set (Perm (Fin d))) := subset_closure (by simp)
    have haa : a ∈ closure ({a, t} : Set (Perm (Fin d))) := subset_closure (by simp)
    refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr hta⟩
    by_cases he : d % 2 = 0
    · have heq : a * t = c := by change (if d % 2 = 0 then c * t else c) * t = c; rw [ite_eq_left he, mul_assoc, htt, mul_one]
      change c ∈ closure ({a, t} : Set (Perm (Fin d)))
      rw [← heq]
      exact (closure _).mul_mem haa hta
    · simpa [a, smallLong, he, c] using haa
  have hthree : smallThreeAt d = y := dite_eq_left hd
  obtain ⟨hypow, hyne⟩ := smallThree_order hd hu
  rw [hthree] at hypow hyne
  let A : H := ⟨a, ha⟩
  let Y : H := ⟨y, hy⟩
  let : IsSimpleGroup H := alternatingGroup.isSimpleGroup (by simpa using hd)
  refine ⟨A, Y, closure_pair_of_involution H A Y t ht hD rfl
    (fun h => hyne (congrArg Subtype.val h)), ?_, ?_⟩
  · rw [← orderOf_injective H.subtype H.subtype_injective Y]
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime hypow hyne
  · rintro rfl
    rw [← orderOf_injective H.subtype H.subtype_injective A]
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    change orderOf (smallLong 8 (by decide)) = 7
    apply orderOf_eq_prime
    · apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    · intro he
      have he' := congrArg (fun f : Perm (Fin 8) => f x) he
      revert he'
      change smallLong 8 (by decide) ⟨0, by decide⟩ ≠ (⟨0, by decide⟩ : Fin 8)
      decide +kernel

end Erdos1160
