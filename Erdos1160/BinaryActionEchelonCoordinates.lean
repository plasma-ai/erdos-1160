module

public import Erdos1160.BinarySurjectionCoordinates
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.StdBasis

/-!
# Reduced coordinate rows for an image of a binary linear map
-/

@[expose] public section

open Finset Submodule

namespace Erdos1160

private abbrev F := ZMod 2

/-- The nonpivot cells to the left of a row's pivot. -/
abbrev BinaryEchelonCell {n : ℕ} (s : Finset (Fin n)) :=
  {p : Fin n × Fin n // p.1 ∈ s ∧ p.2 ∉ s ∧ p.2 < p.1}

/-- A reduced binary row code uses one bit per nonpivot cell preceding its pivot. -/
abbrev BinaryEchelonCode (n : ℕ) := (s : Finset (Fin n)) × (BinaryEchelonCell s → ZMod 2)

/-- A row indexed by a pivot has a single one on the pivot columns. -/
def binaryEchelonRow {n : ℕ} (c : BinaryEchelonCode n) (i : c.1) (j : Fin n) : ZMod 2 :=
  if j = i.val then 1 else if h : j ∉ c.1 ∧ j < i.val then c.2 ⟨(i.val,j),i.property,h⟩ else 0

private theorem last_nonzero {n : ℕ} (x : Fin n → F) (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ∀ j, i < j → x j = 0 := by
  classical
  let s := univ.filter (fun j => x j ≠ 0)
  have hs : s.Nonempty := by
    by_contra! he
    apply hx
    funext j
    by_contra hn
    have hj : j ∈ s := mem_filter.mpr ⟨mem_univ _,hn⟩
    simp [he] at hj
  let i := s.max' hs
  refine ⟨i,(mem_filter.mp (s.max'_mem hs)).2,fun j hij => ?_⟩
  by_contra hn
  exact hij.not_ge (s.le_max' j (mem_filter.mpr ⟨mem_univ _,hn⟩))

/-- Every binary subspace has a reduced row code with its prescribed pivot-coordinate reads. -/
theorem exists_binaryEchelonCode {n : ℕ} (H : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∃ (c : BinaryEchelonCode n) (e : H ≃ₗ[ZMod 2] (c.1 → ZMod 2)),
      (∀ x i, e x i = x.val i.val) ∧ (∀ i, (e.symm (Pi.single i 1)).val = binaryEchelonRow c i) := by
  classical
  let s := univ.filter fun i : Fin n => ∃ z : H, z.val i ≠ 0 ∧ ∀ j, i < j → z.val j = 0
  let π : H →ₗ[F] (s → F) := LinearMap.pi fun i => (LinearMap.proj i.val).comp H.subtype
  have hinj : Function.Injective π := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    change z = 0
    apply Subtype.ext
    by_contra hn
    obtain ⟨j,hj,hrest⟩ := last_nonzero z.val hn
    have hs : j ∈ s := mem_filter.mpr ⟨mem_univ _,z,hj,hrest⟩
    exact hj (congrFun (show π z = 0 from hz) ⟨j,hs⟩)
  have hsingle (i : s) : Pi.single i (1 : F) ∈ π.range := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      obtain ⟨z,hz,hz'⟩ := (mem_filter.mp i.property).2
      have hval : z.val i.val = 1 := (by decide +kernel : ∀ a : F, a ≠ 0 → a = 1) _ hz
      let w : s → F := ∑ j ∈ univ.filter (· < i), (π z j) • Pi.single j (1 : F)
      have hw : w ∈ π.range := Submodule.sum_mem _ (fun j hj =>
        π.range.smul_mem _ (ih j (mem_filter.mp hj).2))
      have hread : π z = w + Pi.single i 1 := by
        funext k
        change z.val k.val = w k + (Pi.single i 1 : s → F) k
        simp only [w,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero]
        rcases lt_trichotomy k i with hk | rfl | hk
        · simp [hk,hk.ne]
          rfl
        · simp [hval]
        · simp [hk.not_gt,hk.ne.symm,hz' _ hk]
      exact (show π z - w = Pi.single i 1 by rw [hread]; abel) ▸
        π.range.sub_mem (LinearMap.mem_range_self π z) hw
  have hsurj : Function.Surjective π := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← (Pi.basisFun F s).span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    rw [Pi.basisFun_apply]
    exact hsingle i
  let e := LinearEquiv.ofBijective π ⟨hinj,hsurj⟩
  let c : BinaryEchelonCode n := ⟨s,fun p => (e.symm (Pi.single ⟨p.val.1,p.property.1⟩ 1)).val p.val.2⟩
  refine ⟨c,e,fun _ _ => rfl,?_⟩
  intro i
  let z := e.symm (Pi.single i 1)
  have he : π z = Pi.single i 1 := e.apply_symm_apply _
  have hp (j : s) : z.val j.val = (Pi.single i 1 : s → F) j := congrFun he j
  funext j
  by_cases hj : j = i.val
  · subst j
    simpa [binaryEchelonRow,z] using hp i
  by_cases hs : j ∈ s
  · let k : s := ⟨j,hs⟩
    have hk : k ≠ i := fun h => hj (congrArg Subtype.val h)
    simpa [binaryEchelonRow,c,hj,hs,Pi.single_apply,hk,hk.symm,k,z] using hp k
  by_cases hlt : j < i.val
  · simp [binaryEchelonRow,c,hj,hs,hlt]
  have hij : i.val < j := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hj)
  have hjzero : z.val j = 0 := by
    by_contra hn
    have hne : z.val ≠ 0 := fun h => hn (congrFun h j)
    obtain ⟨k,hk,hrest⟩ := last_nonzero z.val hne
    have hsk : k ∈ s := mem_filter.mpr ⟨mem_univ _,z,hk,hrest⟩
    have hjk : j ≤ k := le_of_not_gt (fun h => hn (hrest _ h))
    let l : s := ⟨k,hsk⟩
    have hl : l ≠ i := fun h => (lt_of_lt_of_le hij hjk).ne (congrArg Subtype.val h).symm
    exact hk ((hp l).trans (Pi.single_eq_of_ne hl _))
  simpa [binaryEchelonRow,c,hj,hs,hlt,z] using hjzero

end Erdos1160

/-- info: 'Erdos1160.exists_binaryEchelonCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binaryEchelonCode
