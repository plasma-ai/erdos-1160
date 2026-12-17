module

public import Erdos1160.OrderTwentyOneTable

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange

/-!
# Relabeling order-twenty-one Cayley connection lists
-/

@[expose] public section

namespace Erdos1160

open Equiv Finset

/-- Relabel by scaling the two cyclic factors when `c = 1`, or by an
invertible affine change of the order-seven coordinate when `c = 2`. -/
def cayley21Relabel (c : ℕ) (a : Fin 6) (b : Fin 7) (x : Fin 21) : Fin 21 :=
  if c = 1 then
    Fin.ofNat 21 (((a.val + 1) * (x.val % 7)) % 7 +
      7 * (((b.val % 2 + 1) * (x.val / 7)) % 3))
  else
    Fin.ofNat 21 (((a.val + 1) * (x.val % 7) + b.val * (2 ^ (x.val / 7) - 1)) % 7 +
      7 * (x.val / 7))

/-- The root-preserving permutations that respect the multiplication table. -/
def IsCayley21TableRelabel (c : ℕ) (p : Perm (Fin 21)) : Prop :=
  p 0 = 0 ∧ ∀ i j, p (orderTwentyOneMul c i j) = orderTwentyOneMul c (p i) (p j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem cayley21Relabel_valid {c : ℕ} (hc : c = 1 ∨ c = 2)
    (a : Fin 6) (b : Fin 7) :
    cayley21Relabel c a b 0 = 0 ∧ Function.Injective (cayley21Relabel c a b) ∧
      ∀ i j, cayley21Relabel c a b (orderTwentyOneMul c i j) =
        orderTwentyOneMul c (cayley21Relabel c a b i) (cayley21Relabel c a b j) := by
  have h₁ : ∀ (a : Fin 6) (b : Fin 7), cayley21Relabel 1 a b 0 = 0 ∧
      (∀ i j, cayley21Relabel 1 a b i = cayley21Relabel 1 a b j → i = j) ∧
      ∀ i j, cayley21Relabel 1 a b (orderTwentyOneMul 1 i j) =
        orderTwentyOneMul 1 (cayley21Relabel 1 a b i) (cayley21Relabel 1 a b j) := by
    decide +kernel
  have h₂ : ∀ (a : Fin 6) (b : Fin 7), cayley21Relabel 2 a b 0 = 0 ∧
      (∀ i j, cayley21Relabel 2 a b i = cayley21Relabel 2 a b j → i = j) ∧
      ∀ i j, cayley21Relabel 2 a b (orderTwentyOneMul 2 i j) =
        orderTwentyOneMul 2 (cayley21Relabel 2 a b i) (cayley21Relabel 2 a b j) := by
    decide +kernel
  rcases hc with rfl | rfl
  · exact ⟨(h₁ a b).1, fun _ _ => (h₁ a b).2.1 _ _, (h₁ a b).2.2⟩
  · exact ⟨(h₂ a b).1, fun _ _ => (h₂ a b).2.1 _ _, (h₂ a b).2.2⟩

/-- Code a connection set by the sum of its vertex bits. -/
def cayley21ListCode (D : List (Fin 21)) : ℕ :=
  (D.map fun i => 2 ^ i.val).sum

/-- The connection list minimizes its code among the explicit relabelings. -/
def cayley21Canonical (c : ℕ) (D : List (Fin 21)) : Bool :=
  let code := cayley21ListCode D
  (List.finRange 6).all fun a =>
    ((List.finRange 7).filter fun b => (c != 1) || (b.val < 2)).all fun b =>
      decide (code ≤ cayley21ListCode (D.map (cayley21Relabel c a b)))

private theorem mem_finRange_twenty_one_tail_iff (i : Fin 21) :
    i ∈ (List.finRange 21).tail ↔ i ≠ 0 := by
  revert i
  decide +kernel

/-- Some relabeling sends every connection list to a canonical connection
list of the same length. -/
theorem exists_cayley21_canonical_connection {c : ℕ} {D : List (Fin 21)}
    (hc : c = 1 ∨ c = 2) (hD : D.Sublist (List.finRange 21).tail) :
    ∃ E : List (Fin 21), E.Sublist (List.finRange 21).tail ∧ E.length = D.length ∧
      cayley21Canonical c E = true ∧
      ∃ p : Perm (Fin 21), IsCayley21TableRelabel c p ∧ ∀ i, i ∈ E ↔ i ∈ D.map p := by
  classical
  let A : Finset (Perm (Fin 21)) := Finset.univ.filter (IsCayley21TableRelabel c)
  let normalize (p : Perm (Fin 21)) := (List.finRange 21).tail.filter ((D.map p).contains)
  have hA (p : Perm (Fin 21)) : p ∈ A ↔ IsCayley21TableRelabel c p := by simp [A]
  have hAn : A.Nonempty := ⟨1, (hA _).mpr ⟨rfl, fun _ _ => rfl⟩⟩
  have hN (p : Perm (Fin 21)) (hp : IsCayley21TableRelabel c p) (i : Fin 21) :
      i ∈ normalize p ↔ i ∈ D.map p := by
    rw [List.mem_filter, mem_finRange_twenty_one_tail_iff, List.contains_iff_mem]
    exact ⟨And.right, fun hi => ⟨fun h0 => by
      obtain ⟨j, hj, hji⟩ := List.mem_map.mp hi
      exact ((mem_finRange_twenty_one_tail_iff j).mp (hD.subset hj))
        (p.injective (hji.trans (h0.trans hp.1.symm))), hi⟩⟩
  have hDN : D.Nodup := (hD.trans (List.tail_sublist _)).nodup (List.nodup_finRange _)
  have hsub (p : Perm (Fin 21)) : (normalize p).Sublist (List.finRange 21).tail := List.filter_sublist
  have hperm (p : Perm (Fin 21)) (hp : IsCayley21TableRelabel c p) :
      (normalize p).Perm (D.map p) :=
    (List.perm_ext_iff_of_nodup ((hsub p).trans (List.tail_sublist _) |>.nodup (List.nodup_finRange _))
      (hDN.map p.injective)).mpr (hN p hp)
  let codes := A.image (fun p => cayley21ListCode (normalize p))
  have hcodes : codes.Nonempty := hAn.image _
  obtain ⟨p, hpA, hpmin⟩ := Finset.mem_image.mp (Finset.min'_mem codes hcodes)
  have hp : IsCayley21TableRelabel c p := (hA p).mp hpA
  let E := normalize p
  have hlen : E.length = D.length := (hperm p hp).length_eq.trans (List.length_map p)
  refine ⟨E, hsub p, hlen, ?_, p, hp, hN p hp⟩
  unfold cayley21Canonical
  apply List.all_eq_true.mpr
  intro a _
  apply List.all_eq_true.mpr
  intro b _
  obtain ⟨hq₀, hqinj, hqmul⟩ := cayley21Relabel_valid hc a b
  let q := Equiv.ofBijective (cayley21Relabel c a b) ⟨hqinj, Finite.surjective_of_injective hqinj⟩
  have hq : IsCayley21TableRelabel c q := ⟨hq₀, hqmul⟩
  have hpq : IsCayley21TableRelabel c (p.trans q) := by
    refine ⟨by rw [Equiv.trans_apply, hp.1, hq.1], fun i j => ?_⟩
    simp only [Equiv.trans_apply, hp.2, hq.2]
  have hqcode : cayley21ListCode (normalize (p.trans q)) ∈ codes :=
    Finset.mem_image.mpr ⟨p.trans q, (hA _).mpr hpq, rfl⟩
  have hle := Finset.min'_le codes _ hqcode
  have hsame : (normalize (p.trans q)).Perm (E.map (cayley21Relabel c a b)) := by
    have hright := ((hperm p hp).map q).symm
    rw [List.map_map] at hright
    exact (hperm _ hpq).trans hright
  rw [← hpmin, show cayley21ListCode (normalize (p.trans q)) =
      cayley21ListCode (E.map (cayley21Relabel c a b)) from (hsame.map _).sum_eq] at hle
  exact decide_eq_true hle

end Erdos1160

/-- info: 'Erdos1160.exists_cayley21_canonical_connection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_cayley21_canonical_connection
