module

public import Erdos1160.SimpleAbelianSylowTransfer
public import Erdos1160.SylowCore

/-!
# Centralizers of invariant subgroups of order five

If the entire Sylow normalizer preserves a subgroup of order five,
its normalizer acts nontrivially there by transfer. The equality of
the local and global Sylow normalizer orders detects this situation.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

local instance lineCentralizerPrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem five_line_centralizer_ne {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hgt : 25 < Nat.card G) (P : Sylow 5 G) (hP : Nat.card P = 25)
    (L : Subgroup G) (hle : L ≤ P.toSubgroup) (hL : Nat.card L = 5)
    (hs : Nat.card (Sylow 5 (normalizer (L : Set G))) = 6)
    {s : ℕ} (hn : Nat.card (normalizer (P : Set G)) = s)
    (hd : Nat.card (normalizer (L : Set G)) ∣ s * 6) :
    Nat.card (centralizer (L : Set G)) ≠ s * 6 := by
  have hs0 : 0 < s := hn ▸ Nat.card_pos (α := normalizer (P : Set G))
  intro he
  let H := normalizer (L : Set G)
  let N := normalizer (P : Set G)
  have hc : H ≤ centralizer (L : Set G) :=
    (eq_of_le_of_card_ge (centralizer_le_normalizer _)
      (by rw [he]; exact Nat.le_of_dvd (by omega) hd)).ge
  have hH : Nat.card H = s * 6 := by
    rw [le_antisymm hc (centralizer_le_normalizer _), he]
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hP
  have hPH : P.toSubgroup ≤ H := (le_centralizer_iff.mp
    (hle.trans P.le_centralizer)).trans (centralizer_le_normalizer _)
  let A := P.subtype hPH
  let M := N.subgroupOf H
  have hm : Nat.card M = s := by
    have h := (normalizer (A : Set H)).card_mul_index
    rw [← A.card_eq_index_normalizer, hs, hH] at h
    rw [show M = normalizer (A : Set H) from subgroupOf_normalizer_eq hPH]
    omega
  have hN : N ≤ H := by
    have hle' : M.map H.subtype ≤ N := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    have heq := eq_of_le_of_card_ge hle' (by
      rw [card_map_of_injective H.subtype_injective, hm]
      exact hn.le)
    exact heq ▸ Subgroup.map_subtype_le M
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := L) 5 (by rw [hL])
  have hproper : P.toSubgroup ≠ ⊤ := by
    intro he
    rw [he, card_top] at hP
    omega
  have hz' := eq_one_of_centralizes_abelian_sylow_normalizer P
    hproper (hle z.property)
    ((le_centralizer_iff.mp (hN.trans hc)) z.property)
  have ho := (Subgroup.orderOf_coe z).trans hz
  rw [hz', orderOf_one] at ho
  contradiction

end Erdos1160
