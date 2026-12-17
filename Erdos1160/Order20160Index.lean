module

public import Erdos1160.Order20160FiveLine
public import Erdos1160.Order20160Real

import all Erdos1160.Order7200LineFlags

/-!
# A transitive action on 56 points

If the line normalizer had order 180, the four conjugate lines in a
Sylow subgroup would account for all its nonidentity elements. Inversion
in the Sylow normalizer would contradict centralization of the line.
At order 360 only two lines belong to this orbit.
-/

@[expose] public section

open Subgroup MulAction Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.Order20160

attribute [local instance] subgroupConj
local instance indexThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

set_option maxHeartbeats 3200000

private theorem no_inversion {G : Type} [Group G] (L : Subgroup G)
    (hc : normalizer (L : Set G) ≤ centralizer (L : Set G))
    (x g : G) (hi : g * x * g⁻¹ = x⁻¹) (ho : zpowers x ∈ orbit G L) : x ^ 2 = 1 := by
  obtain ⟨a, ha⟩ := ho
  let f := (MulAut.conj a).toMonoidHom
  change L.map f = zpowers x at ha
  have hle : normalizer (zpowers x : Set G) ≤ centralizer (zpowers x : Set G) := by
    rw [← ha, ← map_normalizer_eq_of_bijective L (f := f) (MulAut.conj a).bijective]
    exact (map_mono hc).trans (map_centralizer_le_centralizer_image _ _)
  have hg : g ∈ normalizer (zpowers x : Set G) := by
    apply mem_normalizer_iff_map_conj_eq.mpr
    rw [MonoidHom.map_zpowers]
    change zpowers (g * x * g⁻¹) = zpowers x
    rw [hi, zpowers_inv]
  have hcomm : x * g = g * x := mem_centralizer_iff.mp (hle hg) x (mem_zpowers x)
  rw [← hcomm, mul_inv_cancel_right] at hi
  rw [sq, ← inv_mul_cancel x]
  exact congrArg (· * x) hi

theorem index_and_lines (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) (hr : Nat.card (Sylow 5 G) = 336) :
    (∃ H : Subgroup G, H.index = 56) ∧
    ∃ (L : Subgroup G) (z : G), Nat.card L = 3 ∧ orderOf z = 3 ∧ zpowers z ∉ orbit G L := by
  obtain ⟨L, P, hl, hlp, hn⟩ := five_line G hG h hr
  let N := normalizer (L : Set G)
  have hd : Nat.card (Lines L) = N.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N))
    rw [card_lines_mul_normalizer, Nat.mul_comm N.index, N.card_mul_index]
  have hp (S : Sylow 3 G) :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 2240) hG (by decide)).1
  obtain ⟨k, hk, he, h4, h2⟩ := line_orbit hp hl P hlp hd (r := Nat.card (Sylow 3 N)) rfl
  rw [three_exact G hG h] at he
  have hm := card_sylow_modEq_one 3 N
  change Nat.card (Sylow 3 N) % 3 = 1 at hm
  have hsize := N.card_mul_index
  rw [hG] at hsize
  rcases hn with hn | ⟨hn, hc⟩
  · rw [hn] at hsize
    have hi : N.index = 56 := by omega
    rw [hi] at he
    obtain ⟨z, hz, hne⟩ := h2 (by omega)
    exact ⟨⟨N, hi⟩, L, z, hl, hz, hne⟩
  rw [hn] at hsize
  rw [show N.index = 112 by omega] at he
  obtain ⟨x, hx, hx', g, hi⟩ := exists_inverted G hG h P
  have hx2 := no_inversion L hc x g hi (h4 (by omega) x hx hx')
  have hx9 := P.toSubgroup.orderOf_dvd_natCard hx
  rw [hp P] at hx9
  exact (hx' (orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 2 (3 ^ 2))
      (orderOf_dvd_of_pow_eq_one hx2) hx9))).elim

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.index_and_lines' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.index_and_lines
