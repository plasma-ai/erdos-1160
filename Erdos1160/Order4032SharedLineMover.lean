module

public import Erdos1160.Order4032TransferFixed
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # A nontrivial action on the quotient by a shared ternary line -/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem order4032_line_stabilizer_index {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 4032) (h3 : Nat.card (Sylow 3 G) = 112)
    (P : Sylow 3 G) (L : Subgroup G) (hLP : L ≤ P.toSubgroup)
    (hH : Nat.card (normalizer (L : Set G)) = 72)
    (hfour : Nat.card (Sylow 3 (normalizer (L : Set G))) = 4) :
    ((normalizer (L : Set G)).subgroupOf (normalizer (P : Set G))).index = 2 := by
  let B := normalizer (P : Set G)
  let H := normalizer (L : Set G)
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 448) hG (by decide)).1
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hP
  have hPH : P.toSubgroup ≤ H :=
    (le_centralizer_iff.mp (hLP.trans P.le_centralizer)).trans (centralizer_le_normalizer _)
  let Q := P.subtype hPH
  have hQ := (normalizer (Q : Set H)).card_mul_index
  rw [← Q.card_eq_index_normalizer, hfour, hH] at hQ
  have hBH : Nat.card (B.subgroupOf H) = 18 := by
    rw [show B.subgroupOf H = normalizer (Q : Set H) from subgroupOf_normalizer_eq hPH]
    omega
  have hB := B.card_mul_index
  rw [show B.index = 112 from P.card_eq_index_normalizer.symm.trans h3, hG] at hB
  have h1 := card_map_of_injective (K := B.subgroupOf H) H.subtype_injective
  have h2 := card_map_of_injective (K := H.subgroupOf B) B.subtype_injective
  rw [subgroupOf_map_subtype] at h1 h2
  rw [inf_comm H B] at h2
  have hidx := (H.subgroupOf B).card_mul_index
  rw [← h2, h1, hBH] at hidx
  change (H.subgroupOf B).index = 2
  omega

/-- In the order-72 line normalizer, its Sylow stabilizer acts nontrivially on
the order-three quotient of the marked Sylow by the line. -/
theorem order4032_exists_shared_line_mover {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 3)] (hG : Nat.card G = 4032)
    (h3 : Nat.card (Sylow 3 G) = 112) (P : Sylow 3 G) (L : Subgroup G)
    (hL : Nat.card L = 3) (hLP : L ≤ P.toSubgroup)
    (hH : Nat.card (normalizer (L : Set G)) = 72)
    (hfour : Nat.card (Sylow 3 (normalizer (L : Set G))) = 4) :
    ∃ k ∈ normalizer (P : Set G), k ∈ normalizer (L : Set G) ∧
      ∃ w ∈ P.toSubgroup, k * w * k⁻¹ * w⁻¹ ∉ L := by
  classical
  let B := normalizer (P : Set G)
  let K := (normalizer (L : Set G)).subgroupOf B
  let f : B →* MulAut G := MulAut.conj.comp B.subtype
  have hi : K.index = 2 := order4032_line_stabilizer_index hG h3 P L hLP hH hfour
  let hkn := K.normal_of_index_eq_two hi
  obtain ⟨m, hm, _⟩ := K.index_eq_two_iff_exists_notMem_and.mp hi
  let J := L.map (f m).toMonoidHom
  have hJL : J ≠ L := fun he => hm (mem_normalizer_iff_map_conj_eq.mpr he)
  have hJ : Nat.card J = 3 := (card_map_of_injective (f m).injective).trans hL
  let I := J ⊓ L
  have hI : I = ⊥ := by
    have hd : Nat.card I ∣ 3 := hJ ▸ card_dvd_of_le (show I ≤ J from inf_le_left)
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact I.eq_bot_of_card_eq h
    · exact (hJL ((eq_of_le_of_card_ge (show I ≤ J from inf_le_left) (hJ.trans h.symm).le).symm.trans
        (eq_of_le_of_card_ge (show I ≤ L from inf_le_right) (hL.trans h.symm).le))).elim
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := L) 3 (hL ▸ dvd_rfl)
  let x : G := a
  let y := f m x
  have hx : x ∈ L := a.property
  have hx3 : orderOf x = 3 := (Subgroup.orderOf_coe a).trans ha
  have hx1 : x ≠ 1 := fun h => by rw [h, orderOf_one] at hx3; contradiction
  have hyJ : y ∈ J := ⟨x, hx, rfl⟩
  have hyP : y ∈ P.toSubgroup := (mem_normalizer_iff.mp m.property x).mp (hLP hx)
  by_contra! hno
  have hyfix (k : B) (hk : k ∈ K) : f k y = y := by
    have hc := hkn.conj_mem k hk m⁻¹
    have hmkm : m⁻¹ * k * m ∈ K := by simpa using hc
    have hx' : f (m⁻¹ * k * m) x ∈ L :=
      (mem_normalizer_iff.mp (show ((m⁻¹ * k * m : B) : G) ∈ normalizer (L : Set G) from hmkm) x).mp hx
    have he : f m (f (m⁻¹ * k * m) x) = f k y := by
      change f m (f (m⁻¹ * k * m) x) = f k (f m x)
      rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul]
      simp [mul_assoc]
    have hy' : f k y ∈ J := ⟨_, hx', he⟩
    have hz : f k y * y⁻¹ ∈ I := ⟨J.mul_mem hy' (J.inv_mem hyJ), hno k k.property hk y hyP⟩
    exact mul_inv_eq_one.mp (mem_bot.mp (hI ▸ hz))
  have hxfix (k : B) (hk : k ∈ K) : f k x = x := by
    apply (f m).injective
    have hmk : m * k * m⁻¹ ∈ K := hkn.conj_mem _ hk _
    have hh := hyfix _ hmk
    change f (m * k * m⁻¹) (f m x) = f m x at hh
    rwa [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right,
      map_mul, MulAut.mul_apply] at hh
  have hmy : f m y = x := by
    change f m (f m x) = x
    rw [← MulAut.mul_apply, ← map_mul]
    exact hxfix _ (K.mul_self_mem_of_index_two hi m)
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 448) hG (by decide)).1
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hP
  have hyx : y * x = x * y := (P.le_centralizer (hLP hx)) y hyP
  have hall (k : B) : f k (x * y) = x * y := by
    rw [map_mul]
    by_cases hk : k ∈ K
    · rw [hxfix k hk, hyfix k hk]
    · have hkm : k * m ∈ K := (K.mul_mem_iff_of_index_two hi).mpr (iff_of_false hk hm)
      have hky : f k y = x := by
        change f k (f m x) = x
        rw [← MulAut.mul_apply, ← map_mul]
        exact hxfix _ hkm
      have hkx : f k x = y := by
        rw [← hmy, ← MulAut.mul_apply, ← map_mul]
        exact hyfix _ hkm
      rw [hkx, hky, hyx]
  let z : P := ⟨x * y, P.mul_mem (hLP hx) hyP⟩
  have hz := order4032_eq_one_of_normalizer_fixed hG P z (fun n hn => by
    have h := hall ⟨n, hn⟩
    change n * (x * y) * n⁻¹ = x * y at h
    exact (mul_inv_eq_iff_eq_mul.mp h))
  have hxy : x * y = 1 := congrArg Subtype.val hz
  have hyL : y ∈ L := (inv_eq_of_mul_eq_one_right hxy) ▸ L.inv_mem hx
  have hy1 : y = 1 := mem_bot.mp (hI ▸ (show y ∈ I from ⟨hyJ, hyL⟩))
  exact hx1 ((f m).injective (hy1.trans (map_one (f m)).symm))

end Erdos1160
