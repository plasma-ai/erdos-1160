module

public import Erdos1160.SeedFourteenSharedLineRows
import Erdos1160.CrossSylowNormalizerAction
import Erdos1160.SimpleAbelianSylowTransfer

/-!
# A shared subgroup of order seven at order 28224

Counting incidences between Sylow seven-subgroups and conjugates of
one of their intersections leaves 288 Sylow subgroups. Every involution
in the normalizer of a Sylow seven-subgroup acts by inversion.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.Order28224

local instance sevenPrime : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem line_test :
    ∀ r ∈ (576 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 7] → (r ≤ 32 → 28224 ∣ r.factorial) →
      ∀ d ∈ (576 : ℕ).divisors, 1 < d → (d ≤ 32 → 28224 ∣ d.factorial) →
        ∀ b ∈ (576 / d).divisors, 1 < b → b ≡ 1 [MOD 7] →
          let k := d * b / r
          d % 7 ≤ k → k * (b * (k - 1) + 1 - k) ≤ d → d * b = r * k → r = 288 := by
  decide +kernel

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem seven_card (hG : Nat.card G = 28224) (hns : ¬ Group.IsSolvable G) :
    Nat.card (Sylow 7 G) = 288 := by
  let P : Sylow 7 G := default
  have hi := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 576) hG (by decide)).2
  obtain ⟨hr, hpos, hmod, hf⟩ := cross_sylow_count P (by rw [hG]; decide) hns hi
  rw [hG] at hf
  obtain ⟨H, hne, hd, hf', b, hb, hb', hmb, k, _, hk, hbound, he⟩ :=
    SeedFourteen.exists_shared_line_normalizer Nat.prime_seven hG (m := 576) rfl
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h := line_test _ hr hpos hmod (fun _ => hf) H.index
    (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (H.one_lt_index_of_ne_top hne)
    (fun _ => hf') b hb hb' hmb
  have hd' : H.index * b / Nat.card (Sylow 7 G) = k := by
    rw [he, Nat.mul_div_cancel_left _ Nat.card_pos]
  dsimp only at h
  rw [hd'] at h
  exact h hk hbound he

private theorem local_count :
    ∀ d ∈ (28224 : ℕ).divisors, 13 < d → 98 ∣ 28224 / d → 1 < 28224 / d / 98 →
      28224 / d / 98 ≡ 1 [MOD 7] → 28224 / d = 784 := by decide +kernel

theorem shared_normalizer (hG : Nat.card G = 28224) (hns : ¬ Group.IsSolvable G) :
    ∃ (R : Subgroup G) (P : Sylow 7 G) (t : G),
      let H := normalizer (R : Set G)
      Nat.card R = 7 ∧ Nat.card H = 784 ∧ Nat.card P = 49 ∧ R ≤ P.toSubgroup ∧
        normalizer (P : Set G) ≤ H ∧ Nat.card (normalizer (P : Set G)) = 98 ∧
        t ∈ normalizer (P : Set G) ∧ ∀ x ∈ P, t * x * t⁻¹ = x⁻¹ := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc := seven_card hG hns
  have size (P : Sylow 7 G) : Nat.card P = 49 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 576) hG (by decide)).1
  obtain ⟨P, Q, hne, hr⟩ := exists_shared_sylow_subgroup_of_count (v := 7) size (by decide)
    (by rw [hc]; decide) (by decide +kernel)
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  let M := normalizer (P : Set G)
  have hle (S : Sylow 7 G) (h : R ≤ S.toSubgroup) : S.toSubgroup ≤ H := by
    let : IsMulCommutative S := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 7) (size S)
    exact (le_centralizer_iff.mp (h.trans S.le_centralizer)).trans (centralizer_le_normalizer _)
  have hP := hle P inf_le_left
  have hQ := hle Q inf_le_right
  have hM : Nat.card M = 98 := by
    have h := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    dsimp only [M]
    omega
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 7) (size P)
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := M) 2 (by rw [hM]; decide)
  let t := u.val
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe u).trans hu
  have htP : t ∉ P := by
    intro hm
    have h := P.toSubgroup.orderOf_dvd_natCard hm
    rw [size, ht] at h
    exact (by decide : ¬ 2 ∣ 49) h
  have hproper : P.toSubgroup ≠ ⊤ := by
    intro h
    have h' := size P
    rw [h, card_top, hG] at h'
    contradiction
  have htt : t * t = 1 := by rw [← pow_two, ← ht, pow_orderOf_eq_one]
  have hinv (x : G) (hx : x ∈ P) : t * x * t⁻¹ = x⁻¹ :=
    sylow_abelian_normalizer_involution_inverts P hproper (by rw [size]; exact hM)
      u.property htP htt hx
  have htH : t ∈ H := by
    apply mem_normalizer_iff.mpr
    intro x
    constructor
    · intro hx
      rw [hinv x hx.1]
      exact R.inv_mem hx
    · intro hx
      have he : t * (t * x * t⁻¹) * t⁻¹ = x := by
        rw [← mul_assoc t (t * x), ← mul_assoc t t, htt, one_mul, mul_assoc,
          ← mul_inv_rev, htt, inv_one, mul_one]
      have hh := hinv _ hx.1
      rw [he] at hh
      exact hh.symm ▸ R.inv_mem hx
  have hm : M ≤ H := by
    have hp : P.toSubgroup < M ⊓ H :=
      lt_of_le_of_ne (le_inf P.le_normalizer hP) (fun h =>
        htP (show t ∈ P.toSubgroup by rw [h]; exact ⟨u.property, htH⟩))
    have hd := card_dvd_of_le (show M ⊓ H ≤ M from inf_le_left)
    have hlt := card_lt_of_lt hp
    rw [hM] at hd
    rw [size] at hlt
    have hcheck : ∀ d ∈ (98 : ℕ).divisors, 49 < d → d = 98 := by decide +kernel
    have he := hcheck _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hlt
    exact inf_eq_left.mp (eq_of_le_of_card_ge inf_le_left (by rw [he, hM]))
  have hn : H ≠ ⊤ := by
    intro h
    let : R.Normal := normalizer_eq_top_iff.mp h
    change Nat.card R = 7 at hr
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with e | e
    · rw [e, card_bot] at hr; contradiction
    · rw [e, card_top, hG] at hr; contradiction
  have hi : 13 < H.index := by
    obtain ⟨f, hf⟩ := exists_embedding_of_simple_subgroup_index H hn rfl
    have hd := card_dvd_of_injective f hf
    rw [Nat.card_perm, Nat.card_fin, hG] at hd
    exact lt_of_not_ge fun h => (by decide +kernel : ¬ 28224 ∣ Nat.factorial 13)
      (hd.trans (Nat.factorial_dvd_factorial h))
  let A := P.subtype hP
  have hA : Nat.card (normalizer (A : Set H)) = 98 := by
    rw [show normalizer (A : Set H) = M.subgroupOf H from (subgroupOf_normalizer_eq hP).symm]
    exact (Nat.card_congr (subgroupOfEquivOfLe hm).toEquiv).trans hM
  have hdiv : 28224 / H.index = Nat.card H := by
    rw [← hG, ← H.card_mul_index, Nat.mul_div_cancel _ (by omega)]
  have hiA : Nat.card H / 98 = Nat.card (Sylow 7 H) := by
    rw [← hA, ← (normalizer (A : Set H)).card_mul_index,
      Nat.mul_div_cancel_left _ Nat.card_pos, A.card_eq_index_normalizer]
  let : Nontrivial (Sylow 7 H) :=
    ⟨⟨A, Q.subtype hQ, fun h => hne (Sylow.subtype_injective h)⟩⟩
  refine ⟨R, P, t, hr, ?_, size P, inf_le_left, hm, hM, u.property, hinv⟩
  have htest := local_count _ (Nat.mem_divisors.mpr
    ⟨hG ▸ H.index_dvd_card, by decide⟩) hi
  rw [hdiv, hiA] at htest
  exact htest (hM ▸ card_dvd_of_le hm) Finite.one_lt_card (card_sylow_modEq_one 7 H)

end Erdos1160.Order28224
