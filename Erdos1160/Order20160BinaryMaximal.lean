module

public import Erdos1160.Order20160BinaryMarks

/-!
# Maximal intersections of Sylow two-subgroups

The normalizer of a maximal intersection cannot be a two-group.
An odd prime in it must divide the number of nonidentity elements
of the intersection. Above order four only order sixteen survives.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.Order20160

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {G : FiniteGrp.{0}}

local instance maximalTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance maximalThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance maximalFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance maximalSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

theorem product_bound {A B H : Subgroup G} (ha : A ≤ H) (hb : B ≤ H) :
    Nat.card A * Nat.card B ≤ Nat.card H * Nat.card (A ⊓ B : Subgroup G) := by
  have hle : A.relIndex B ≤ A.relIndex H :=
    relIndex_le_of_le_right hb (A.subgroupOf H).index_ne_zero_of_finite
  have he := A.relIndex_mul_card H
  rw [inf_of_le_left ha] at he
  calc
    _ = A.relIndex B * Nat.card A * Nat.card (A ⊓ B : Subgroup G) := by
      rw [mul_comm (A.relIndex B), mul_assoc, relIndex_mul_card]
    _ ≤ A.relIndex H * Nat.card A * Nat.card (A ⊓ B : Subgroup G) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
    _ = _ := by rw [he]

theorem two_normalizer_larger (hG : Nat.card G = 20160) (P : Sylow 2 G)
    {D : Subgroup G} (hd : Nat.card D < 64) (hle : D ≤ P.toSubgroup) :
    Nat.card D < Nat.card (normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) := by
  let K := D.subgroupOf P.toSubgroup
  let N := normalizer (D : Set G)
  have hk : Nat.card K = Nat.card D := Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv
  have hp : K < ⊤ := lt_of_le_of_ne le_top fun he => by
    rw [he, card_top, two_size hG P] at hk
    omega
  let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
  have ht := card_lt_of_lt (Group.normalizerCondition_of_isNilpotent K hp)
  rw [hk, ← subgroupOf_normalizer_eq hle] at ht
  have hn : N.subgroupOf P.toSubgroup = (N ⊓ P.toSubgroup).subgroupOf P.toSubgroup :=
    (inf_subgroupOf_right N P.toSubgroup).symm
  change Nat.card D < Nat.card (N.subgroupOf P.toSubgroup) at ht
  rw [hn, Nat.card_congr (subgroupOfEquivOfLe inf_le_right).toEquiv] at ht
  exact ht

def MaxIntersection (G : FiniteGrp.{0}) (d : ℕ) : Prop :=
  ∀ P Q : Sylow 2 G, P ≠ Q → Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) ≤ d

theorem sylow_unique {d : ℕ} (hmax : MaxIntersection G d)
    {A : Subgroup G} (ha : d < Nat.card A) {P Q : Sylow 2 G}
    (hp : A ≤ P.toSubgroup) (hq : A ≤ Q.toSubgroup) : P = Q := by
  by_contra hne
  exact ha.not_ge ((card_le_of_le (le_inf hp hq)).trans (hmax P Q hne))

private theorem normalizer_not_binary (hG : Nat.card G = 20160)
    (D : Subgroup G) (P Q : Sylow 2 G) (hne : P ≠ Q) (hp : D ≤ P.toSubgroup)
    (hq : D ≤ Q.toSubgroup) (hd : Nat.card D < 64)
    (hmax : MaxIntersection G (Nat.card D)) : ¬ Nat.card (normalizer (D : Set G)) ∣ 64 := by
  intro he
  have hn : IsPGroup 2 (normalizer (D : Set G)) :=
    isPGroup_iff_card_dvd_pow.mpr ⟨6, he⟩
  obtain ⟨R, hr⟩ := hn.exists_le_sylow
  have heq (S : Sylow 2 G) (hs : D ≤ S.toSubgroup) : S = R :=
    sylow_unique hmax (two_normalizer_larger hG S hd hs) inf_le_right (inf_le_left.trans hr)
  exact hne ((heq P hp).trans (heq Q hq).symm)

set_option synthInstance.maxSize 2048 in
private theorem binary_test :
    ∀ n ∈ SeedThirteen.socleFactoredDivisors 20160, n ≤ 360 → ¬ n ∣ 64 → ¬ 112 ∣ n →
      ∀ d ∈ (64 : ℕ).divisors, 4 < d → d < 64 → 2 * d ∣ n →
        (3 ∣ n → d ≡ 1 [MOD 3]) → (5 ∣ n → d ≡ 1 [MOD 5]) → (7 ∣ n → d ≡ 1 [MOD 7]) →
          d = 16 ∧ (3 ∣ n ∨ 5 ∣ n) := by decide +kernel

theorem maximal_large (hG : Nat.card G = 20160) (h : Remaining G)
    (D : Subgroup G) (P Q : Sylow 2 G) (hne : P ≠ Q) (hp : D ≤ P.toSubgroup)
    (hq : D ≤ Q.toSubgroup) (hd : Nat.card D < 64) (hlo : 4 < Nat.card D)
    (hmax : MaxIntersection G (Nat.card D)) : Nat.card D = 16 ∧ IsMulCommutative D := by
  let : IsSimpleGroup G := h.1
  let N := normalizer (D : Set G)
  have hneN : N ≠ ⊤ := by
    intro he
    let : D.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D with he | he
    · rw [he, card_bot] at hlo; omega
    · rw [he, card_top, hG] at hd; omega
  have hb := h.2.1 N hneN
  have hnb := normalizer_not_binary hG D P Q hne hp hq hd hmax
  let A := N ⊓ P.toSubgroup
  have hda : D ≤ A := le_inf D.le_normalizer hp
  have hdiv : Nat.card A ∣ 64 :=
    (card_dvd_of_le (show A ≤ P.toSubgroup from inf_le_right)).trans (two_size hG P).dvd
  have hd' := (card_dvd_of_le hda).trans hdiv
  have ht : ∀ a ∈ (64 : ℕ).divisors, ∀ d ∈ a.divisors, d < a → 2 * d ∣ a := by decide +kernel
  have h2 := ht _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩)
    _ (Nat.mem_divisors.mpr ⟨card_dvd_of_le hda, Nat.card_pos.ne'⟩)
    (two_normalizer_larger hG P hd hp)
  obtain ⟨h16, ho⟩ := binary_test _
    (SeedThirteen.socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
      ⟨hG ▸ N.card_subgroup_dvd_card, by decide⟩) hb hnb (not_112_dvd hG h N hb)
    _ (Nat.mem_divisors.mpr ⟨hd', by decide⟩) hlo hd
    (h2.trans (card_dvd_of_le (show A ≤ N from inf_le_left)))
    (odd_mod hG h D hd' (by decide : ¬ 3 ∣ 64))
    (odd_mod hG h D hd' (by decide : ¬ 5 ∣ 64))
    (odd_mod hG h D hd' (by decide : ¬ 7 ∣ 64))
  exact ⟨h16, abelian_of_sixteen hG h D h16 ho⟩

end Erdos1160.Order20160
