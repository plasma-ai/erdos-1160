module

public import Erdos1160.SylowFixedCentralizer

/-! # An order-five subgroup rules out the 64-Sylow branch at large index -/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.Order25920

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem small_index_of_sylow64 (hG : Nat.card G = 25920) (hE : Nat.card (Sylow 3 G) = 64) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≤ 40 := by
  by_contra! large
  let P : Sylow 3 G := default
  let N := normalizer (P : Set G)
  have hn := N.card_mul_index
  change Nat.card N * (normalizer (P : Set G)).index = Nat.card G at hn
  rw [← P.card_eq_index_normalizer,hE,hG] at hn
  have hn' : Nat.card N = 405 := by omega
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := N) 5 (by rw [hn']; decide)
  let D := zpowers (a : G)
  have hD : Nat.card D = 5 := (Nat.card_zpowers _).trans ((orderOf_coe a).trans ha)
  let A : Sylow 5 G := Sylow.ofCard D (by rw [hD,hG]; decide +kernel)
  have hA : A.toSubgroup ≤ N := zpowers_le.mpr a.property
  have size (S : Sylow 3 G) : Nat.card S = 81 := by rw [S.card_eq_multiplicity,hG]; decide +kernel
  have cert : ∀ n ∈ (81 : ℕ).divisors, n ≡ 1 [MOD 5] → n = 1 ∨ n = 81 := by decide +kernel
  have choice (K : Subgroup G) (hle : K ≤ P.toSubgroup) (hm : Nat.card K ≡ 1 [MOD 5]) :
      Nat.card K = 1 ∨ Nat.card K = 81 := by
    have dvd := card_dvd_of_le hle
    rw [size P] at dvd
    exact cert _ (Nat.mem_divisors.mpr ⟨dvd,by decide⟩) hm
  let C := centralizer (A : Set G)
  let F := P.toSubgroup ⊓ C
  have modF := card_modEq_card_centralizer_inf A.toSubgroup P.toSubgroup A.isPGroup' hA
  have modF' : Nat.card F ≡ 1 [MOD 5] := by rw [size] at modF; exact modF.symm
  have botF : F = ⊥ := by
    rcases choice F inf_le_left modF' with h | h
    · exact eq_bot_of_card_eq F h
    · have eq := eq_of_le_of_card_ge (show F ≤ P.toSubgroup from inf_le_left) ((size P).trans h.symm).le
      exact (no_sylow_five_centralizes hG large P A (eq ▸ (show F ≤ C from inf_le_right))).elim
  have modX := A.isPGroup'.card_modEq_card_fixedPoints (Sylow 3 G)
  rw [hE] at modX
  change 64 % 5 = Nat.card (fixedPoints A (Sylow 3 G)) % 5 at modX
  obtain ⟨Q,hQ,ne⟩ := Set.exists_ne_of_one_lt_ncard
    (show 1 < (fixedPoints A (Sylow 3 G)).ncard from (by change 1 < Nat.card _; omega)) P
  have hAQ := A.toSubgroup.sylow_mem_fixedPoints_iff.mp hQ
  let R := P.toSubgroup ⊓ Q.toSubgroup
  have hnR : A.toSubgroup ≤ normalizer (R : Set G) :=
    (le_inf hA hAQ).trans inf_normalizer_le_normalizer_inf
  have modR := card_modEq_card_centralizer_inf A.toSubgroup R A.isPGroup' hnR
  have botR : R ⊓ C = ⊥ := le_bot_iff.mp (le_trans
    (inf_le_inf_right C (show R ≤ P.toSubgroup from inf_le_left)) botF.le)
  change Nat.card R ≡ Nat.card (R ⊓ C : Subgroup G) [MOD 5] at modR
  rw [botR,card_bot] at modR
  have cardR : Nat.card R = 1 := by
    apply (choice R inf_le_left modR).resolve_right
    intro h
    have hP := eq_of_le_of_card_ge (show R ≤ P.toSubgroup from inf_le_left) ((size P).trans h.symm).le
    have hQ := eq_of_le_of_card_ge (show R ≤ Q.toSubgroup from inf_le_right) ((size Q).trans h.symm).le
    exact ne (Sylow.ext (hQ.symm.trans hP))
  have hs : Nat.card (stabilizer P Q) = 1 := (card_sylow_intersection P Q).symm.trans cardR
  have product := Nat.card_congr (orbitProdStabilizerEquivGroup P Q)
  rw [Nat.card_prod,hs,Nat.mul_one,size] at product
  have bound := Nat.card_le_card_of_injective (α := orbit P Q) Subtype.val Subtype.val_injective
  rw [product,hE] at bound
  omega

end Erdos1160.Order25920
