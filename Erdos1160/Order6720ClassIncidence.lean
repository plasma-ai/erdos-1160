module

public import Erdos1160.ConjugacyActionIncidence
public import Erdos1160.Order1040InvolutionIncidence
import all Erdos1160.Order1040InvolutionIncidence
import Mathlib.GroupTheory.Sylow

@[expose] public section

open Equiv Subgroup MulAction
open scoped Pointwise

namespace Erdos1160.Order6720

variable {G : Type*} [Group G]

private theorem centralizes_sylow_iff (t : G) (P : Sylow 7 G) :
    t ∈ centralizer (P : Set G) ↔ (P : Subgroup G) ≤ centralizer ({t} : Set G) := by
  rw [mem_centralizer_iff]
  constructor
  · intro h z hz
    exact mem_centralizer_singleton_iff.mpr (h z hz)
  · intro h z hz
    exact mem_centralizer_singleton_iff.mp (h hz)

variable [Finite G] [Fact (Nat.Prime 7)]

private theorem centralizing_sylow_card (hG : Nat.card G = 6720) (t : G)
    (hpos : 0 < Nat.card {P : Sylow 7 G // t ∈ centralizer (P : Set G)}) :
    Nat.card {P : Sylow 7 G // t ∈ centralizer (P : Set G)} =
      Nat.card (Sylow 7 (centralizer ({t} : Set G))) := by
  classical
  let C := centralizer ({t} : Set G)
  let X := {P : Sylow 7 G // t ∈ centralizer (P : Set G)}
  let f (P : X) : Sylow 7 C := P.val.subtype ((centralizes_sylow_iff t P.val).mp P.property)
  have hP (P : Sylow 7 G) : Nat.card P = 7 := by
    rw [P.card_eq_multiplicity, hG]
    decide +kernel
  obtain ⟨P⟩ := (Nat.card_pos_iff.mp hpos).1
  have hfP : Nat.card (f P) = 7 :=
    (Nat.card_congr (subgroupOfEquivOfLe
      ((centralizes_sylow_iff t P.val).mp P.property)).toEquiv).trans (hP P.val)
  have hQ (Q : Sylow 7 C) : Nat.card Q = 7 := by
    rw [Q.card_eq_multiplicity, ← (f P).card_eq_multiplicity]
    exact hfP
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro L R h
    exact Subtype.ext (Sylow.subtype_injective h)
  · intro Q
    let K := (Q : Subgroup C).map C.subtype
    have hK : Nat.card K = 7 := (card_map_of_injective C.subtype_injective).trans (hQ Q)
    let P' : Sylow 7 G := Sylow.ofCard K (by rw [hK, hG]; decide +kernel)
    have hP' : (P' : Subgroup G) ≤ C := map_subtype_le _
    refine ⟨⟨P', (centralizes_sylow_iff t P').mpr hP'⟩, Sylow.ext ?_⟩
    change K.comap C.subtype = (Q : Subgroup C)
    exact comap_map_eq_self_of_injective C.subtype_injective _


theorem local_class_of_seven_dvd (hG : Nat.card G = 6720) (P : Sylow 7 G) (t : G)
    (hd : 7 ∣ Nat.card (centralizer ({t} : Set G))) :
    ∃ x : G, IsConj t x ∧ x ∈ centralizer (P : Set G) := by
  classical
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({t} : Set G)) 7 hd
  let Q : Sylow 7 G := Sylow.ofCard (zpowers (z : G)) (by
    rw [Nat.card_zpowers, orderOf_coe, hz, hG]; decide +kernel)
  have hQt : t ∈ centralizer (Q : Set G) := (centralizes_sylow_iff t Q).mpr (zpowers_le.mpr z.property)
  obtain ⟨g, hg⟩ := exists_smul_eq G Q P
  refine ⟨MulAut.conj g t, isConj_iff.mpr ⟨g, rfl⟩, ?_⟩
  exact hg ▸ (order1040_centralizer_move g t Q).mp hQt

theorem local_involution_centralizer_cases (hG : Nat.card G = 6720) (P : Sylow 7 G)
    (hN : Nat.card (normalizer (P : Set G)) = 56) (t : G)
    (hfive : ¬ 5 ∣ Nat.card (centralizer ({t} : Set G)))
    (hsmall : ∀ H : Subgroup G, H ≠ ⊤ → 15 < H.index)
    (k : ℕ) (hk : k = Nat.card {a : G // IsConj t a ∧ a ∈ centralizer (P : Set G)})
    (hkpos : 0 < k) (hkle : k ≤ 3) :
    (k = 1 ∧ Nat.card (centralizer ({t} : Set G)) = 56) ∨
    (k = 2 ∧ (Nat.card (centralizer ({t} : Set G)) = 28 ∨
      Nat.card (centralizer ({t} : Set G)) = 224)) := by
  let C := centralizer ({t} : Set G)
  have h := card_conjugate_relation_mul_card_centralizer
    (fun (a : G) (S : Sylow 7 G) => a ∈ centralizer (S : Set G)) order1040_centralizer_move t P
  rw [← hk, P.stabilizer_eq_normalizer, hN] at h
  have hpos : 0 < Nat.card {S : Sylow 7 G // t ∈ centralizer (S : Set G)} := by
    have hpositive := Nat.mul_pos hkpos (Nat.card_pos (α := centralizer ({t} : Set G)))
    rw [h] at hpositive
    omega
  rw [centralizing_sylow_card hG t hpos] at h
  have hC : Nat.card C ∣ 6720 := hG ▸ C.card_subgroup_dvd_card
  have hproper : C ≠ ⊤ := by
    intro ht
    change ¬ 5 ∣ Nat.card C at hfive
    rw [ht, card_top, hG] at hfive
    exact hfive (by decide)
  have hind := hsmall C hproper
  have hprod := C.card_mul_index.trans hG
  have hlt : Nat.card C < 448 := by
    by_contra! hn
    have hb := Nat.mul_le_mul hn (show 16 ≤ C.index by omega)
    omega
  have hquot : k * Nat.card C / 56 = Nat.card (Sylow 7 C) := by
    change k * Nat.card C = Nat.card (Sylow 7 C) * 56 at h
    rw [h, Nat.mul_div_cancel _ (by decide : 0 < 56)]
  have hmod : k * Nat.card C / 56 ≡ 1 [MOD 7] := hquot ▸ card_sylow_modEq_one 7 C
  have hd : 56 ∣ k * Nat.card C := ⟨_, h.trans (Nat.mul_comm _ _)⟩
  have tab : ∀ c ∈ (6720 : ℕ).divisors, c < 448 → ¬ 5 ∣ c →
      ∀ j ∈ [1,2,3], 56 ∣ j*c → j*c/56 ≡ 1 [MOD 7] →
        (j = 1 ∧ c = 56) ∨ (j = 2 ∧ (c = 28 ∨ c = 224)) := by decide +kernel
  exact tab _ (Nat.mem_divisors.mpr ⟨hC, by decide⟩) hlt hfive k
    (by simp; omega) hd hmod

end Erdos1160.Order6720
