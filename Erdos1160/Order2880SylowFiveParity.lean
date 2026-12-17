module

public import Erdos1160.Order1440SylowFive
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1040InvolutionCentralizers
import all Erdos1160.Order1260SimpleDivisors
import Mathlib.GroupTheory.Nilpotent

/-! # Central involutions in the normalizer of a Sylow five subgroup -/

@[expose] public section

open Subgroup MulAction Equiv

namespace Erdos1160

private theorem central_involution_of_five_normalizer {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (P : Sylow 5 G) (hP : Nat.card P = 5)
    (hN : Nat.card (normalizer (P : Set G)) = 40 ∨ Nat.card (normalizer (P : Set G)) = 80) :
    ∃ t : G, orderOf t = 2 ∧ normalizer (P : Set G) ≤ centralizer ({t} : Set G) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := normalizer (P : Set G)
  let T : Sylow 2 N := default
  let : IsCyclic P := isCyclic_of_prime_card hP
  have ha : Nat.card (MulAut P) = 4 := by rw [IsCyclic.card_mulAut, hP]; decide
  let f := P.toSubgroup.normalizerMonoidHom.comp T.toSubgroup.subtype
  have hT : Nat.card T = 8 ∨ Nat.card T = 16 := by
    rcases hN with h | h
    · exact Or.inl (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 5) h (by decide)).1
    · exact Or.inr (sylow_card_index_of_card_eq_prime_pow_mul T (a := 4) (k := 5) h (by decide)).1
  have hk : f.ker ≠ ⊥ := by
    intro hb
    have hle := Nat.card_le_card_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp hb)
    rw [ha] at hle
    rcases hT with h | h <;> omega
  let : Group.IsNilpotent T := T.isPGroup'.isNilpotent
  let D := f.ker ⊓ center T
  have hd : D ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hk
  have h2 : 2 ∣ Nat.card D := (T.isPGroup'.to_subgroup D).card_eq_or_dvd.resolve_left
    (fun h => hd (D.eq_bot_of_card_eq h))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := D) 2 h2
  let u : N := z.val.val
  let t : G := u.val
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe u).trans
    ((Subgroup.orderOf_coe z.val).trans ((Subgroup.orderOf_coe z).trans hz))
  have hker : u ∈ P.toSubgroup.normalizerMonoidHom.ker := z.property.1
  have htC : t ∈ centralizer (P : Set G) := by
    rwa [Subgroup.normalizerMonoidHom_ker] at hker
  let C := centralizer ({u} : Set N)
  have hTC : T.toSubgroup ≤ C := by
    intro a ha'
    exact mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property.2 (⟨a, ha'⟩ : T)))
  have hPC : P.toSubgroup.subgroupOf N ≤ C := by
    intro b hb
    exact mem_centralizer_singleton_iff.mpr (Subtype.ext (htC b.val hb))
  have h5 : 5 ∣ Nat.card C :=
    ((Nat.card_congr (subgroupOfEquivOfLe (show P.toSubgroup ≤ N from le_normalizer)).toEquiv).trans hP)
      ▸ card_dvd_of_le hPC
  have h2C := card_dvd_of_le hTC
  have htop : C = ⊤ := by
    apply C.eq_top_of_card_eq
    apply Nat.dvd_antisymm C.card_subgroup_dvd_card
    rcases hN with h | h
    · have hc := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 5) h (by decide)).1
      rw [h]
      exact Nat.lcm_dvd (hc ▸ h2C) h5
    · have hc := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 4) (k := 5) h (by decide)).1
      rw [h]
      exact Nat.lcm_dvd (hc ▸ h2C) h5
  refine ⟨t, ht, fun a ha' => ?_⟩
  have hmem : (⟨a, ha'⟩ : N) ∈ C := htop.symm ▸ mem_top _
  exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val (mem_centralizer_singleton_iff.mp hmem))

/-- A simple even action on 36 Sylow fives cannot have a central involution in the
point stabilizer. Its 16 fixed points would form one orbit for the involution centralizer. -/
theorem false_of_simple_thirty_six_sylow_fives_of_normalizer {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 5)] (hG : 2 < Nat.card G)
    (hP : ∀ Q : Sylow 5 G, Nat.card Q = 5) (hn : Nat.card (Sylow 5 G) = 36)
    (P : Sylow 5 G) (hN : Nat.card (normalizer (P : Set G)) = 40 ∨
      Nat.card (normalizer (P : Set G)) = 80) : False := by
  classical
  let X := Sylow 5 G
  obtain ⟨t, ht, hNC⟩ := central_involution_of_five_normalizer P (hP P) hN
  let C := centralizer ({t} : Set G)
  let N := normalizer (P : Set G)
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hPC : P.toSubgroup ≤ C := le_normalizer.trans hNC
  have hmod := card_fixedBy_sylow_modEq_one_of_centralizes P (hP P)
    ((sylow_le_involution_centralizer_iff P t).mp hPC)
  let : Fintype X := Fintype.ofFinite _
  let f := MulAction.toPermHom G X
  have hs := sign_eq_one_of_simple_of_two_lt_card hG f t
  have hh := card_fixedPoints_modEq_four_of_sign_eq_one (f t) (by rw [← map_pow, hsq, map_one]) hs
  have hm : Nat.card (fixedBy X t) ≡ Nat.card X [MOD 4] := by
    change Nat.card (Function.fixedPoints (f t)) ≡ Nat.card X [MOD 4]
    simpa only [Nat.card_eq_fintype_card] using hh
  have hlt := order1040_simple_fixedBy_sylow_lt (p := 5) (t := t)
    (fun he => by simp [he] at ht) (by rw [hn]; decide)
  change Nat.card (fixedBy X t) % 5 = 1 % 5 at hmod
  change Nat.card (fixedBy X t) % 4 = Nat.card (Sylow 5 G) % 4 at hm
  change Nat.card (fixedBy X t) < Nat.card (Sylow 5 G) at hlt
  rw [hn] at hlt hm
  have h16 : Nat.card (fixedBy X t) = 16 := by omega
  have hfix : orbit C P = fixedBy X t := by
    ext Q
    constructor
    · rintro ⟨g, rfl⟩
      change t • ((g : G) • P) = (g : G) • P
      have hcomm := (mem_centralizer_singleton_iff.mp g.property).symm
      rw [← mul_smul, hcomm, mul_smul, Sylow.smul_eq_iff_mem_normalizer.mpr
        (centralizer_le_normalizer _ ((sylow_le_involution_centralizer_iff P t).mp hPC))]
    · intro h
      have hQC : Q.toSubgroup ≤ C := by
        apply (sylow_le_involution_centralizer_iff Q t).mpr
        apply (involution_centralizes_or_inverts_prime_subgroup Q.toSubgroup (hP Q) hsq
          (Sylow.smul_eq_iff_mem_normalizer.mp h)).resolve_right
        intro hinv
        have hle := card_fixedBy_sylow_le_of_inverts Q (hP Q) (by decide) hinv
        change Nat.card (fixedBy X t) ≤ 1 + (Nat.card (Sylow 5 G) - 1) / 5 at hle
        rw [hn, h16] at hle
        omega
      obtain ⟨g, hg⟩ := exists_smul_eq C (P.subtype hPC) (Q.subtype hQC)
      rw [Sylow.smul_subtype] at hg
      exact ⟨g, Sylow.subtype_injective hg⟩
  have he : stabilizer C P = N.subgroupOf C := by
    ext g
    exact Sylow.smul_eq_iff_mem_normalizer
  have hidx : N.relIndex C = 16 := by
    change (N.subgroupOf C).index = 16
    rw [← he, index_stabilizer, hfix, ← Nat.card_coe_set_eq, h16]
  have hd := relIndex_dvd_index_of_le hNC
  change N.relIndex C ∣ N.index at hd
  rw [hidx, ← P.card_eq_index_normalizer, hn] at hd
  exact (by decide : ¬ 16 ∣ 36) hd

end Erdos1160
