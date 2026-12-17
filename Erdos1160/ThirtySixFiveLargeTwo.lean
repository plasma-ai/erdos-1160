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

theorem false_of_thirty_six_sylow_fives_of_large_two_part {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 5)] [Fact (Nat.Prime 2)] (hG : 2 < Nat.card G)
    (hP : ∀ Q : Sylow 5 G, Nat.card Q = 5) (hn : Nat.card (Sylow 5 G) = 36)
    (P : Sylow 5 G) (T : Sylow 2 (normalizer (P : Set G))) (hT : 4 < Nat.card T)
    (hdiv : ¬ 16 * Nat.card T ∣ Nat.card G) : False := by
  classical
  let N := normalizer (P : Set G)
  let : IsCyclic P := isCyclic_of_prime_card (hP P)
  have ha : Nat.card (MulAut P) = 4 := by rw [IsCyclic.card_mulAut, hP P]; decide
  let f := P.toSubgroup.normalizerMonoidHom.comp T.toSubgroup.subtype
  have hk : f.ker ≠ ⊥ := by
    intro hb
    have hle := Nat.card_le_card_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp hb)
    rw [ha] at hle
    omega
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
  let C := centralizer ({t} : Set G)
  have hPC : P.toSubgroup ≤ C := (sylow_le_involution_centralizer_iff P t).mpr htC
  let X := Sylow 5 G
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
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
  let S := stabilizer C P
  let j (a : T) : S :=
    ⟨⟨a.val.val, mem_centralizer_singleton_iff.mpr
      (congrArg (fun k : T => k.val.val) (Subgroup.mem_center_iff.mp z.property.2 a))⟩,
      Sylow.smul_eq_iff_mem_normalizer.mpr a.val.property⟩
  let i : T →* S := { toFun := j, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hi : Function.Injective i := fun _ _ he => Subtype.ext (Subtype.ext
    (congrArg (fun k : S => k.val.val) he))
  have hd : Nat.card T ∣ Nat.card S := Subgroup.card_dvd_of_injective i hi
  have he : S.index = 16 := by
    rw [show S = stabilizer C P from rfl, index_stabilizer, hfix, ← Nat.card_coe_set_eq, h16]
  apply hdiv
  apply dvd_trans _ C.card_subgroup_dvd_card
  rw [← S.card_mul_index, he, mul_comm (Nat.card S)]
  exact Nat.mul_dvd_mul_left _ hd

theorem false_of_simple_order4320_thirty_six_fives {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 4320) (hn : Nat.card (Sylow 5 G) = 36) : False := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 5 G := default
  let T : Sylow 2 (normalizer (P : Set G)) := default
  have hN := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hn, hG] at hN
  have hN' : Nat.card (normalizer (P : Set G)) = 2 ^ 3 * 15 := by omega
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T hN' (by decide)).1
  refine false_of_thirty_six_sylow_fives_of_large_two_part (by rw [hG]; decide) ?_ hn P T ?_ ?_
  · intro Q
    exact (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 864) hG (by decide)).1
  · rw [hT]
    decide
  · rw [hT, hG]
    decide

theorem false_of_simple_order5760_thirty_six_fives {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 5760) (hn : Nat.card (Sylow 5 G) = 36) : False := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 5 G := default
  let T : Sylow 2 (normalizer (P : Set G)) := default
  have hN := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hn, hG] at hN
  have hN' : Nat.card (normalizer (P : Set G)) = 2 ^ 5 * 5 := by omega
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T hN' (by decide)).1
  refine false_of_thirty_six_sylow_fives_of_large_two_part (by rw [hG]; decide) ?_ hn P T ?_ ?_
  · intro Q
    exact (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 1152) hG (by decide)).1
  · rw [hT]
    decide
  · rw [hT, hG]
    decide

end Erdos1160
