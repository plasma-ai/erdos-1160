module

public import Erdos1160.FortyTwoOrbitProfiles
import Erdos1160.SylowCore

@[expose] public section

open Subgroup MulAction Equiv Finset

namespace Erdos1160

theorem exists_fortyTwoOrbitModel (A : FiniteGrp.{0}) (ha : Nat.card A = 42)
    (h3 : Nat.card (Sylow 3 A) = 7) (X : Type) [Finite X] [MulAction A X]
    {n : ℕ} (hX : Nat.card X = 7 * n) (hn : n ≤ 8)
    (hx : ∀ x : X, ¬ 7 ∣ Nat.card (stabilizer A x)) :
    ∃ l ∈ fortyTwoWords A, ∃ e : OrbitProfileSpace (fortyTwoStabilizer A) l ≃ X,
      ∀ (g : A) (i : Fin l.length) (q : A ⧸ fortyTwoStabilizer A (l.get i)),
        e ⟨i,g • q⟩ = g • e ⟨i,q⟩ := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fintype (Sylow 2 A) := Fintype.ofFinite _
  let : Fintype (Sylow 3 A) := Fintype.ofFinite _
  have hw : ∀ i, 0 < fortyTwoWeight A i := by rintro (r | r | r | r) <;> simp [fortyTwoWeight]
  have hc (x : X) : ∃ y ∈ orbit A x, ∃ i, fortyTwoStabilizer A i = stabilizer A y ∧
      (fortyTwoStabilizer A i).index = 7 * fortyTwoWeight A i := by
    let K := stabilizer A x
    have hd := K.card_subgroup_dvd_card
    rw [ha] at hd
    have ht : ∀ d ∈ (42 : ℕ).divisors, ¬ 7 ∣ d → d = 6 ∨ d = 3 ∨ d = 2 ∨ d = 1 := by decide
    obtain h | h | h | h := ht _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) (hx x)
    · let T : Sylow 3 K := default
      have hh := sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 2) h (by decide)
      have hdt := T.card_dvd_index
      rw [hh.2] at hdt
      have test : ∀ d ∈ (2 : ℕ).divisors, d ≡ 1 [MOD 3] → d = 1 := by decide
      have h1 := test _ (Nat.mem_divisors.mpr ⟨hdt,by decide⟩) (card_sylow_modEq_one _ _)
      let : Subsingleton (Sylow 3 K) := Finite.card_le_one_iff_subsingleton.mp h1.le
      let : T.toSubgroup.Normal := T.normal_of_subsingleton
      let D := T.toSubgroup.map K.subtype
      have hD : Nat.card D = 3 := (card_map_of_injective K.subtype_injective).trans hh.1
      let R := (IsPGroup.of_card (p := 3) (n := 1) hD).toSylow (show ¬ 3 ∣ D.index by rw [index_eq_card_div,ha,hD]; decide)
      have hle : K ≤ normalizer (R : Set A) := by
        apply (normal_subgroupOf_iff_le_normalizer (map_subtype_le T.toSubgroup)).mp
        change ((T.toSubgroup.map K.subtype).comap K.subtype).Normal
        rw [comap_map_eq_self_of_injective K.subtype_injective]
        infer_instance
      have hm := (normalizer (R : Set A)).card_mul_index
      rw [← R.card_eq_index_normalizer,h3,ha] at hm
      have he : K = normalizer (R : Set A) := eq_of_le_of_card_ge hle (by omega)
      exact ⟨x,mem_orbit_self x,Sum.inl R,he.symm,by change (normalizer (R : Set A)).index = 7; rw [← R.card_eq_index_normalizer,h3]⟩
    · let R := (IsPGroup.of_card (p := 3) (n := 1) h).toSylow (show ¬ 3 ∣ K.index by rw [index_eq_card_div,ha,h]; decide)
      exact ⟨x,mem_orbit_self x,Sum.inr (Sum.inl R),rfl,by change K.index = 14; rw [index_eq_card_div,ha,h]⟩
    · let T := (IsPGroup.of_card (p := 2) (n := 1) h).toSylow (show ¬ 2 ∣ K.index by rw [index_eq_card_div,ha,h]; decide)
      exact ⟨x,mem_orbit_self x,Sum.inr (Sum.inr (Sum.inl T)),rfl,by change K.index = 21; rw [index_eq_card_div,ha,h]⟩
    · exact ⟨x,mem_orbit_self x,Sum.inr (Sum.inr (Sum.inr ())), (K.eq_bot_of_card_eq h).symm,
        by change (⊥ : Subgroup A).index = 42; rw [index_bot,ha]⟩
  obtain ⟨l,hl,e,he⟩ := exists_orbitProfileModel (fortyTwoStabilizer A) (fortyTwoWeight A) (by decide : 0 < 7) hw hX hc
  exact ⟨l,mem_biUnion.mpr ⟨n,mem_range.mpr (by omega),hl⟩,e,he⟩

end Erdos1160
