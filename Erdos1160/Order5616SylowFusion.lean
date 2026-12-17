module

public import Erdos1160.Order5616NineTransport

/-! # Fusion in a Sylow subgroup of order 27 -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order5616

local instance order5616FusionPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem fix_into_common_sylow {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5616) (hno : ¬ SmallIndex G) (x : G) (hx9 : orderOf x ∣ 9)
    (P S : Sylow 3 G) (hx : x ∈ P) (C : Subgroup G) (hC : C = centralizer ({x} : Set G))
    (T : Sylow 3 C) (hTS : T.toSubgroup.map C.subtype ≤ S) :
    ∃ c ∈ C, c • P = S := by
  classical
  have hP : Nat.card P = 27 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 208) hG (by decide)).1
  obtain ⟨A, hA, hXA, hAP⟩ := Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_three
    (n := 2) (by rw [Nat.card_zpowers]; exact hx9) (by rw [hP]; decide) (zpowers_le.mpr hx)
  have hxA : x ∈ A := hXA (mem_zpowers _)
  let : IsMulCommutative A := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hA
  have hAC : A ≤ C := by
    rw [hC]
    intro a ha
    apply mem_centralizer_singleton_iff.mpr
    exact congrArg Subtype.val (IsMulCommutative.is_comm.comm (⟨a, ha⟩ : A) ⟨x, hxA⟩)
  let B := A.subgroupOf C
  have hB : Nat.card B = 3 ^ 2 := (Nat.card_congr (subgroupOfEquivOfLe hAC).toEquiv).trans hA
  obtain ⟨U, hU⟩ := (IsPGroup.of_card hB).exists_le_sylow
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq C U T
  let f := (MulAut.conj (a : G)).toMonoidHom
  let R := A.map f
  have hR : Nat.card R = 9 := (Subgroup.card_map_of_injective (MulAut.conj (a : G)).injective).trans hA
  have hRP : R ≤ ((a : G) • P).toSubgroup := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hAP hy, rfl⟩
  have hRS : R ≤ S.toSubgroup := by
    rintro _ ⟨y, hy, rfl⟩
    let y' : C := ⟨y, hAC hy⟩
    have hmem : MulAut.conj a y' ∈ T := ha ▸ (show MulAut.conj a y' ∈ a • U from ⟨y', hU hy, rfl⟩)
    exact hTS ⟨_, hmem, rfl⟩
  have hac : (a : G) * x = x * a := mem_centralizer_singleton_iff.mp (hC ▸ a.property)
  have hxR : x ∈ R := ⟨x, hxA, by change (a : G) * x * (a : G)⁻¹ = x; rw [hac]; group⟩
  obtain ⟨b, hb, he⟩ := transport_across_nine hG hno R hR _ S hRP hRS
  have hbC : b ∈ C := hC ▸ mem_centralizer_singleton_iff.mpr ((mem_centralizer_iff.mp hb x hxR).symm)
  exact ⟨b * a, C.mul_mem hbC a.property, by rwa [mul_smul]⟩

theorem centralizer_transitive {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5616) (hno : ¬ SmallIndex G) (x : G)
    (P Q : Sylow 3 G) (hp : x ∈ P) (hq : x ∈ Q) :
    ∃ c ∈ centralizer ({x} : Set G), c • P = Q := by
  classical
  have hpc (U : Sylow 3 G) : Nat.card U = 27 :=
    (sylow_card_index_of_card_eq_prime_pow_mul U (a := 3) (k := 208) hG (by decide)).1
  have hd : orderOf x ∣ 27 := (Nat.card_zpowers x).symm ▸ (hpc P ▸ Subgroup.card_dvd_of_le (zpowers_le.mpr hp))
  by_cases he : orderOf x = 27
  · have eqs (U : Sylow 3 G) (hu : x ∈ U) : zpowers x = U.toSubgroup :=
      eq_of_le_of_card_ge (zpowers_le.mpr hu) (by rw [Nat.card_zpowers, he, hpc])
    exact ⟨1, one_mem _, (one_smul _ _).trans (Sylow.ext ((eqs P hp).symm.trans (eqs Q hq)))⟩
  have ht : ∀ d ∈ (27 : ℕ).divisors, d ≠ 27 → d ∣ 9 := by decide
  have hx9 := ht _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) he
  let C := centralizer ({x} : Set G)
  let T : Sylow 3 C := default
  obtain ⟨S, hS⟩ := (T.isPGroup'.map C.subtype).exists_le_sylow
  obtain ⟨a, ha, hAS⟩ := fix_into_common_sylow hG hno x hx9 P S hp C rfl T hS
  obtain ⟨b, hb, hBS⟩ := fix_into_common_sylow hG hno x hx9 Q S hq C rfl T hS
  exact ⟨b⁻¹ * a, C.mul_mem (C.inv_mem hb) ha, by rw [mul_smul, hAS, ← hBS, inv_smul_smul]⟩

end Erdos1160.Order5616
