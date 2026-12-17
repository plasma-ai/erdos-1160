module

public import Erdos1160.NormalPrime

import Erdos1160.FourSylowThree
import Erdos1160.OrderOneHundredEightSharp
import Erdos1160.OrderSixHundredTwelve
import Erdos1160.OrderSixtyNormalFive
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import Erdos1160.PrimeCycleNormalizer

/-!
# Groups of order one thousand eight hundred thirty-six

The Sylow seventeen subgroup is normal or the action on its eighteen
conjugates has kernel of order three or six. A characteristic Sylow
three subgroup of that kernel gives a normal subgroup of order three.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private theorem exists_normal_three_of_normal_card_dvd_six
    {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hKd : Nat.card K ∣ 6) (hK3 : 3 ∣ Nat.card K) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨m, hm⟩ := hK3
  have hd : m ∣ 2 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp (hm ▸ hKd)
  let P : Sylow 3 K := default
  have hP : Nat.card P = 3 ∧ P.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) hm
      (fun h => (by decide : ¬ 3 ∣ 2) (h.trans hd))
  have hs2 : Nat.card (Sylow 3 K) ∣ 2 := (hP.2 ▸ P.card_dvd_index).trans hd
  have hmod := card_sylow_modEq_one 3 K
  have hs : Nat.card (Sylow 3 K) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hs2 with h | h
    · exact h
    · rw [h] at hmod
      exact ((by decide : ¬ (2 : ℕ) ≡ 1 [MOD 3]) hmod).elim
  let : Subsingleton (Sylow 3 K) := Finite.card_le_one_iff_subsingleton.mp hs.le
  let : (P : Subgroup K).Characteristic := P.characteristic_of_subsingleton
  exact ⟨(P : Subgroup K).map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hP.1⟩

private theorem order1836_sylow_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 1836) :
    HasNormalPrime 17 G ∨ HasNormalPrime 3 G := by
  classical
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let P : Sylow 17 G := default
  have hP (Q : Sylow 17 G) : Nat.card Q = 17 ∧ Q.index = 108 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 108) hG (by decide)
  have hd : Nat.card (Sylow 17 G) ∣ 108 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ n : Fin 109, (n : ℕ) ∣ 108 → (n : ℕ) ≡ 1 [MOD 17] →
      (n : ℕ) = 1 ∨ (n : ℕ) = 18 := by decide +kernel
  have hc : Nat.card (Sylow 17 G) = 1 ∨ Nat.card (Sylow 17 G) = 18 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 17 G)
  rcases hc with hc | hc
  · let : Subsingleton (Sylow 17 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let N := Subgroup.normalizer (P : Set G)
  let v := MulAction.toPermHom G (Sylow 17 G)
  let e : Sylow 17 G ≃ Fin 18 := (Finite.equivFin _).trans (finCongr hc)
  let f := e.permCongrHom.toMonoidHom.comp v
  have hker : f.ker = v.ker := by
    ext x
    change e.permCongrHom (v x) = 1 ↔ v x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  have hle : f.ker ≤ N := by
    rw [hker]
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun x : Perm (Sylow 17 G) => x P) (MonoidHom.mem_ker.mp hg)
  have hkprime : ¬ 17 ∣ Nat.card f.ker := by
    rw [hker]
    exact not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hc]; decide)
  have hN : Nat.card N = 102 := by
    have h := N.card_mul_index
    change Nat.card N * (Subgroup.normalizer (P : Set G)).index = _ at h
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  let s := f.comp (P : Subgroup G).subtype
  have hsP : Nat.card s.ker ∣ 17 := by
    have h := s.ker.card_subgroup_dvd_card
    change Nat.card s.ker ∣ Nat.card P at h
    rwa [(hP P).1] at h
  have hsmap : s.ker.map (P : Subgroup G).subtype ≤ f.ker := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hsker : Nat.card s.ker = 1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hsP with h | h
    · exact h
    · have hC := (Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective :
          Nat.card (s.ker.map (P : Subgroup G).subtype) = Nat.card s.ker)
      exact (hkprime (hC.trans h ▸ Subgroup.card_dvd_of_le hsmap)).elim
  let C := (P : Subgroup G).map f
  have hC : Nat.card C = 17 := by
    have h := Subgroup.card_ker_mul_card_range s
    rw [hsker, one_mul, (hP P).1] at h
    rwa [show s.range = C by
      change (f.comp (P : Subgroup G).subtype).range = _
      rw [MonoidHom.range_comp, Subgroup.range_subtype]] at h
  let u := f.comp N.subtype
  have hu : u.range ≤ Subgroup.normalizer (C : Set (Perm (Fin 18))) := by
    change (f.comp N.subtype).range ≤ _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact Subgroup.le_normalizer_map f
  have hU : Nat.card u.range ∣ 272 := (Subgroup.card_dvd_of_le hu).trans
    (card_normalizer_of_prime_cycle_dvd (p := 17) C hC)
  have hcard : Nat.card u.ker = Nat.card f.ker :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have huN := Subgroup.card_ker_mul_card_range u
  rw [hcard, hN] at huN
  have hk102 : Nat.card f.ker ∣ 102 := huN ▸ dvd_mul_right _ _
  have hkd : Nat.card f.ker ∣ 6 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 17)).mpr hkprime).symm.dvd_of_dvd_mul_left hk102
  have hk3 : 3 ∣ Nat.card f.ker := by
    have hd3 : 3 ∣ Nat.card f.ker * Nat.card u.range := huN.symm ▸ (by decide : 3 ∣ 102)
    exact (Nat.prime_three.dvd_mul.mp hd3).resolve_right fun h =>
      (by decide : ¬ 3 ∣ 272) (h.trans hU)
  exact Or.inr (exists_normal_three_of_normal_card_dvd_six f.ker hkd hk3)

private theorem order1836_normal_seventeen_count_le : gWith (HasNormalPrime 17) 1836 ≤ 396 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := normal_prime_classes_le_of_actions_le 17 108 4 (by decide) (fun Q hQ => by
    let P : Sylow 3 Q := default
    have hP : Nat.card P = 27 ∧ P.index = 4 :=
      sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 4) hQ (by decide)
    exact (card_actions_on_prime_le_index_of_coprime 17 (P : Subgroup Q)
      (by rw [hP.1]; decide)).trans_eq hP.2)
  exact h.trans (Nat.mul_le_mul_left 4 g_one_hundred_eight_le_99)

private theorem card_actions_on_three_at_six_hundred_twelve_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 612) : Nat.card (Q →* MulAut (CyclicPrime 3)) ≤ 4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hAut : Nat.card (MulAut (CyclicPrime 3)) = 2 := cyclicPrime_aut_card 3
  let : IsCyclic (MulAut (CyclicPrime 3)) := isCyclic_of_prime_card hAut
  let : CommGroup (MulAut (CyclicPrime 3)) :=
    { (inferInstance : Group (MulAut (CyclicPrime 3))) with
      mul_comm := IsCyclic.isMulCommutative.is_comm.comm }
  let P : Sylow 2 Q := default
  have hP : Nat.card P = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 153) hQ (by decide)).1
  let res (φ : Q →* MulAut (CyclicPrime 3)) := φ.comp (P : Subgroup Q).subtype
  have hres : Function.Injective res := by
    intro f g hfg
    let δ := f / g
    have hPle : (P : Subgroup Q) ≤ δ.ker := by
      intro x hx
      change f x / g x = 1
      exact div_eq_one.mpr (DFunLike.congr_fun hfg (⟨x, hx⟩ : P))
    have hd := Subgroup.card_dvd_of_le hPle
    rw [hP] at hd
    have hcard := Subgroup.card_ker_mul_card_range δ
    have hrange := δ.range.card_subgroup_dvd_card
    rw [hAut] at hrange
    rcases (Nat.dvd_prime Nat.prime_two).mp hrange with hr | hr
    · have hb := δ.range.eq_bot_of_card_eq hr
      apply MonoidHom.ext
      intro x
      have hx : δ x ∈ δ.range := ⟨x, rfl⟩
      rw [hb, Subgroup.mem_bot] at hx
      change f x / g x = 1 at hx
      exact div_eq_one.mp hx
    · rw [hr, hQ] at hcard
      omega
  let : Finite (MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 3) => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  let : Finite (P →* MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun f : P →* MulAut (CyclicPrime 3) => (f : P → MulAut (CyclicPrime 3))) DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective res hres).trans ((card_actions_on_prime_le 3 P).trans_eq hP)

private theorem order1836_normal_three_count_le : gWith (HasNormalPrime 3) 1836 ≤ 1114802784 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := normal_prime_le_of_fixed_quotient_bound 3 612 108 (fun Q hQ => by
    have hExt := prime_kernel_extensions_le_of_sylow_restriction 3 68 2 4 Q hQ (by decide)
      (card_actions_on_three_at_six_hundred_twelve_le Q hQ)
    have hbound : 4 * 3 ^ ((2 : ℕ) + 1).choose 2 = 108 := by decide
    simpa only [hQ, hbound] using hExt)
  exact h.trans (Nat.mul_le_mul_left 108 g_six_hundred_twelve_le)

/-- There are at most 1114803180 group classes at order 1836. -/
theorem g_one_thousand_eight_hundred_thirty_six_le : g 1836 ≤ 1114803180 := by
  let A := classesWith (HasNormalPrime 17) 1836
  let B := classesWith (HasNormalPrime 3) 1836
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1836} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order1836_sylow_cases G hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add order1836_normal_seventeen_count_le order1836_normal_three_count_le

end Erdos1160

/-- info: 'Erdos1160.g_one_thousand_eight_hundred_thirty_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_thousand_eight_hundred_thirty_six_le
