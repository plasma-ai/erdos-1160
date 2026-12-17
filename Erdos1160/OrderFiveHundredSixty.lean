module

public import Erdos1160.NormalPrime
import Erdos1160.FourSylowThree
import Erdos1160.OrderEighty
import Erdos1160.OrderOneHundredTwelve
import Erdos1160.OrderSixtyNormalFive
import all Erdos1160.OrderFiveHundredFourSimpleIndex

/-!
# Groups of order five hundred sixty

Either the Sylow seven subgroup is normal or the action on its eight conjugates
has a kernel of order five or ten. In the latter case the kernel has a
characteristic subgroup of order five.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private theorem exists_normal_five_of_normal_order_five_or_ten
    {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hK : Nat.card K = 5 ∨ Nat.card K = 10) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 5 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 K := default
  have hP : Nat.card P = 5 ∧ P.index ∣ 2 := by
    rcases hK with hK | hK
    · have h := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1) hK (by decide)
      exact ⟨h.1, h.2 ▸ one_dvd _⟩
    · have h := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2) hK (by decide)
      exact ⟨h.1, dvd_of_eq h.2⟩
  have hd := P.card_dvd_index.trans hP.2
  have hm := card_sylow_modEq_one 5 K
  have hs : Nat.card (Sylow 5 K) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact h
    · rw [h] at hm
      exact ((by decide : ¬ (2 : ℕ) ≡ 1 [MOD 5]) hm).elim
  let : Subsingleton (Sylow 5 K) := Finite.card_le_one_iff_subsingleton.mp hs.le
  let : (P : Subgroup K).Characteristic := P.characteristic_of_normal P.normal_of_subsingleton
  exact ⟨(P : Subgroup K).map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hP.1⟩

/-- Every group of order 560 has a normal subgroup of order five or seven. -/
theorem order560_normal_five_or_seven {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 560) :
    (∃ R : Subgroup G, R.Normal ∧ Nat.card R = 5) ∨
      (∃ R : Subgroup G, R.Normal ∧ Nat.card R = 7) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hP (Q : Sylow 7 G) : Nat.card Q = 7 ∧ Q.index = 80 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 80) hG (by decide)
  have hd : Nat.card (Sylow 7 G) ∣ 80 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 81, (d : ℕ) ∣ 80 → (d : ℕ) ≡ 1 [MOD 7] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 8 := by decide +kernel
  have hc : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 7 G)
  rcases hc with hc | hc
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Or.inr ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let v := MulAction.toPermHom G (Sylow 7 G)
  let e : Sylow 7 G ≃ Fin 8 := (Finite.equivFin _).trans (finCongr hc)
  let f := e.permCongrHom.toMonoidHom.comp v
  have hker : f.ker = v.ker := by
    ext x
    change e.permCongrHom (v x) = 1 ↔ v x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  let N := Subgroup.normalizer (P : Set G)
  have hle : f.ker ≤ N := by
    rw [hker]
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun x : Perm (Sylow 7 G) => x P) (MonoidHom.mem_ker.mp hg)
  have hN : Nat.card N = 70 := by
    have h := N.card_mul_index
    change Nat.card N * N.index = Nat.card G at h
    rw [show N.index = 8 from P.card_eq_index_normalizer.symm.trans hc, hG] at h
    omega
  have hkprime : ¬ 7 ∣ Nat.card f.ker := by
    rw [hker]
    exact not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hc]; decide)
  let s := f.comp (P : Subgroup G).subtype
  have hsP : Nat.card s.ker ∣ 7 := by
    have h := s.ker.card_subgroup_dvd_card
    change Nat.card s.ker ∣ Nat.card P at h
    rwa [(hP P).1] at h
  have hsmap : s.ker.map (P : Subgroup G).subtype ≤ f.ker := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hsker : Nat.card s.ker = 1 := by
    rcases (Nat.dvd_prime Nat.prime_seven).mp hsP with h | h
    · exact h
    · have hC := (Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective :
          Nat.card (s.ker.map (P : Subgroup G).subtype) = Nat.card s.ker)
      exact (hkprime (hC.trans h ▸ Subgroup.card_dvd_of_le hsmap)).elim
  let C := (P : Subgroup G).map f
  have hC : Nat.card C = 7 := by
    have h := Subgroup.card_ker_mul_card_range s
    rw [hsker, one_mul, (hP P).1] at h
    rwa [show s.range = C by
      change (f.comp (P : Subgroup G).subtype).range = _
      rw [MonoidHom.range_comp, Subgroup.range_subtype]] at h
  let u := f.comp N.subtype
  have hu : u.range ≤ Subgroup.normalizer (C : Set (Perm (Fin 8))) := by
    change (f.comp N.subtype).range ≤ _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact Subgroup.le_normalizer_map f
  have hU : Nat.card u.range ∣ 42 := (Subgroup.card_dvd_of_le hu).trans
    (card_normalizer_order_seven_perm_eight_dvd C hC)
  have hcard : Nat.card u.ker = Nat.card f.ker :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have huN := Subgroup.card_ker_mul_card_range u
  rw [hcard, hN] at huN
  have hk70 : Nat.card f.ker ∣ 70 := huN ▸ dvd_mul_right _ _
  have hkd : Nat.card f.ker ∣ 10 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hkprime).symm.dvd_of_dvd_mul_left
      hk70
  have hk5 : 5 ∣ Nat.card f.ker := by
    have hd5 : 5 ∣ Nat.card f.ker * Nat.card u.range := huN.symm ▸ (by decide : 5 ∣ 70)
    exact (Nat.prime_five.dvd_mul.mp hd5).resolve_right fun h =>
      (by decide : ¬ 5 ∣ 42) (h.trans hU)
  have htest : ∀ k : Fin 11, (k : ℕ) ∣ 10 → 5 ∣ (k : ℕ) →
      (k : ℕ) = 5 ∨ (k : ℕ) = 10 := by decide +kernel
  have hfK : Nat.card f.ker = 5 ∨ Nat.card f.ker = 10 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hkd)⟩ hkd hk5
  exact Or.inl (exists_normal_five_of_normal_order_five_or_ten f.ker hfK)

/-- At most 8064 isomorphism classes have order 560. -/
theorem g_five_hundred_sixty_le : g 560 ≤ 8064 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let A := classesWith (HasNormalPrime 5) 560
  let B := classesWith (HasNormalPrime 7) 560
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 560} ⊆ A ∪ B := by
    rintro x ⟨G, hG, rfl⟩
    rcases order560_normal_five_or_seven hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 16 * g 112 := by
    apply normal_prime_classes_le_of_actions_le 5 112 16 (by decide)
    intro Q hQ
    let P : Sylow 7 Q := default
    have hP : Nat.card P = 7 ∧ P.index = 16 :=
      sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 16) hQ (by decide)
    exact (card_actions_on_prime_le_index_of_coprime 5 (P : Subgroup Q)
      (by rw [hP.1]; decide)).trans_eq hP.2
  have hB : B.ncard ≤ 16 * g 80 := by
    apply normal_prime_classes_le_of_actions_le 7 80 16 (by decide)
    intro Q hQ
    let P : Sylow 5 Q := default
    have hP : Nat.card P = 5 ∧ P.index = 16 :=
      sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 16) hQ (by decide)
    exact (card_actions_on_prime_le_index_of_coprime 7 (P : Subgroup Q)
      (by rw [hP.1]; decide)).trans_eq hP.2
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 16 * g 112 + 16 * g 80 := Nat.add_le_add hA hB
    _ ≤ 8064 := Nat.add_le_add
      (Nat.mul_le_mul_left 16 g_one_hundred_twelve_le_two_hundred_fifty_two)
      (Nat.mul_le_mul_left 16 g_eighty_le_two_hundred_fifty_two)

end Erdos1160

/-- info: 'Erdos1160.g_five_hundred_sixty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_five_hundred_sixty_le
