module

public import Erdos1160.PowerMonotone
public import Erdos1160.SmallValues
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.Sylow

/-!
# Groups of order four and six

The isomorphism classes at order four are the cyclic and Klein four groups.
At order six a normal Sylow subgroup of order two commutes with the
Sylow subgroup of order three. A nonnormal Sylow subgroup of order two
gives a faithful action on three cosets.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem g_eq_two_of_models {n : ℕ} (A B : FiniteGrp.{0})
    (hA : Nat.card A = n) (hB : Nat.card B = n) (hne : ¬ Nonempty (A ≃* B))
    (h : ∀ G : FiniteGrp.{0}, Nat.card G = n → Nonempty (G ≃* A) ∨ Nonempty (G ≃* B)) :
    g n = 2 := by
  have hclasses : cls '' {G : FiniteGrp.{0} | Nat.card G = n} = {cls A, cls B} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨G, hG, rfl⟩
      exact (h G hG).imp ((cls_eq_iff G A).2) ((cls_eq_iff G B).2)
    · rintro (rfl | rfl)
      · exact ⟨A, hA, rfl⟩
      · exact ⟨B, hB, rfl⟩
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = n}).ncard = 2
  rw [hclasses, Set.ncard_pair (mt (cls_eq_iff A B).1 hne)]

/-- A group of order four is cyclic or isomorphic to the Klein four group. -/
theorem order_four_models (G : Type) [Group G] [Finite G] (hG : Nat.card G = 4) :
    Nonempty (G ≃* Multiplicative (ZMod 4)) ∨ Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  classical
  by_cases hcyc : IsCyclic G
  · have hA : Nat.card (Multiplicative (ZMod 4)) = 4 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact Or.inl ⟨mulEquivOfCyclicCardEq (hG.trans hA.symm)⟩
  · have hdiv : Monoid.exponent G ∣ 2 := by
      apply Monoid.exponent_dvd_of_forall_pow_eq_one
      intro x
      apply orderOf_dvd_iff_pow_eq_one.mp
      have hdvd : orderOf x ∣ 4 := hG ▸ orderOf_dvd_natCard x
      have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      interval_cases h : orderOf x <;> norm_num at hdvd
      all_goals norm_num
      exact (hcyc (isCyclic_of_orderOf_eq_card x (h.trans hG.symm))).elim
    have hne : Monoid.exponent G ≠ 1 := by
      intro hexp
      have hcard := Finite.card_le_one_iff_subsingleton.mpr (Monoid.exp_eq_one_iff.mp hexp)
      omega
    let : IsKleinFour G := ⟨hG, ((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left hne⟩
    exact Or.inr IsKleinFour.nonempty_mulEquiv

/-- The cyclic group and the Klein four group are the two classes of order four. -/
theorem g_four : g 4 = 2 := by
  let A := FiniteGrp.of (Multiplicative (ZMod 4))
  let B := FiniteGrp.of (Multiplicative (ZMod 2 × ZMod 2))
  have hA : Nat.card A = 4 := by
    change Nat.card (Multiplicative (ZMod 4)) = 4
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hB : Nat.card B = 4 := by
    change Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  let : IsCyclic A := inferInstanceAs (IsCyclic (Multiplicative (ZMod 4)))
  let : IsKleinFour B := inferInstanceAs (IsKleinFour (Multiplicative (ZMod 2 × ZMod 2)))
  refine g_eq_two_of_models A B hA hB ?_ fun G hG => order_four_models G hG
  rintro ⟨e⟩
  exact IsKleinFour.not_isCyclic (isCyclic_of_surjective e e.surjective)

/-- The coset action of a nonnormal subgroup of prime order is faithful. -/
theorem injective_coset_action_of_prime_card {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    {p : ℕ} (hp : p.Prime) (hH : Nat.card H = p) (hN : ¬ H.Normal) :
    Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
  have hcore : H.normalCore = ⊥ := by
    have hd : Nat.card H.normalCore ∣ p := hH ▸ Subgroup.card_dvd_of_le H.normalCore_le
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact H.normalCore.eq_bot_of_card_eq h
    · have heq : H.normalCore = H :=
        Subgroup.eq_of_le_of_card_ge H.normalCore_le (hH.trans h.symm).le
      exact (hN (heq ▸ H.normalCore_normal)).elim
  exact (MonoidHom.ker_eq_bot_iff _).mp (H.normalCore_eq_ker ▸ hcore)

/-- An order-six group is cyclic or isomorphic to the symmetric group on three letters. -/
private theorem order_six_models (G : Type) [Group G] [Finite G] (hG : Nat.card G = 6) :
    Nonempty (G ≃* Multiplicative (ZMod 6)) ∨ Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 2 G := Classical.choice inferInstance
  have hP : Nat.card P = 2 := by
    rw [P.card_eq_multiplicity, hG]
    decide +kernel
  by_cases hPN : (P : Subgroup G).Normal
  · let Q : Sylow 3 G := Classical.choice inferInstance
    have hQ : Nat.card Q = 3 := by
      rw [Q.card_eq_multiplicity, hG]
      decide +kernel
    have hQindex := (Q : Subgroup G).card_mul_index
    rw [hQ, hG] at hQindex
    have hQN : (Q : Subgroup G).Normal := Subgroup.normal_of_index_eq_two (by omega)
    have hd : Disjoint (P : Subgroup G) (Q : Subgroup G) :=
      Subgroup.disjoint_of_coprime_natCard (by rw [hP, hQ]; decide)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) 2 (by rw [hP])
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Q) 3 (by rw [hQ])
    have hc : Commute (x : G) (y : G) :=
      Subgroup.commute_of_normal_of_disjoint (P : Subgroup G) (Q : Subgroup G)
        hPN hQN hd (x : G) (y : G) x.property y.property
    have hx' : orderOf (x : G) = 2 := (Subgroup.orderOf_coe x).trans hx
    have hy' : orderOf (y : G) = 3 := (Subgroup.orderOf_coe y).trans hy
    have hxy : orderOf ((x : G) * (y : G)) = Nat.card G := by
      rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx', hy']; decide), hx', hy', hG]
    let hcyc := isCyclic_of_orderOf_eq_card _ hxy
    have hC : Nat.card (Multiplicative (ZMod 6)) = 6 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact Or.inl ⟨mulEquivOfCyclicCardEq (hG.trans hC.symm)⟩
  · let H : Subgroup G := P
    have hindex := H.card_mul_index
    rw [hP, hG] at hindex
    have hquot : Nat.card (G ⧸ H) = 3 := by
      rw [← H.index_eq_card]
      omega
    let f := MulAction.toPermHom G (G ⧸ H)
    have hf : Function.Injective f := injective_coset_action_of_prime_card H Nat.prime_two hP hPN
    have hcard : Nat.card G = Nat.card (Equiv.Perm (G ⧸ H)) := by
      rw [hG, Nat.card_perm, hquot]
      decide
    let e : G ⧸ H ≃ Fin 3 := (Finite.equivFin (G ⧸ H)).trans (finCongr hquot)
    exact Or.inr ⟨(MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2
      ⟨hf, hcard⟩)).trans e.permCongrHom⟩

/-- The cyclic and symmetric groups give exactly two classes of order six. -/
theorem g_six : g 6 = 2 := by
  let A := FiniteGrp.of (Multiplicative (ZMod 6))
  let B := FiniteGrp.of (Equiv.Perm (Fin 3))
  have hA : Nat.card A = 6 := by
    change Nat.card (Multiplicative (ZMod 6)) = 6
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hB : Nat.card B = 6 := by
    change Nat.card (Equiv.Perm (Fin 3)) = 6
    rw [Nat.card_perm, Nat.card_fin]
    decide
  let : IsCyclic A := inferInstanceAs (IsCyclic (Multiplicative (ZMod 6)))
  refine g_eq_two_of_models A B hA hB ?_ fun G hG => order_six_models G hG
  rintro ⟨e⟩
  have hb : IsCyclic (Equiv.Perm (Fin 3)) := isCyclic_of_surjective e e.surjective
  have hc := Equiv.Perm.isCyclic_iff_card_le_two.mp hb
  rw [Nat.card_fin] at hc
  omega

/-- Without a table of group counts, the pointwise comparison holds for `m ≤ 3`. -/
theorem pointwise_le_three {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 3) :
    g n ≤ g (2 ^ m) := by
  by_cases hm' : m ≤ 2
  · exact pointwise_le_two hn hnm hm'
  have hthree : m = 3 := by omega
  subst m
  change n ≤ 8 at hnm
  change g n ≤ g 8
  have hbase : 2 ≤ g 8 := two_le_g_four.trans (g_le_g_two_mul 4)
  have hpositive : 1 ≤ g 8 := one_le_g (by decide)
  interval_cases n
  · rw [g_one]
    exact hpositive
  · rw [g_prime Nat.prime_two]
    exact hpositive
  · rw [g_prime Nat.prime_three]
    exact hpositive
  · rw [g_four]
    exact hbase
  · rw [g_prime Nat.prime_five]
    exact hpositive
  · rw [g_six]
    exact hbase
  · rw [g_prime Nat.prime_seven]
    exact hpositive
  · exact le_rfl

end Erdos1160
