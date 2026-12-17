module

public import Erdos1160.Classes
public import Erdos1160.NormalPrime
import all Erdos1160.SolvableOrderOneTwenty
import Erdos1160.OrderEighty
import Erdos1160.PointwiseSix

/-!
# Solvable groups of order two hundred forty

A normal elementary abelian subgroup has order two, three, four, five,
eight, or sixteen. The smaller orders imply a normal Sylow subgroup
of order three or five. The elementary abelian order-sixteen kernel
gives the remaining family.
-/

@[expose] public section

namespace Erdos1160

/-- A group with a normal elementary abelian subgroup of order sixteen. -/
abbrev HasNormalElementarySixteen (G : FiniteGrp.{0}) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* Multiplicative (Fin 4 → ZMod 2))

private theorem elementary_subgroup_order_cases {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hdvd : p ^ r ∣ 240) :
    p ^ r = 2 ∨ p ^ r = 3 ∨ p ^ r = 4 ∨ p ^ r = 5 ∨ p ^ r = 8 ∨ (p = 2 ∧ r = 4) := by
  have hd : p ∣ 2 ^ 4 * (3 * 5) := (dvd_pow_self p hr.ne').trans hdvd
  rcases hp.dvd_mul.mp hd with h2 | h15
  · have he := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)).resolve_left hp.ne_one
    subst p
    have hlt : r < 5 := lt_of_not_ge fun h =>
      (by decide : ¬ 2 ^ 5 ∣ 240) ((pow_dvd_pow 2 h).trans hdvd)
    interval_cases r <;> decide
  · rcases hp.dvd_mul.mp h15 with h3 | h5
    · have he := ((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left hp.ne_one
      subst p
      have hlt : r < 2 := lt_of_not_ge fun h =>
        (by decide : ¬ 3 ^ 2 ∣ 240) ((pow_dvd_pow 3 h).trans hdvd)
      have hr1 : r = 1 := by omega
      rw [hr1]
      decide
    · have he := ((Nat.dvd_prime Nat.prime_five).mp h5).resolve_left hp.ne_one
      subst p
      have hlt : r < 2 := lt_of_not_ge fun h =>
        (by decide : ¬ 5 ^ 2 ∣ 240) ((pow_dvd_pow 5 h).trans hdvd)
      have hr1 : r = 1 := by omega
      rw [hr1]
      decide

private theorem normal_five_of_binary_normal_subgroup {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hG : Nat.card G = 240) (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = 2 ∨ Nat.card N = 4 ∨ Nat.card N = 8) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5 := by
  have hquot : Nat.card (G ⧸ N) = 120 ∨ Nat.card (G ⧸ N) = 60 ∨ Nat.card (G ⧸ N) = 30 := by
    rw [← N.index_eq_card, N.index_eq_card_div, hG]
    rcases hN with h | h | h <;> rw [h] <;> decide
  have hnormal : ∃ T : Subgroup (G ⧸ N), T.Normal ∧ Nat.card T = 5 := by
    rcases hquot with h | h | h
    · exact exists_normal_five_of_solvable_card_one_twenty h
    · exact exists_normal_five_of_solvable_card_sixty h
    · exact exists_normal_five_of_card_thirty h
  obtain ⟨T, hTnormal, hT⟩ := hnormal
  let K := T.comap (QuotientGroup.mk' N)
  let : K.Normal := hTnormal.comap _
  have hidx : K.index = Nat.card (G ⧸ N) / 5 := by
    rw [T.index_comap_of_surjective (QuotientGroup.mk'_surjective N), T.index_eq_card_div, hT]
  have hK := K.card_mul_index
  rw [hidx, hG] at hK
  have hKcard : Nat.card K = 10 ∨ Nat.card K = 20 ∨ Nat.card K = 40 := by
    rcases hquot with h | h | h <;> rw [h] at hK <;> omega
  have hKnormal : ∃ P : Subgroup K, P.Normal ∧ Nat.card P = 5 := by
    rcases hKcard with h | h | h
    · exact exists_normal_prime_of_card_mul_of_lt Nat.prime_five (m := 2) (by decide) (by decide) h
    · exact exists_normal_prime_of_card_mul_of_lt Nat.prime_five (m := 4) (by decide) (by decide) h
    · exact exists_normal_five_of_card_forty h
  obtain ⟨P, hPnormal, hP⟩ := hKnormal
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let S : Sylow 5 K := Sylow.ofCard P (by
    rw [hP]
    rcases hKcard with h | h | h <;> rw [h] <;> decide +kernel)
  let : P.Characteristic := S.characteristic_of_normal hPnormal
  refine ⟨P.map K.subtype, inferInstance, ?_⟩
  exact (Nat.card_congr (P.equivMapOfInjective K.subtype Subtype.val_injective).toEquiv).symm.trans hP

/-- The three normal-subgroup families cover every solvable group of order 240. -/
theorem solvable_order_two_hundred_forty_cover (G : FiniteGrp.{0}) [Group.IsSolvable G]
    (hG : Nat.card G = 240) :
    HasNormalPrime 3 G ∨ HasNormalPrime 5 G ∨ HasNormalElementarySixteen G := by
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  obtain ⟨N, p, r, hN, hp, hr, ⟨e⟩⟩ := exists_normal_elementary_abelian (G := G)
  let : N.Normal := hN
  let : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card N = p ^ r := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin,
      Nat.card_zmod]
  have hdvd : p ^ r ∣ 240 := by rw [← hcard, ← hG]; exact N.card_subgroup_dvd_card
  rcases elementary_subgroup_order_cases hp hr hdvd with h | h | h | h | h | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl (normal_five_of_binary_normal_subgroup hG N (Or.inl (hcard.trans h))))
  · exact Or.inl ⟨N, hN, hcard.trans h⟩
  · exact Or.inr (Or.inl (normal_five_of_binary_normal_subgroup hG N (Or.inr (Or.inl (hcard.trans h)))))
  · exact Or.inr (Or.inl ⟨N, hN, hcard.trans h⟩)
  · exact Or.inr (Or.inl (normal_five_of_binary_normal_subgroup hG N (Or.inr (Or.inr (hcard.trans h)))))
  · exact Or.inr (Or.inr ⟨N, hN, ⟨e⟩⟩)

private theorem card_actions_on_three_of_card_eighty_le (P : FiniteGrp.{0})
    (hP : Nat.card P = 80) :
    Nat.card (P →* MulAut (CyclicPrime 3)) ≤ 16 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hAut : Nat.card (MulAut (CyclicPrime 3)) = 2 := by
    rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide
  let : IsCyclic (MulAut (CyclicPrime 3)) := isCyclic_of_prime_card hAut
  let : CommGroup (MulAut (CyclicPrime 3)) :=
    { (inferInstance : Group (MulAut (CyclicPrime 3))) with
      mul_comm := IsCyclic.isMulCommutative.is_comm.comm }
  let Q : Sylow 2 P := Classical.choice inferInstance
  have hQ : Nat.card Q = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 4) (k := 5) hP (by decide)).1
  let res (φ : P →* MulAut (CyclicPrime 3)) := φ.comp (Q : Subgroup P).subtype
  have hres : Function.Injective res := by
    intro f g hfg
    let δ := f / g
    have hQle : (Q : Subgroup P) ≤ δ.ker := by
      intro x hx
      change f x / g x = 1
      exact div_eq_one.mpr (DFunLike.congr_fun hfg (⟨x, hx⟩ : Q))
    have hd := Subgroup.card_dvd_of_le hQle
    rw [hQ] at hd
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
    · rw [hr, hP] at hcard
      omega
  let : Finite (MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime 3) => (e : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  let : Finite (Q →* MulAut (CyclicPrime 3)) := Finite.of_injective
    (fun f : Q →* MulAut (CyclicPrime 3) => (f : Q → MulAut (CyclicPrime 3))) DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective res hres).trans
    ((card_actions_on_prime_le 3 Q).trans_eq hQ)

/-- The two normal-prime families and the normal elementary abelian family
bound the number of solvable groups of order 240. -/
theorem solvable_two_hundred_forty_classes_le :
    gWith (fun G => Group.IsSolvable G) 240 ≤ 7056 + gWith HasNormalElementarySixteen 240 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A := classesWith (HasNormalPrime 3) 240
  let B := classesWith (HasNormalPrime 5) 240
  let C := classesWith HasNormalElementarySixteen 240
  have hcover : classesWith (fun G => Group.IsSolvable G) 240 ⊆ (A ∪ B) ∪ C := by
    rintro _ ⟨G, ⟨hG, hsolv⟩, rfl⟩
    let : Group.IsSolvable G := hsolv
    rcases solvable_order_two_hundred_forty_cover G hG with h | h | h
    · exact Or.inl (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 4032 :=
    (normal_prime_classes_le_of_actions_le 3 80 16 (by decide) card_actions_on_three_of_card_eighty_le).trans
      (Nat.mul_le_mul_left 16 g_eighty_le_two_hundred_fifty_two)
  have hB : B.ncard ≤ 3024 :=
    (normal_prime_classes_le 5 48 (by decide)).trans (Nat.mul_le_mul_left 48 g_forty_eight_le_sixty_three)
  have hfin : ((A ∪ B) ∪ C).Finite :=
    ((classesWith_finite _ 240).union (classesWith_finite _ 240)).union (classesWith_finite _ 240)
  change _ ≤ 7056 + C.ncard
  calc
    _ ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ (A ∪ B).ncard + C.ncard := Set.ncard_union_le _ _
    _ ≤ 7056 + C.ncard :=
      Nat.add_le_add_right ((Set.ncard_union_le A B).trans (Nat.add_le_add hA hB)) _

/-- info: 'Erdos1160.solvable_two_hundred_forty_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms solvable_two_hundred_forty_classes_le

end Erdos1160
