module

public import Erdos1160.Order2520MaximalGraphCover
public import Erdos1160.Order2520NormalizerMarking
import all Erdos1160.Order2520ActualLineFlags
import all Erdos1160.Order1980Simple
import Erdos1160.Order2520SevenOvergroups

/-!
# The maximal-normalizer class bound for the 126 Sylow-five branch
-/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160.Order2520

attribute [local instance] subgroupConj

set_option maxHeartbeats 500000 in
/-- The action of the actual Sylow-seven normalizer on conjugates of a line with
normalizer order 72 has one of the two named permutation images. -/
theorem actual_normalizer_marks (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 2520)
    (hs : Nat.card (Sylow 7 G) = 120) (P : Sylow 7 G) (L : Subgroup G)
    (h72 : Nat.card (normalizer (L : Set G)) = 72) : NormalizerMarks normalizerModel G P L := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let H := normalizer (P : Set G)
  obtain ⟨hP,hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 360) hG (by decide)
  have hH : Nat.card H = 21 := by
    have h := H.card_mul_index
    rw [← P.card_eq_index_normalizer, hs, hG] at h
    omega
  have hnc : ∃ x y : H, x*y ≠ y*x := by
    by_contra! hc
    apply noncentral_sylow_normalizer_of_simple P (by omega) (by omega)
    intro x hx
    apply mem_centralizer_iff.mpr
    intro y hy
    exact congrArg Subtype.val (hc (⟨y,P.le_normalizer hy⟩ : H) ⟨x,hx⟩)
  obtain ⟨m,h0,hm⟩ := exists_orderTwentyOne_table_two H hH hnc
  have h35 : Nat.card (Lines L) = 35 := by
    have h := card_lines_mul_normalizer L
    rw [h72,hG] at h
    omega
  have shape (o : orbitRel.Quotient H (Lines L)) : Nat.card o.orbit = 7 ∨ Nat.card o.orbit = 21 := by
    induction o using Quotient.inductionOn' with
    | _ x =>
      rw [orbitRel.Quotient.orbit_mk]
      let K := stabilizer H x
      let f : K →* G := H.subtype.comp K.subtype
      let D := normalizer (x.val : Set G)
      have hD : Nat.card D = 72 := (normalizer_card_conj x).trans h72
      let f' := f.codRestrict D (fun g => mem_normalizer_iff_map_conj_eq.mpr
        (congrArg Subtype.val (show g.val • x = x from g.property)))
      have hfi : Function.Injective f' := by
        intro a b h
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun x : D => (x : G)) h
      have hd : Nat.card K ∣ 3 := by
        have h1 : Nat.card K ∣ 21 := hH ▸ K.card_subgroup_dvd_card
        have h2 : Nat.card K ∣ 72 := hD ▸ card_dvd_of_injective f' hfi
        exact Nat.dvd_gcd h1 h2
      have he := Nat.card_congr (orbitProdStabilizerEquivGroup H x)
      rw [Nat.card_prod,hH] at he
      change Nat.card (orbit H x) * Nat.card K = 21 at he
      rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
      · right
        simpa only [h, mul_one] using he
      · left
        rw [h] at he
        omega
  obtain ⟨i,e,he⟩ := exists_normalizer_marking h35 m h0 hm shape
  let f := e.symm.permCongrHom.toMonoidHom.comp (toPermHom G (Lines L))
  have heq (a : Fin 21) : f (m a : G) = rowPerm i a := by
    apply Equiv.ext
    intro x
    apply e.injective
    change e (e.symm ((m a : G) • e x)) = _
    rw [e.apply_symm_apply]
    exact (he a x).symm
  refine ⟨i,e,?_⟩
  change H.map f = normalizerModel i
  ext s
  change (∃ g : G, g ∈ H ∧ f g = s) ↔ ∃ a : Fin 21, rowPerm i a = s
  constructor
  · rintro ⟨g, hg, hs⟩
    obtain ⟨a, ha⟩ := m.surjective (⟨g, hg⟩ : H)
    have hv : (m a : G) = g := congrArg Subtype.val ha
    exact ⟨a, (heq a).symm.trans ((congrArg f hv).trans hs)⟩
  · rintro ⟨a, ha⟩
    exact ⟨(m a).val, (m a).property, (heq a).trans ha⟩

/-- At order 2520 the hard maximal branch costs at most the two quartic graph inventories. -/
theorem gWith_maximal_large_five_unconditional :
    gWith MaximalLargeFive 2520 ≤ 45050861670912491520 := by
  apply gWith_maximal_large_five_le normalizerModel complementModel complementModel_pgroup
    complementModel_fixed_pairs normalizerModel_pair_orbits
  intro G hG hM P L h72
  let : IsSimpleGroup G := hM.1.1
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    have hc := IsSimpleGroup.comm_iff_isSolvable.mpr hs
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let Q : Sylow 5 G := default
    have htop : normalizer (Q : Set G) = ⊤ := top_unique (fun g _ => mem_normalizer_iff.mpr (fun x => by
      rw [hc g x, mul_inv_cancel_right]))
    have he := Q.card_eq_index_normalizer
    rw [htop,index_top,hM.2.1] at he
    omega
  exact actual_normalizer_marks G hG (order2520_simple_sylow_seven_and_five_counts hns hG).1 P L h72

end Erdos1160.Order2520
