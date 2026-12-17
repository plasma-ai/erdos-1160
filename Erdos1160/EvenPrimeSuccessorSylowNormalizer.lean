module

public import Erdos1160.PrimeSylowNormalizerIncidence
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import all Erdos1160.Order3960RadicalQuotients
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.Order792Sylow

@[expose] public section

open Subgroup Equiv

namespace Erdos1160

/-- Frattini's argument makes the normalizer of a Sylow subgroup of the symmetric
group meet the odd coset whenever that subgroup lies in the alternating group. -/
theorem even_normalizer_card_mul_two_dvd_of_sylow {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    {p : ℕ} [Fact p.Prime] (Q : Sylow p (Perm X)) (hQ : Q.toSubgroup ≤ alternatingGroup X) :
    let N := normalizer (Q : Set (Perm X))
    Nat.card (Perm.sign.comp N.subtype).ker * 2 = Nat.card N := by
  classical
  let N := normalizer (Q : Set (Perm X))
  let f := Perm.sign.comp N.subtype
  have hnot : ¬ N ≤ alternatingGroup X := by
    intro h
    have htop := Sylow.normalizer_sup_eq_top' Q hQ
    change N ⊔ alternatingGroup X = ⊤ at htop
    rw [sup_eq_right.mpr h] at htop
    have hi := alternatingGroup.index_eq_two (α := X)
    rw [htop,index_top] at hi
    omega
  obtain ⟨y,hy,ha⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  let u : N := ⟨y,hy⟩
  have hs : f u ≠ 1 := fun h => ha (Perm.mem_alternatingGroup.mpr h)
  have htwo : 2 ≤ Nat.card f.range := Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨⟨f u,⟨u,rfl⟩⟩,1,fun h => hs (congrArg Subtype.val h)⟩⟩
  have hle : Nat.card f.range ≤ 2 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units_int] using f.range.card_le_card_group
  change Nat.card f.ker * 2 = Nat.card N
  rw [← show Nat.card f.range = 2 by omega, Subgroup.card_ker_mul_card_range f]

/-- In a simple group with p+1 Sylow p subgroups of order p, the point
stabilizer embeds in the even part of the normalizer of a single p-cycle. -/
theorem two_mul_normalizer_dvd_of_prime_successor {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p)
    (hc : Nat.card (Sylow p G) = p + 1) (hG : 2 < Nat.card G)
    (hfac : (p + 1).factorial.factorization p = 1) :
    Nat.card (normalizer (P : Set G)) * 2 ∣ p * (p - 1) := by
  classical
  let X := Sylow p G
  let : Fintype X := Fintype.ofFinite _
  have hp : p.Prime := Fact.out
  have hgt : 1 < Nat.card X := by change 1 < Nat.card (Sylow p G); rw [hc]; have := hp.pos; omega
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hgt
  let f := MulAction.toPermHom G X
  have hf : Function.Injective f := injective_sylow_action_of_simple hgt
  let C := P.toSubgroup.map f
  let N := normalizer (C : Set (Perm X))
  let H := normalizer (P : Set G)
  have hC : Nat.card C = p := (card_map_of_injective hf).trans hP
  let Q : Sylow p (Perm X) := Sylow.ofCard C (by
    rw [Nat.card_perm,show Nat.card X = p + 1 from hc,hfac,pow_one,hC])
  have hQ : Q.toSubgroup ≤ alternatingGroup X := by
    rintro _ ⟨x,_,rfl⟩
    exact Perm.mem_alternatingGroup.mpr (sign_eq_one_of_simple_of_two_lt_card hG f x)
  have htwo := even_normalizer_card_mul_two_dvd_of_sylow Q hQ
  let s := Perm.sign.comp N.subtype
  change Nat.card s.ker * 2 = Nat.card N at htwo
  let S := H.map f
  have hsub : S ≤ N := le_normalizer_map f (H := P.toSubgroup)
  have hle : S.subgroupOf N ≤ s.ker := by
    intro y hy
    obtain ⟨x,_,he⟩ := (show (y : Perm X) ∈ S from hy)
    apply MonoidHom.mem_ker.mpr
    change Perm.sign (y : Perm X) = 1
    rw [← he]
    exact sign_eq_one_of_simple_of_two_lt_card hG f x
  have hd := card_dvd_of_le hle
  rw [Nat.card_congr (subgroupOfEquivOfLe hsub).toEquiv,
    show Nat.card S = Nat.card H from card_map_of_injective hf] at hd
  have h := Nat.mul_dvd_mul hd (dvd_refl 2)
  rw [htwo] at h
  exact h.trans (card_normalizer_prime_perm_succ_dvd hp (Nat.card_eq_fintype_card.symm.trans hc) C hC)

end Erdos1160
