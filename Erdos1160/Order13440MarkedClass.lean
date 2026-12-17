module

public import Erdos1160.Order13440Primary
import all Erdos1160.Order2464And3432Solvable
import Erdos1160.Order3648Cosets
import all Erdos1160.Order4320TenCentralizer
import all Erdos1160.Order1040NormalizerInvolutions
import all Erdos1160.Order1040InvolutionIncidence
import all Erdos1160.Order1040SylowFixedPoints
import Erdos1160.EvenInvolutionFixedPoints

@[expose] public section

open Subgroup MulAction Equiv

namespace Erdos1160.Order13440

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem inverting_le {G : Type} [Group G] [Finite G] (Q : Subgroup G) (hQ : Nat.card Q = 5) :
    Nat.card (NoncentralizingNormalizerInvolution Q) ≤ Nat.card (centralizer (Q : Set G)) := by
  classical
  by_cases hn : Nonempty (NoncentralizingNormalizerInvolution Q)
  · obtain ⟨t⟩ := hn
    have ht := noncentralizing_normalizer_involution_inverts Q hQ t
    let encode (x : NoncentralizingNormalizerInvolution Q) : centralizer (Q : Set G) :=
      ⟨x.val * t.val, by
        intro a ha
        symm
        apply mul_inv_eq_iff_eq_mul.mp
        calc
          (x.val*t.val)*a*(x.val*t.val)⁻¹ = x.val*(t.val*a*t.val⁻¹)*x.val⁻¹ := by group
          _ = x.val*a⁻¹*x.val⁻¹ := by rw [ht a ha]
          _ = a := (noncentralizing_normalizer_involution_inverts Q hQ x _ (Q.inv_mem ha)).trans (inv_inv a)⟩
    exact Nat.card_le_card_of_injective encode (fun _ _ he => Subtype.ext (mul_right_cancel (congrArg Subtype.val he)))
  · let : IsEmpty (NoncentralizingNormalizerInvolution Q) := not_nonempty_iff.mp hn
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- The involution centralizing a Sylow five supplies a small index or a marked conjugacy
class of 56 two-elements. -/
theorem marked_class (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 13440) (hns : ¬ Group.IsSolvable G) :
    (∃ H : Subgroup G, H.index = 16 ∨ H.index = 21) ∨
      ∃ t : G, orderOf t = 2 ∧ Nat.card (ConjClasses.mk t).carrier = 56 := by
  classical
  let P : Sylow 5 G := default
  have hP (Q : Sylow 5 G) : Nat.card Q = 5 := (sylow_card_index_of_card_eq_prime_pow_mul Q
    (a := 1) (k := 2688) hg (by decide)).1
  have hn := (SeedFourteen.order13440_sylow_three_five_seven_counts G hg hns).2.1
  have hcent := (primary_elements G hg hns).2 P
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 40 := by
    have hh := N.card_mul_index
    rw [← P.card_eq_index_normalizer,hn,hg] at hh
    omega
  obtain ⟨t,ht,htP,hlocal⟩ := order4320_unique_local_involution P (hP P) hcent
  let C := centralizer ({t} : Set G)
  let U := {Q : Sylow 5 G // t ∈ centralizer (Q : Set G)}
  let F := fixedBy (Sylow 5 G) t
  let A := {x : G // IsConj t x ∧ x ∈ N}
  have h := card_conjugate_relation_mul_card_centralizer
    (fun (x : G) (Q : Sylow 5 G) => x ∈ centralizer (Q : Set G)) order1040_centralizer_move t P
  rw [hlocal,one_mul,P.stabilizer_eq_normalizer] at h
  change Nat.card C = Nat.card U * Nat.card N at h
  rw [hN] at h
  have ha := card_sylow_modEq_one 5 C
  rw [← card_centralizing_sylows_eq t P htP] at ha
  change Nat.card U % 5 = 1 % 5 at ha
  have hprod := C.card_mul_index
  rw [hg,h,mul_assoc,Nat.mul_left_comm] at hprod
  have h336 : Nat.card U * C.index = 336 := by omega
  have hh : ∀ u ∈ (336 : ℕ).divisors, u % 5 = 1 → u = 1 ∨ u = 6 ∨ u = 16 ∨ u = 21 ∨ u = 56 ∨ u = 336 := by decide +kernel
  have hu := hh _ (Nat.mem_divisors.mpr ⟨⟨C.index,h336.symm⟩,by decide⟩) ha
  have hne : C ≠ ⊤ := by
    intro he
    have hc : t ∈ center G := mem_center_iff.mpr fun x => mem_centralizer_singleton_iff.mp (show x ∈ C from he ▸ mem_top x)
    let : (zpowers t).Normal := normal_of_le_center (zpowers_le.mpr hc)
    have hz := (Nat.card_zpowers t).trans ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (zpowers t) with hb|hb
    · rw [hb,card_bot] at hz; omega
    · rw [hb,card_top,hg] at hz; omega
  have h6 : 6 < C.index := by
    by_contra! hle
    have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal C.normalCore).resolve_right
      (fun he => hne (top_le_iff.mp (he ▸ C.normalCore_le)))
    have hd := card_core_quotient_dvd_factorial C
    rw [← Subgroup.index_eq_card,hcore,index_bot,hg] at hd
    exact (by decide : ¬ 13440 ∣ (6 : ℕ).factorial) (hd.trans (Nat.factorial_dvd_factorial hle))
  rcases hu with hu|hu|hu|hu|hu|hu
  · have hm := simple_involution_card_fixedBy_modEq_four (X := Sylow 5 G) (hg ▸ (by decide)) (ht ▸ pow_orderOf_eq_one t)
    have hp := card_fixedBy_sylow_modEq_one_of_centralizes P (hP P) htP
    change Nat.card F % 5 = 1 % 5 at hp
    change Nat.card F % 4 = Nat.card (Sylow 5 G) % 4 at hm
    rw [hn] at hm
    have hi := card_sylow_fixedBy_mul_normalizer t P
    change Nat.card A * Nat.card C = Nat.card F * Nat.card N at hi
    rw [h,hu,hN] at hi
    let T := {x : G // IsConj t x ∧ x ∈ centralizer (P : Set G)}
    let encode (x : A) : T ⊕ NoncentralizingNormalizerInvolution P.toSubgroup :=
      if hc : x.val ∈ centralizer (P : Set G) then .inl ⟨x.val,x.property.1,hc⟩
      else .inr ⟨x.val,(order1040_conj_orderOf x.property.1).trans ht,x.property.2,hc⟩
    have decode (x : A) : Sum.elim (fun a : T => a.val) (fun a : NoncentralizingNormalizerInvolution P.toSubgroup => a.val) (encode x) = x.val := by
      dsimp [encode]
      split <;> rfl
    have hinj : Function.Injective encode := fun x y he => Subtype.ext ((decode x).symm.trans (he ▸ decode y))
    have hcard := Nat.card_le_card_of_injective encode hinj
    rw [Nat.card_sum,show Nat.card T = 1 from hlocal] at hcard
    have h10 : Nat.card (NoncentralizingNormalizerInvolution P.toSubgroup) ≤ 10 := (inverting_le _ (hP P)).trans_eq hcent
    omega
  · refine Or.inr ⟨t,ht,?_⟩
    have hc := ConjClasses.nat_card_carrier_mul_card_centralizer t
    change Nat.card (ConjClasses.mk t).carrier * Nat.card C = Nat.card G at hc
    rw [h,hu,hg] at hc
    omega
  · exact Or.inl ⟨C,Or.inr (by rw [hu] at h336; omega)⟩
  · exact Or.inl ⟨C,Or.inl (by rw [hu] at h336; omega)⟩
  · rw [hu] at h336; omega
  · rw [hu] at h336; omega

end Erdos1160.Order13440
