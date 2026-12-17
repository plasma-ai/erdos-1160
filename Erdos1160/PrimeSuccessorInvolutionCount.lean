module

public import Erdos1160.EvenPrimeSuccessorSylowNormalizer
public import Erdos1160.SylowMarkedTwoGenerators
public import Erdos1160.PrimeOrderPermutationInventory
import all Erdos1160.SimplePrimeGenerationRank
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup Equiv Finset

namespace Erdos1160.SeedFourteen

/-- A full even point stabilizer and one involution specify a simple group in its
action on the p+1 Sylow subgroups. -/
theorem simple_le_involutions_of_full_even_normalizer {n p a h : ℕ} (hp : p.Prime)
    (hn : 2 < n) (h2 : 2 ∣ n) (he : n = p * a) (hna : ¬ p ∣ a)
    (hfac : (p + 1).factorial.factorization p = 1) (hh : n / (p + 1) = h)
    (hmax : h * 2 = p * (p - 1))
    (ht : ∀ r ∈ a.divisors, primeSylowIncidenceConditions 3 n p r → r = p + 1)
    (hgen : ∀ b ∈ n.divisors, h ∣ b → h < b → b < n →
      (n / b ≤ 32 → n ∣ (n / b).factorial) → False) :
    gWith (fun G => IsSimpleGroup G) n ≤ Nat.card {z : Perm (Fin (p + 1)) // orderOf z = 2} := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let D := Fin (p + 1)
  let : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp (by change 1 < Nat.card (Fin _); rw [Nat.card_fin]; have := hp.pos; omega)
  let A := Perm D
  let Q : Sylow p A := default
  let N := normalizer (Q : Set A)
  let s := Perm.sign.comp N.subtype
  let B := s.ker.map N.subtype
  let X := {z : A // orderOf z = 2}
  let model (z : X) := cls (FiniteGrp.of ↥(B ⊔ zpowers z.val))
  have hsub : classesWith (fun G => IsSimpleGroup G) n ⊆ Set.range model := by
    rintro _ ⟨G,⟨hG,hs⟩,rfl⟩
    let : IsSimpleGroup G := hs
    have hns : ¬ Group.IsSolvable G := by
      intro hv
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hv)
      have hv := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ h2)
      rw [hG] at hv
      omega
    let P : Sylow p G := default
    obtain ⟨hP,hN,hr,hcond⟩ := actual_incidence_conditions 3 hn hG he hna hns P
    have hc := ht _ hr hcond
    let H := normalizer (P : Set G)
    have hH : Nat.card H = h := (hc ▸ hN).trans hh
    have hi : H.index = p + 1 := P.card_eq_index_normalizer.symm.trans hc
    have hne : H ≠ ⊤ := by intro htop; rw [htop,index_top] at hi; have := hp.pos; omega
    obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index H hne hi
    let C := P.toSubgroup.map f
    have hC : Nat.card C = p := (card_map_of_injective hf).trans hP
    let U : Sylow p A := Sylow.ofCard C (by rw [Nat.card_perm,Nat.card_fin,hfac,pow_one,hC])
    obtain ⟨v,hv⟩ := MulAction.exists_smul_eq A U Q
    let j := (MulAut.conj v).toMonoidHom.comp f
    have hj : Function.Injective j := (MulAut.conj v).injective.comp hf
    have hm : P.toSubgroup.map j = Q.toSubgroup := by
      rw [← hv]
      change P.toSubgroup.map ((MulAut.conj v).toMonoidHom.comp f) = C.map (MulAut.conj v).toMonoidHom
      exact (Subgroup.map_map _ _ _).symm
    have hQA : Q.toSubgroup ≤ alternatingGroup D := by
      rw [← hm]
      rintro _ ⟨g,_,rfl⟩
      exact Perm.mem_alternatingGroup.mpr (sign_eq_one_of_simple_of_two_lt_card (hG ▸ hn) j g)
    let S := H.map j
    have hSN : S ≤ N := by
      change H.map j ≤ normalizer (Q.toSubgroup : Set A)
      rw [← hm]
      exact le_normalizer_map j
    have hSk : S.subgroupOf N ≤ s.ker := by
      intro y hy
      obtain ⟨g,_,he⟩ := (show (y : A) ∈ S from hy)
      apply MonoidHom.mem_ker.mpr
      change Perm.sign (y : A) = 1
      rw [← he]
      exact sign_eq_one_of_simple_of_two_lt_card (hG ▸ hn) j g
    have htwo := even_normalizer_card_mul_two_dvd_of_sylow Q hQA
    change Nat.card s.ker * 2 = Nat.card N at htwo
    have hQ : Nat.card Q = p := (hm ▸ card_map_of_injective hj).trans hP
    have hnD := card_normalizer_prime_perm_succ_dvd hp (show Fintype.card D = p + 1 from Fintype.card_fin _) Q.toSubgroup hQ
    have hNF := Nat.le_of_dvd (Nat.mul_pos hp.pos (by have := hp.two_le; omega)) hnD
    change Nat.card N ≤ _ at hNF
    have hSc : Nat.card (S.subgroupOf N) = h :=
      (Nat.card_congr (subgroupOfEquivOfLe hSN).toEquiv).trans ((card_map_of_injective hj).trans hH)
    have hEq : S.subgroupOf N = s.ker := eq_of_le_of_card_ge hSk (by rw [hSc];omega)
    have hmark : H.map j = B := by
      change S = s.ker.map N.subtype
      rw [← hEq, map_subgroupOf_eq_of_le hSN]
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ h2)
    obtain ⟨y,hy,hyH⟩ := prime_order_outside Nat.prime_two u hu H hne
    let L := H ⊔ zpowers y
    have htop : L = ⊤ := by
      by_contra hL
      have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal L.normalCore).resolve_right
        (fun he => hL (top_le_iff.mp (he ▸ L.normalCore_le)))
      let g := MulAction.toPermHom G (G ⧸ L)
      have hgi : Function.Injective g := (MonoidHom.ker_eq_bot_iff g).mp (L.normalCore_eq_ker.symm.trans hcore)
      have hfd := Subgroup.card_dvd_of_injective g hgi
      rw [Nat.card_perm,← L.index_eq_card,L.index_eq_card_div,hG] at hfd
      have hl : H < L := lt_of_le_of_ne le_sup_left (fun he => hyH (he ▸
        (show y ∈ L from (show zpowers y ≤ L from le_sup_right) (mem_zpowers y))))
      have hd := hG ▸ L.card_subgroup_dvd_card
      exact hgen _ (Nat.mem_divisors.mpr ⟨hd,by omega⟩)
        (hH ▸ card_dvd_of_le hl.le) (hH ▸ Subgroup.card_lt_of_lt hl)
        ((Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hL)).trans_eq (card_top.trans hG)) (fun _ => hfd)
    let z : X := ⟨j y,(orderOf_injective j hj y).trans hy⟩
    have he := congrArg (fun K : Subgroup G => K.map j) htop
    change (H ⊔ zpowers y).map j = (⊤ : Subgroup G).map j at he
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,← MonoidHom.range_eq_map,hmark] at he
    exact ⟨z,((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr he.symm)⟩).symm⟩
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ Nat.card X := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective

end Erdos1160.SeedFourteen
