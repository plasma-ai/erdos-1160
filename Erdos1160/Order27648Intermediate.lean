module

public import Erdos1160.OddPartTwentySevenNonnormalCount
import all Erdos1160.BinaryCharacteristicAutomorphism
import Erdos1160.CharacteristicAutomorphismKernelRank
import Erdos1160.Order9216CoreCount
import Erdos1160.FrattiniSylowThree
import Erdos1160.DihedralBinaryKernelCount

@[expose] public section

namespace Erdos1160

private theorem characteristic_action_bound {X : Type} [Group X] [Finite X]
    (K : Subgroup X) [K.Characteristic] (S : Sylow 3 (MulAut X)) (A B C : ℕ)
    (hker : Nat.card ((characteristicSubgroupQuotientMulAut K).domRestrict S.toSubgroup).ker ≤ A)
    (hB : ∀ U : Sylow 3 (MulAut K), Nat.card U ≤ B)
    (hC : ∀ U : Sylow 3 (MulAut (X ⧸ K)), Nat.card U ≤ C) : Nat.card S ≤ A * (B * C) := by
  let : Finite (MulAut K) := Finite.of_injective (fun a : MulAut K => (a : K → K)) DFunLike.coe_injective
  let : Finite (MulAut (X ⧸ K)) := Finite.of_injective
    (fun a : MulAut (X ⧸ K) => (a : (X ⧸ K) → X ⧸ K)) DFunLike.coe_injective
  let g := (characteristicSubgroupQuotientMulAut K).domRestrict S.toSubgroup
  let a := (MonoidHom.fst _ _).comp g
  let b := (MonoidHom.snd _ _).comp g
  obtain ⟨U,hU⟩ := (S.isPGroup'.of_surjective a.rangeRestrict a.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨V,hV⟩ := (S.isPGroup'.of_surjective b.rangeRestrict b.rangeRestrict_surjective).exists_le_sylow
  let pair (x : g.range) : U × V := (⟨x.val.1, hU (by obtain ⟨y,hy⟩ := x.property; exact ⟨y,congrArg Prod.fst hy⟩)⟩,
    ⟨x.val.2, hV (by obtain ⟨y,hy⟩ := x.property; exact ⟨y,congrArg Prod.snd hy⟩)⟩)
  have hpair : Function.Injective pair := by
    intro x y he
    exact Subtype.ext (Prod.ext (congrArg (fun q : U × V => q.1.val) he) (congrArg (fun q : U × V => q.2.val) he))
  rw [← Subgroup.card_ker_mul_card_range g]
  refine Nat.mul_le_mul hker ((Nat.card_le_card_of_injective pair hpair).trans ?_)
  rw [Nat.card_prod]
  exact Nat.mul_le_mul (hB U) (hC V)

private theorem card_aut_seventy_two (Q : FiniteGrp.{0}) (hs : HasRankTwoSeventyTwoSplit Q) :
    ∀ S : Sylow 3 (MulAut Q), Nat.card S ≤ 729 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hQ := card_of_hasRankTwoSeventyTwoSplit hs
  obtain ⟨D, B, φ, hD, hB, hr, ⟨e⟩⟩ := hs
  let f := (SemidirectProduct.rightHom (φ := φ)).comp e.toMonoidHom
  have hf : Function.Surjective f := SemidirectProduct.rightHom_surjective.comp e.surjective
  let K := f.ker
  let v : Q ⧸ K ≃* B := QuotientGroup.quotientKerEquivOfSurjective f hf
  have hK : Nat.card K = 9 := by
    have h := Subgroup.card_ker_mul_card_of_surjective hf
    change Nat.card f.ker = 9
    rw [hB, hQ] at h
    omega
  let R : Sylow 3 Q := default
  have hle : K ≤ R.toSubgroup := (IsPGroup.of_card (p := 3) (n := 2) hK).le_sylow_of_normal R
  have hR : Nat.card R = 9 := (sylow_card_index_of_card_eq_prime_pow_mul R
    (a := 2) (k := 8) hQ (by decide)).1
  have heq : K = R.toSubgroup := Subgroup.eq_of_le_of_card_ge hle (hR.trans hK.symm).le
  let : K.Characteristic := heq ▸ R.characteristic_of_normal (heq ▸ inferInstanceAs K.Normal)
  let g := characteristicSubgroupQuotientMulAut K
  have hqrank := (Group.rank_congr v).trans_le hr
  have hker := card_ker_characteristicSubgroupQuotientMulAut_le_pow_rank K
  rw [hK] at hker
  intro S
  apply characteristic_action_bound K S 81 3 3
  · change Nat.card (g.domRestrict S.toSubgroup).ker ≤ _
    rw [MonoidHom.ker_domRestrict]
    let j (x : g.ker.subgroupOf S.toSubgroup) : g.ker := ⟨x.val.val,x.property⟩
    exact (Nat.card_le_card_of_injective j (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun x : g.ker => x.val) he)))).trans
      (hker.trans (Nat.pow_le_pow_right (by decide) hqrank))
  · intro U
    exact card_sylow_mulAut_prime_pow_le_choose_two (p := 3) (r := 2) hK U
  · intro U
    have hh : Nat.card (Q ⧸ K) = 2 ^ 3 := (Nat.card_congr v.toEquiv).trans hB
    have hd := card_sylow_three_mulAut_dvd_three_pow_frattini (IsPGroup.of_card hh) U
    have hw : ∀ d : Fin 3, 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) ≤ 3 := by decide +kernel
    exact (Nat.le_of_dvd (by positivity) hd).trans (hw ⟨_, Nat.lt_succ_of_le hqrank⟩)

/-- The quotient of order 216 gives a split extension of a group of order 9216 by order three. -/
theorem order27648_intermediate_le :
    gWith (OddPartTwentySevenIntermediate 7) 27648 ≤
      327090644018971570560842105618432000 * (81 * 729) := by
  let P := HasCharacteristicBinaryCoreSeventyTwoSplit 7
  have h := gWith_cyclicThree_split_classes_le_of_sylow_bound P 9216 27648 (81 * 729) (by
    intro L _ hL S
    obtain ⟨K, hn, hK, hs⟩ := hL
    let : K.Characteristic := hn
    apply characteristic_action_bound K S 1 81 729
    · let f := characteristicSubgroupQuotientMulAut K
      have hk := isPGroup_ker_characteristicSubgroupQuotientMulAut K (IsPGroup.of_card hK)
      have he : (f.domRestrict S.toSubgroup).ker = ⊥ := by
        rw [MonoidHom.ker_domRestrict, Subgroup.subgroupOf_eq_bot]
        exact IsPGroup.disjoint_of_ne 2 3 (by decide) _ _ hk S.isPGroup'
      rw [he, Subgroup.card_bot]
    · intro A
      have hcard := card_sylow_three_mulAut_dvd_three_pow_frattini (IsPGroup.of_card hK) A
      have hr := rank_le_of_card_two_pow K hK
      have hh : ∀ d : Fin 8, 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) ≤ 81 := by decide +kernel
      exact (Nat.le_of_dvd (by positivity) hcard).trans (hh ⟨_, Nat.lt_succ_of_le hr⟩)
    · exact card_aut_seventy_two (FiniteGrp.of (L ⧸ K)) hs)
  exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.2 :
    ∀ G : FiniteGrp.{0}, Nat.card G = 27648 → OddPartTwentySevenIntermediate 7 G → _) ).trans
    (h.trans (Nat.mul_le_mul_right _ ((Set.ncard_le_ncard (Set.image_mono fun _ h => h.1)
      (classes_finite _)).trans order9216_count_le)))

end Erdos1160
