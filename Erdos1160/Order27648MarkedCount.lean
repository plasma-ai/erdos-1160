module

public import Erdos1160.Order27648AffineQuotient
import all Erdos1160.FixedSylowQuotientCount
import all Erdos1160.FixedSylowExtensionFiber
import all Erdos1160.RelativeSylowExtensionCover
import Erdos1160.RestrictedKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.FrattiniSylowThree
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.NormalAbelianHallCount
import Erdos1160.Order1024ClassBound
import Erdos1160.Order1024RankBudget
import Erdos1160.Order1024RankEightNoncentralFrattini
import Erdos1160.CentralFrattiniRankCount
import Erdos1160.RankKernelCount
import Erdos1160.TernaryFrattiniRank

@[expose] public section

namespace Erdos1160

private theorem marked_sylow_rank_le
    (A Q : Type) [Group A] [Finite A] [Group Q] [Finite Q]
    {a u q : ℕ} (hA : Nat.card A = 2 ^ a) (hQ : Nat.card Q = 2 ^ u * q)
    (hq : Odd q) (hu : u ≤ a) {B : ℕ}
    (hB : ∀ (N : FiniteGrp.{0}), Nat.card N = 2 ^ (a - u) →
      ∀ (P : Sylow 2 Q) {E₀ : Type} [Group E₀] (R : GroupExtension N E₀ P),
        gWith (fun E => ∃ S : GroupExtension N E Q, Nonempty ((S.restrict P).Equiv R))
          (Nat.card N * Nat.card Q) ≤ B) :
    gWith (fun E => ∃ g : E →* Q, Function.Surjective g ∧
      ∃ T : Sylow 2 E, Nonempty (A ≃* T)) (2 ^ a * q) ≤ 2 ^ (Group.rank A * u) * B := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Q := default
  let I := {f : A →* P // Function.Surjective f}
  let : Finite (A →* P) :=
    Finite.of_injective (fun f : A →* P => (f : A → P)) DFunLike.coe_injective
  let : Fintype I := Fintype.ofFinite I
  let C (i : I) (E : FiniteGrp.{0}) := ∃ S : GroupExtension i.val.ker E Q,
    Nonempty ((S.restrict (P : Subgroup Q)).Equiv (extensionByKernel i.val i.property))
  have hP : Nat.card P = 2 ^ u :=
    (sylow_card_index_of_card_eq_prime_pow_mul P hQ hq.not_two_dvd_nat).1
  have hpow : 2 ^ (a - u) * 2 ^ u = 2 ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hu]
  have horder : 2 ^ (a - u) * Nat.card Q = 2 ^ a * q := by
    rw [hQ, ← mul_assoc, hpow]
  have hcount (i : I) : gWith (C i) (2 ^ a * q) ≤ B := by
    have hker : Nat.card i.val.ker = 2 ^ (a - u) := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < (2 : ℕ) ^ u by positivity)
      have h := Subgroup.card_ker_mul_card_of_surjective i.property
      rw [hA, hP] at h
      exact h.trans hpow.symm
    have h := hB (FiniteGrp.of i.val.ker) hker P (extensionByKernel i.val i.property)
    rw [show Nat.card (FiniteGrp.of i.val.ker) = 2 ^ (a - u) from hker, horder] at h
    exact h
  have hI : Nat.card I ≤ 2 ^ (Group.rank A * u) := calc
    _ ≤ Nat.card (A →* P) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ Nat.card P ^ Group.rank A := card_monoidHom_le_pow_rank
    _ = _ := by rw [hP, ← pow_mul, mul_comm]
  calc
    _ ≤ ∑ i : I, gWith (C i) (2 ^ a * q) := by
      apply Higman.gWith_le_sum_of_order_cover C
      rintro E hE ⟨g, hg, T, ⟨i⟩⟩
      have hker : Nat.card g.ker = 2 ^ (a - u) :=
        Nat.eq_of_mul_eq_mul_right Nat.card_pos
          ((Subgroup.card_ker_mul_card_of_surjective hg).trans (hE.trans horder.symm))
      let U := P.comapOfKerIsPGroup g (IsPGroup.of_card hker) (by
        rw [g.range_eq_top_of_surjective hg]
        exact le_top)
      let e : A ≃* (P : Subgroup Q).comap g := i.trans (T.equiv U)
      let p := quotientOnPreimage g (P : Subgroup Q)
      let f := p.comp e.toMonoidHom
      have hf : Function.Surjective f := (quotientOnPreimage_surjective hg _).comp e.surjective
      let k : f.ker ≃* g.ker := (RelativeSylowExtension.changeLeftKer (f := p) e).trans
        (quotientOnPreimageKerEquiv g (P : Subgroup Q))
      let S := changeKernel k (extensionByKernel g hg)
      let eR : (extensionByKernel f hf).Equiv (S.restrict (P : Subgroup Q)) :=
        { __ := e
          inl_comm := by
            funext x
            apply Subtype.ext
            rfl
          rightHom_comm := rfl }
      exact ⟨⟨f, hf⟩, S, ⟨eR.symm⟩⟩
    _ ≤ ∑ _ : I, B := Finset.sum_le_sum fun i _ => hcount i
    _ = Nat.card I * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hI

local instance : Finite Order27648Affine :=
  Nat.finite_of_card_ne_zero (order27648_affine_card ▸ (by decide : 432 ≠ 0))

private theorem affine_sylow_rank (H : Sylow 3 Order27648Affine) :
    Group.rank H ≤ 2 := by
  let I := (SemidirectProduct.inl (φ := MonoidHom.id (MulAut Order27648Plane))).range
  let : I.Normal := by
    unfold I
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hI : Nat.card I = 9 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective (SemidirectProduct.inl_injective
      (φ := MonoidHom.id (MulAut Order27648Plane)))).toEquiv]
    change Nat.card (ZMod 3 × ZMod 3) = 9
    rw [Nat.card_prod, Nat.card_zmod]
  have hIH : I ≤ H.toSubgroup := (IsPGroup.of_card (p := 3) (n := 2) hI).le_sylow_of_normal H
  have hH : Nat.card H = 27 := (sylow_card_index_of_card_eq_prime_pow_mul H
    (a := 3) (k := 16) order27648_affine_card (by decide)).1
  apply rank_order_twenty_seven_le_two hH
  rintro ⟨e⟩
  have hle : H.toSubgroup ≤ I := by
    intro x hx
    have hr : x.right = 1 := by
      apply MulEquiv.ext
      intro z
      let y := SemidirectProduct.inl (φ := MonoidHom.id (MulAut Order27648Plane)) z
      have hy : y ∈ H.toSubgroup := hIH ⟨z,rfl⟩
      have hcomm : (⟨x,hx⟩ : H) * ⟨y,hy⟩ = ⟨y,hy⟩ * ⟨x,hx⟩ := by
        apply e.injective
        rw [map_mul,map_mul,mul_comm]
      have hh := congrArg (fun a : H => (a.val).left) hcomm
      change x.left * x.right z = z * x.left at hh
      exact mul_left_cancel (hh.trans (mul_comm z x.left))
    refine ⟨x.left, ?_⟩
    apply SemidirectProduct.ext
    · rfl
    · exact hr.symm
  have hcap := Subgroup.card_le_of_le hle
  change Nat.card H ≤ Nat.card I at hcap
  omega

private theorem marked_fiber_le {r M : ℕ}
    (hM : 0 < M)
    (hw : ∀ d : Fin (r + 1), 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) ≤ M)
    (N : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ r)
    (Q : Type) [Group Q] [Finite Q] (hQ : Nat.card Q = 432) (hRank : ∀ H : Sylow 3 Q, Group.rank H ≤ 2)
    (P : Sylow 2 Q) {E₀ : Type} [Group E₀] (R : GroupExtension N E₀ P) :
    gWith (fun E => ∃ S : GroupExtension N E Q, Nonempty ((S.restrict P).Equiv R))
      (Nat.card N * Nat.card Q) ≤ 2 ^ (r ^ 2) * M ^ 2 := by
  let A := MulAut N ⧸ innerRange N
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite A := Finite.of_surjective _ (QuotientGroup.mk'_surjective (innerRange N))
  let H : Sylow 3 Q := default
  let : Finite (H →* A) := Finite.of_injective (fun f : H →* A => (f : H → A)) DFunLike.coe_injective
  let U : Sylow 3 A := default
  have hH : Nat.card H = 27 := (sylow_card_index_of_card_eq_prime_pow_mul H (a := 3) (k := 16) hQ (by decide)).1
  have hP : Nat.card P = 16 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 27) hQ (by decide)).1
  have hgen : H.toSubgroup ⊔ P.toSubgroup = ⊤ := (Subgroup.isComplement'_of_coprime
    (H := H.toSubgroup) (K := P.toSubgroup) (by rw [hH, hP, hQ])
    (by rw [hH, hP]; decide)).sup_eq_top
  let π := QuotientGroup.mk' (innerRange N)
  obtain ⟨V, hV⟩ := Sylow.mapSurjective_surjective (QuotientGroup.mk'_surjective (innerRange N)) 3 U
  have hU : Nat.card U ≤ M := by
    have hm : U.toSubgroup = V.toSubgroup.map π := by rw [← hV, Sylow.coe_mapSurjective]
    change Nat.card U.toSubgroup ≤ _
    rw [hm]
    exact ((Nat.le_of_dvd Nat.card_pos (V.toSubgroup.card_map_dvd π)).trans
      (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
        (IsPGroup.of_card hN) V))).trans (hw ⟨_, Nat.lt_succ_of_le (rank_le_of_card_two_pow N hN)⟩)
  have hHom : Nat.card (H →* A) ≤ 2 ^ (r ^ 2) * M ^ 2 := by
    let : Finite (H →* U) := Finite.of_injective (fun φ : H →* U => (φ : H → U)) DFunLike.coe_injective
    let decode (z : A × (H →* U)) : H →* A :=
      (MulAut.conj z.1⁻¹).toMonoidHom.comp (U.toSubgroup.subtype.comp z.2)
    have hd : Function.Surjective decode := by
      intro φ
      obtain ⟨ψ, a, he⟩ := exists_conj_hom_into_sylow H.isPGroup' U φ
      refine ⟨(a,ψ), ?_⟩
      dsimp [decode]
      rw [he]
      ext x
      change a⁻¹ * (a * φ x * a⁻¹) * (a⁻¹)⁻¹ = φ x
      simp [mul_assoc]
    refine (Nat.card_le_card_of_surjective decode hd).trans ?_
    rw [Nat.card_prod]
    exact Nat.mul_le_mul (card_outer_le_two_pow_square N hN) (card_monoidHom_le_pow_rank.trans
      ((Nat.pow_le_pow_left hU _).trans (Nat.pow_le_pow_right hM
        (hRank H))))
  apply fixed_sylow_two_restrict_count_of_hom_bound N Q hN P R
  intro ρ
  let X := {φ : Q →* A // φ.comp P.toSubgroup.subtype = ρ}
  let f (φ : X) := φ.val.comp H.toSubgroup.subtype
  have hf : Function.Injective f := by
    intro φ ψ he
    apply Subtype.ext
    have hp := φ.property.trans ψ.property.symm
    have hle : H.toSubgroup ⊔ P.toSubgroup ≤ φ.val.eqLocus ψ.val :=
      sup_le (fun x hx => DFunLike.congr_fun he (⟨x,hx⟩ : H))
        (fun x hx => DFunLike.congr_fun hp (⟨x,hx⟩ : P))
    ext x
    exact hle (hgen ▸ Subgroup.mem_top x)
  exact (Nat.card_le_card_of_injective f hf).trans hHom

/-- A group in the exceptional order-432 branch maps onto the affine plane group. -/
def HasOrder27648AffineQuotient (E : FiniteGrp.{0}) : Prop :=
  ∃ f : E →* Order27648Affine, Function.Surjective f

private def rankFamily (k : Fin 5) (N : FiniteGrp.{0}) : Prop :=
  if k = 0 then Group.rank N ≤ 6 else Group.rank N = k.val + 6

private def rankCap : Fin 5 → ℕ :=
  ![2 ^ 60, 9035305195293553, 2 ^ 50 + 9902014432618568, 140737488355328, 1]

private theorem rank_cap (k : Fin 5) : gWith (rankFamily k) 1024 ≤ rankCap k := by
  fin_cases k
  · exact (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)).trans order1024_classes_le_two_pow60
  · exact order1024_rank_seven_classes_le
  · let F : Fin 2 → FiniteGrp.{0} → Prop := ![fun N => Group.rank N = 8 ∧ ¬ frattini N ≤ Subgroup.center N,
      fun N => frattini N ≤ Subgroup.center N]
    have h := Higman.gWith_le_sum_of_order_cover (P := fun N => Group.rank N = 8) F (n := 1024) (by
      intro N _ hr
      by_cases hc : frattini N ≤ Subgroup.center N
      · exact ⟨1,hc⟩
      · exact ⟨0,hr,hc⟩)
    rw [Fin.sum_univ_two] at h
    exact h.trans (Nat.add_le_add order1024_rank_eight_noncentral_frattini_classes_le
      order1024_central_frattini_classes_le)
  · exact (rank_two_group_classes_le 9 1).trans_eq (by decide +kernel)
  · exact (rank_two_group_classes_le 10 0).trans_eq (by decide +kernel)

private theorem affine_sum : gWith HasOrder27648AffineQuotient 27648 ≤
    (∑ k : Fin 5, rankCap k * (2 ^ ((k.val + 6) * 4) * (2 ^ 36 * 81 ^ 2))) := by
  let P (A E : FiniteGrp.{0}) := ∃ f : E →* Order27648Affine, Function.Surjective f ∧
    ∃ T : Sylow 2 E, Nonempty (A ≃* T)
  let F (k : Fin 5) (E : FiniteGrp.{0}) := ∃ A : FiniteGrp.{0}, Nat.card A = 1024 ∧ rankFamily k A ∧ P A E
  have h := Higman.gWith_le_sum_of_order_cover F (P := HasOrder27648AffineQuotient) (n := 27648) (by
    rintro E hE ⟨f, hf⟩
    let T : Sylow 2 E := default
    let A := FiniteGrp.of T
    have hA : Nat.card A = 1024 := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 10) (k := 27) hE (by decide)).1
    have hr := rank_le_of_card_two_pow A (a := 10) hA
    by_cases h6 : Group.rank A ≤ 6
    · exact ⟨0,A,hA,h6,f,hf,T,⟨MulEquiv.refl _⟩⟩
    · let k : Fin 5 := ⟨Group.rank A - 6, by omega⟩
      have hk : k ≠ 0 := by intro he; have hs := congrArg Fin.val he; dsimp [k] at hs; omega
      refine ⟨k,A,hA,?_,f,hf,T,⟨MulEquiv.refl _⟩⟩
      simp only [rankFamily, ite_eq_right hk]
      dsimp [k]
      omega)
  refine h.trans (Finset.sum_le_sum fun k _ => ?_)
  have hB (A : FiniteGrp.{0}) (hA : Nat.card A = 1024) (hr : rankFamily k A) :
      gWith (P A) 27648 ≤ 2 ^ ((k.val + 6) * 4) * (2 ^ 36 * 81 ^ 2) := by
    have hR : Group.rank A ≤ k.val + 6 := by
      unfold rankFamily at hr
      split at hr <;> omega
    refine (marked_sylow_rank_le A Order27648Affine (a := 10) (u := 4) (q := 27) hA
      order27648_affine_card (by decide) (by decide)
      (fun N hN T _ _ R => marked_fiber_le (by decide : 0 < 81) (by decide +kernel)
        N hN _ order27648_affine_card affine_sylow_rank T R)).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hR))
  exact (gWith_by_restricted_kernel_le (rankFamily k) P 1024 27648 _ (by
    rintro _ _ _ e ⟨f,hf,T,⟨u⟩⟩
    exact ⟨f,hf,T,⟨e.trans u⟩⟩) hB).trans (Nat.mul_le_mul_right _ (rank_cap k))

theorem order27648_affine_le : gWith HasOrder27648AffineQuotient 27648 ≤
    35530306684303297573200315011750166528000 := affine_sum.trans (by decide +kernel)

end Erdos1160
