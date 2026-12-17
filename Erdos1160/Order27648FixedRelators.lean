module

public import Erdos1160.Order6912Structure
public import Erdos1160.SemidirectFixedRelatorCount
import all Erdos1160.SemidirectExactSylowBound
import Erdos1160.SemidirectPrimePowerNormalizer
import Erdos1160.SemidirectSylowAction
import Erdos1160.NormalAbelianHallCount
import Erdos1160.OrderNineBinaryCommonFixed

@[expose] public section

namespace Erdos1160

private theorem faithful_lift_of_no_normal_ternary {N H B : Type} [Group N] [Finite N]
    [Group H] [Finite H] [Group B] [Finite B] {E : FiniteGrp.{0}} {φ : B →* MulAut H}
    (S : GroupExtension N E (H ⋊[φ] B)) (α : H →* E)
    (hα : ∀ h, S.rightHom (α h) = SemidirectProduct.inl h)
    {r : ℕ} (hN : Nat.card N = 2 ^ r) (hH : Nat.card H = 27) (ho : ¬ HasNormalTernarySubgroup E) :
    Function.Injective (S.conjAct.comp α) := by
  let f := S.conjAct.comp α
  let K := S.rightHom.ker
  let U := (SemidirectProduct.inl (φ := φ)).range
  let W := U.comap S.rightHom
  let : U.Normal := by
    change (SemidirectProduct.inl (φ := φ)).range.Normal
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  let : W.Normal := Subgroup.normal_comap S.rightHom
  have hK : IsPGroup 2 K := by
    rw [show K = S.inl.range from S.range_inl_eq_ker_rightHom.symm]
    exact (IsPGroup.of_card hN).of_surjective S.inl.rangeRestrict S.inl.rangeRestrict_surjective
  have hKW : K ≤ W := fun x hx => by
    change S.rightHom x ∈ U
    exact (MonoidHom.mem_ker.mp hx) ▸ U.one_mem
  have hidx : K.relIndex W = 3 ^ 3 := by
    change S.rightHom.ker.relIndex (U.comap S.rightHom) = _
    rw [Subgroup.relIndex_ker, Subgroup.map_comap_eq_self_of_surjective S.rightHom_surjective]
    exact (Nat.card_congr (MonoidHom.ofInjective (SemidirectProduct.inl_injective (φ := φ))).toEquiv).symm.trans hH
  have hi : Function.Injective α := by
    intro x y h
    apply SemidirectProduct.inl_injective (φ := φ)
    simpa only [hα] using congrArg S.rightHom h
  by_contra h
  have hn : f.ker ≠ ⊥ := fun hbot => h ((MonoidHom.ker_eq_bot_iff f).mp hbot)
  obtain ⟨a,ha⟩ := ((IsPGroup.of_card (p := 3) (n := 3) hH).to_subgroup f.ker).exists_card_eq
  have hapos : 0 < a := by
    by_contra! hzero
    exact hn (f.ker.eq_bot_of_card_eq (ha.trans (by rw [show a = 0 by omega,pow_zero])))
  have hle : f.ker.map α ≤ W ⊓ Subgroup.centralizer (K : Set E) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨x,(hα x).symm⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro y hy
    have hy' : y ∈ S.inl.range := by rw [S.range_inl_eq_ker_rightHom]; exact hy
    obtain ⟨n,rfl⟩ := hy'
    have hact : S.conjAct (α x) = 1 := MonoidHom.mem_ker.mp hx
    have hc := S.inl_conjAct_comm (e := α x) (n := n)
    rw [hact, MulAut.one_apply] at hc
    exact (mul_inv_eq_iff_eq_mul.mp hc.symm).symm
  have hdiv : 3 ∣ Nat.card (W ⊓ Subgroup.centralizer (K : Set E) : Subgroup E) := by
    refine Dvd.dvd.trans ?_ (Subgroup.card_dvd_of_le hle)
    rw [Subgroup.card_map_of_injective hi, ha]
    exact dvd_pow_self _ hapos.ne'
  obtain ⟨L, hL, _, hd, h27⟩ := exists_normal_odd_subgroup_of_dvd_card_preimage_centralizer
    K W hKW hK hidx (by decide : 3 ≠ 2) hdiv
  have hc : Nat.card L = 3 ∨ Nat.card L = 9 ∨ Nat.card L = 27 := by
    obtain ⟨i, hi3, he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h27
    have hn : i ≠ 0 := by rintro rfl; rw [he, pow_zero] at hd; norm_num at hd
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> norm_num [he]
  exact ho ⟨L,hL,hc⟩

variable {H B : Type} [Group H] [Finite H] [Group B] [Finite B]
variable {r u d : ℕ}

/-- Each triangular relation takes a value fixed by a faithful order-nine subgroup. -/
theorem order27648_fixed_semidirect_le
    (N : Type) [Group N] [Finite N] (φ : B →* MulAut H)
    (hN : Nat.card N = 2 ^ r) (hH : Nat.card H = 27) (hB : Nat.card B = 2 ^ u)
    (hd : Group.rank B ≤ d) {M : ℕ} (hM : 0 < M) (hr : 4 ≤ r)
    (hS : ∀ S : Sylow 3 (MulAut N), Nat.card S ≤ M) :
    gWith (fun E => ¬ HasNormalTernarySubgroup E ∧ Nonempty (GroupExtension N E (H ⋊[φ] B)))
      (Nat.card N * Nat.card (H ⋊[φ] B)) ≤
        M ^ 3 * 2 ^ (d * r.choose 2) * (2 ^ (r - 4)) ^ (u + 1).choose 2 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let R : Sylow 3 (MulAut N) := default
  let A (a : H →* MulAut N) : Prop := a.range ≤ R.toSubgroup
  let U (a : H →* MulAut N) : Subgroup (MulAut N) := normalizerSylowTwo a.range
  obtain ⟨Y, hY, hgen⟩ := Group.rank_spec B
  let z : Y → B := Subtype.val
  have hz : Subgroup.closure (Set.range z) = ⊤ := by
    change Subgroup.closure (Set.range (Subtype.val : Y → B)) = ⊤
    rw [Subtype.range_val, hgen]
  have hNH : (Nat.card N).Coprime 3 := by
    rw [hN]
    exact (by decide : Nat.Coprime 2 3).pow_left r
  have hHpg : IsPGroup 3 H := IsPGroup.of_card (n := 3) hH
  have hBpg : IsPGroup 2 B := IsPGroup.of_card hB
  have hcardY : Nat.card Y = Group.rank B := by simpa [Nat.card_eq_fintype_card] using hY
  have hOdd : Nat.card {f : H →* MulAut N // f.range ≤ R.toSubgroup} ≤ M ^ 3 := by
    let : Finite (H →* R) :=
      Finite.of_injective (fun f : H →* R => (f : H → R)) DFunLike.coe_injective
    let X := {f : H →* MulAut N // f.range ≤ R.toSubgroup}
    let restrict (f : X) : H →* R := f.val.codRestrict R.toSubgroup fun h => f.property ⟨h, rfl⟩
    have hinj : Function.Injective restrict := by
      intro f g hfg
      apply Subtype.ext
      apply MonoidHom.ext
      intro x
      exact congrArg (fun f : H →* R => (f x : MulAut N)) hfg
    calc
      Nat.card X ≤ Nat.card (H →* R) := Nat.card_le_card_of_injective restrict hinj
      _ ≤ Nat.card R ^ Group.rank H := card_monoidHom_le_pow_rank
      _ ≤ M ^ 3 := (Nat.pow_le_pow_left (hS R) _).trans
        (Nat.pow_le_pow_right hM (rank_le_of_card_prime_pow H Nat.prime_three (a := 3) hH))
  have hActions : Nat.card {a : (H →* MulAut N) × (Y → MulAut N) //
      A a.1 ∧ ∀ i, a.2 i ∈ U a.1} ≤ M ^ 3 * 2 ^ (d * r.choose 2) := by
    let : Finite (H →* MulAut N) :=
      Finite.of_injective (fun a : H →* MulAut N => (a : H → MulAut N)) DFunLike.coe_injective
    let X := {a : (H →* MulAut N) × (Y → MulAut N) // a.1.range ≤ R.toSubgroup ∧
      ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range}
    let F := {f : H →* MulAut N // f.range ≤ R.toSubgroup}
    let : Fintype F := Fintype.ofFinite F
    let Z (f : F) := normalizerSylowTwo f.val.range
    let encode (a : X) : Σ f : F, Y → Z f :=
      ⟨⟨a.val.1, a.property.1⟩, fun i => ⟨a.val.2 i, a.property.2 i⟩⟩
    have hinj : Function.Injective encode := by
      intro a b hab
      apply Subtype.ext
      let forget (c : Σ f : F, Y → Z f) : (H →* MulAut N) × (Y → MulAut N) :=
        (c.1.val, fun i => (c.2 i).val)
      exact congrArg forget hab
    calc
      Nat.card X ≤ Nat.card (Σ f : F, Y → Z f) := Nat.card_le_card_of_injective encode hinj
      _ = ∑ f : F, Nat.card (Y → Z f) := Nat.card_sigma
      _ ≤ ∑ _ : F, 2 ^ (Nat.card Y * r.choose 2) := by
        refine Finset.sum_le_sum fun f _ => ?_
        rw [Nat.card_fun, mul_comm (Nat.card Y), pow_mul]
        exact Nat.pow_le_pow_left (card_normalizerSylowTwo_mulAut_le N hN f.val.range) _
      _ = Nat.card F * 2 ^ (Nat.card Y * r.choose 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card, Nat.cast_id]
      _ ≤ M ^ 3 * 2 ^ (d * r.choose 2) := by
        rw [hcardY]
        exact Nat.mul_le_mul hOdd (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hd))
  let Active (a : (H →* MulAut N) × (Y → MulAut N)) := A a.1 ∧ (∀ i, a.2 i ∈ U a.1) ∧ Function.Injective a.1
  have hActive : Nat.card {a // Active a} ≤ M ^ 3 * 2 ^ (d * r.choose 2) := by
    let : Finite (H →* MulAut N) := Finite.of_injective (fun a : H →* MulAut N => (a : H → MulAut N)) DFunLike.coe_injective
    exact (Nat.card_le_card_of_injective
      (fun a : {a // Active a} => (⟨a.val, a.property.1, a.property.2.1⟩ :
        {a : (H →* MulAut N) × (Y → MulAut N) // A a.1 ∧ ∀ i, a.2 i ∈ U a.1}))
      (fun _ _ he => Subtype.ext (congrArg (fun z : {a : (H →* MulAut N) × (Y → MulAut N) // A a.1 ∧ ∀ i, a.2 i ∈ U a.1} => z.val) he))).trans hActions
  have hfix (a) (ha : Active a) : Nat.card {x : N // ∀ h : H, a.1 h x = x} ≤ 2 ^ (r - 4) := by
    obtain ⟨J,hJ⟩ := Sylow.exists_subgroup_card_pow_prime (G := H) 3 (n := 2) (by rw [hH]; decide)
    let f := a.1.comp J.subtype
    have h := sixteen_mul_card_common_fixed_le (IsPGroup.of_card hN) hJ f (ha.2.2.comp J.subtype_injective)
    let j (x : {x : N // ∀ h : H, a.1 h x = x}) : {x : N // ∀ z : J, f z x = x} :=
      ⟨x.val, fun z => x.property z⟩
    refine Nat.le_of_mul_le_mul_left (c := 16) ?_ (by decide)
    exact ((Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective j
      (fun _ _ he => Subtype.ext (congrArg (fun v : {x : N // ∀ z : J, f z x = x} => v.val) he)))).trans h).trans_eq (by
      rw [hN, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.add_sub_of_le hr])
  apply gWith_semidirect_le_of_fixed_relator_cover φ z hz hB (fun E => ¬ HasNormalTernarySubgroup E)
    Active hfix hActive
  intro E S ho
  obtain ⟨D, L, hL, hLN, _, hLift⟩ :=
    GroupExtension.exists_semidirectSection_with_complementLift_in_two_subgroup_of_odd_pGroup
      (S := S) hNH hHpg hBpg
  let l := D.complementLift ∘ z
  obtain ⟨e, he, hl⟩ := exists_changeKernel_sylow_actions S D.normalLift L l hHpg hL hLN
    (fun i => hLift (z i)) R
  exact ⟨changeKernel e S, D.normalLift, l, D.normalLift_rightHom,
    (fun i => D.complementLift_rightHom (z i)), (fun i => D.commute (z i)), he, hl,
    faithful_lift_of_no_normal_ternary (changeKernel e S) D.normalLift D.normalLift_rightHom hN hH ho⟩

end Erdos1160
