module

public import Erdos1160.OddAbelianKernelPeeling
public import Erdos1160.BinaryCoreCentralizerLiftCost
import Erdos1160.ElementaryOddKernelQuotientCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OddParts
import all Erdos1160.OddHolomorphCensus
import all Erdos1160.FullIndexPrimeSylowCount
import Mathlib.Data.Nat.Choose.Basic

/-! # Sylow restriction for an arbitrary finite odd abelian kernel -/

@[expose] public section

namespace Erdos1160

def HasRankBoundedExtension (N Q : Type) [Group N] [Group Q] (R : ℕ) (E : FiniteGrp.{0}) : Prop :=
  Group.rank E ≤ R ∧ Nonempty (GroupExtension N E Q)

private theorem odd_dvd_complement {u n : ℕ} (hu : Odd u) (h : u ∣ n) : u ∣ oddPart n := by
  apply ((Nat.coprime_two_right.mpr hu).pow_right (n.factorization 2)).dvd_of_dvd_mul_left
  rwa [two_pow_mul_oddPart]

private theorem log_rank (A : Type) [Group A] [Finite A] {s : ℕ} (ha : Nat.card A≤2^s) :
    Group.rank A≤s := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  have hr := (rank_le_prime_factor_length A).trans (factors_le_log_bits Nat.card_pos)
  exact ((Nat.pow_le_pow_right (by decide) hr).trans (Nat.log2_self_le Nat.card_pos.ne')).trans ha

private theorem triangle_le_square (u : ℕ) : (u+1).choose 2 ≤ u^2 := by
  rw [Nat.choose_two_right,Nat.add_sub_cancel]
  have h : (u+1)*u ≤ 2*u^2 := by
    have h' : u ≤ u^2 := by cases u <;> nlinarith
    nlinarith
  omega

private theorem primary_le {A s R p : ℕ} (hA : 0<A) (hs : oddPart A ≤ 2^s)
    (hp : p.Prime) (hpo : p≠2) (N : Type) [CommGroup N] [Finite N] (hpN : IsPGroup p N)
    (Q : FiniteGrp.{0}) (hd : Nat.card N*Nat.card Q ∣ A) (hr : Group.rank Q≤R) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N*Nat.card Q) ≤
      Nat.card N^(s*R+s^2) := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p Q := default
  obtain ⟨v,hv⟩ := hpN.exists_card_eq
  have hodd : Odd (Nat.card N) := hv ▸ (hp.odd_of_ne_two hpo).pow
  have hN := Nat.le_of_dvd (odd_oddPart hA.ne').pos
    (odd_dvd_complement hodd ((dvd_mul_right ..).trans hd))
  have hrN : Group.rank N≤s := log_rank N (hN.trans hs)
  let u := (Nat.card Q).factorization p
  have hP : Nat.card P=p^u := P.card_eq_multiplicity
  have hdiv : Nat.card P ∣ A := P.toSubgroup.card_subgroup_dvd_card.trans ((dvd_mul_left ..).trans hd)
  have hpo' : Odd (Nat.card P) := hP ▸ (hp.odd_of_ne_two hpo).pow
  have hpSize : p^u ≤ 2^s := hP ▸ (Nat.le_of_dvd (odd_oddPart hA.ne').pos (odd_dvd_complement hpo' hdiv)).trans hs
  have hu : u≤s := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left hp.two_le u).trans hpSize)
  have hf := gWith_abelian_kernel_extension_le_rank_and_sylow N Q P.toSubgroup hP
    (hv ▸ (hp.coprime_pow_of_not_dvd P.not_dvd_index).symm)
  exact hf.trans (Nat.pow_le_pow_right Nat.card_pos
    (Nat.add_le_add (Nat.mul_le_mul hrN hr) ((triangle_le_square _).trans (Nat.pow_le_pow_left hu 2))))

private theorem fiber_aux {A s R : ℕ} (hA : 0<A) (hs : oddPart A≤2^s) (k : ℕ) :
    ∀ (N : Type) [CommGroup N] [Finite N] (Q : FiniteGrp.{0}), Nat.card N=k → Odd k → k*Nat.card Q∣A →
      gWith (HasRankBoundedExtension N Q R) (k*Nat.card Q) ≤ k^(s*R+s^2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro N _ _ Q hN ho hd
    classical
    by_cases hk : k=1
    · have h1 := hN.trans hk
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hf := gWith_abelian_kernel_extension_le_rank_and_sylow N Q (⊥ : Subgroup Q)
        (by simp : Nat.card (⊥ : Subgroup Q)=2^0) (by simp [h1])
      apply (Higman.gWith_le_of_order_cover (Q := fun E => Nonempty (GroupExtension N E Q))
        (fun _ _ h => h.2)).trans
      simpa only [hN,hk,one_pow] using hf
    obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd hk
    have hpo : p≠2 := fun e => ho.not_two_dvd_nat (e ▸ hpk)
    let : Fact p.Prime := ⟨hp⟩
    let P : Sylow p N := default
    let N' := N ⧸ P.toSubgroup
    let u := Nat.card N'
    let w := Nat.card P
    let v := u*Nat.card Q
    let : P.toSubgroup.Characteristic := P.characteristic_of_normal inferInstance
    have hwu : w*u=k := by
      change Nat.card P * Nat.card (N ⧸ P.toSubgroup)=k
      rw [←P.toSubgroup.index_eq_card,P.toSubgroup.card_mul_index,hN]
    have hpw : p∣w := by
      have h : p∣w*u := hwu ▸ hpk
      exact (hp.dvd_mul.mp h).resolve_right (by simpa only [u,N',←P.toSubgroup.index_eq_card] using P.not_dvd_index)
    have hw : 1<w := hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hpw)
    have hu : u<k := hwu ▸ (by nlinarith only [Nat.mul_lt_mul_of_pos_right hw (Nat.card_pos (α:=N'))])
    have hud : u∣k := hwu ▸ dvd_mul_left ..
    have hn : w*v=k*Nat.card Q := by dsimp only [v]; rw [←Nat.mul_assoc,hwu]
    have hsub : v∣A := (dvd_mul_left v w).trans (hn ▸ hd)
    have hInd := ih u hu N' Q rfl (ho.of_dvd_nat hud) hsub
    let B := HasRankBoundedExtension N' Q R
    have hcov : gWith (HasRankBoundedExtension N Q R) (k*Nat.card Q) ≤
        gWith (fun E => ∃ U : FiniteGrp.{0}, Nat.card U=v ∧ B U ∧ Nonempty (GroupExtension P E U)) (k*Nat.card Q) := by
      apply Higman.gWith_le_of_order_cover
      rintro E _ ⟨hr,⟨S⟩⟩
      obtain ⟨U,hU,hrU,h',he⟩ := exists_extensions_of_characteristic_kernel S P.toSubgroup
      exact ⟨U,hU,⟨hrU.trans hr,h'⟩,he⟩
    have hf (U : FiniteGrp.{0}) (hU : Nat.card U=v) (hBU : B U) :
        gWith (fun E => Nonempty (GroupExtension P E U)) (k*Nat.card Q) ≤ w^(s*R+s^2) := by
      have hcard : Nat.card P*Nat.card U=k*Nat.card Q := by rw [hU]; exact hn
      rw [←hcard]
      exact primary_le hA hs hp hpo P P.isPGroup' U (hcard ▸ hd) hBU.1
    refine (hcov.trans (gWith_fixedKernel_by_restricted_quotient_le P B v _ _ hf)).trans ?_
    apply (Nat.mul_le_mul_right _ hInd).trans_eq
    rw [←mul_pow,Nat.mul_comm u w,hwu]

/-- All characteristic Sylow factors of an odd abelian kernel can be counted with the same rank and odd-part bounds. -/
theorem gWith_rankBounded_odd_abelian_extension_le {A s R : ℕ} (hA : 0<A) (hs : oddPart A≤2^s)
    (N : Type) [CommGroup N] [Finite N] (Q : FiniteGrp.{0}) (ho : Odd (Nat.card N))
    (hd : Nat.card N*Nat.card Q∣A) :
    gWith (HasRankBoundedExtension N Q R) (Nat.card N*Nat.card Q) ≤
      Nat.card N^(s*R+s^2) :=
  fiber_aux hA hs _ N Q rfl ho hd

/-- With no rank restriction on the extension, lifts of quotient generators and at most s kernel generators suffice. -/
theorem gWith_odd_abelian_extension_le_oddPart_rank {A s : ℕ} (hA : 0<A) (hs : oddPart A≤2^s)
    (N : Type) [CommGroup N] [Finite N] (Q : FiniteGrp.{0}) (ho : Odd (Nat.card N))
    (hd : Nat.card N*Nat.card Q∣A) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N*Nat.card Q) ≤
      Nat.card N^(s*(s+Group.rank Q)+s^2) := by
  apply (Higman.gWith_le_of_order_cover (Q:=HasRankBoundedExtension N Q (s+Group.rank Q)) ?_).trans
    (gWith_rankBounded_odd_abelian_extension_le hA hs N Q ho hd)
  rintro E _ ⟨S⟩
  refine ⟨?_,⟨S⟩⟩
  have hk := log_rank N ((Nat.le_of_dvd (odd_oddPart hA.ne').pos
    (odd_dvd_complement ho ((dvd_mul_right ..).trans hd))).trans hs)
  let e := (MonoidHom.ofInjective S.inl_injective).trans (MulEquiv.subgroupCongr S.range_inl_eq_ker_rightHom)
  let f := (MulEquiv.subgroupCongr (MonoidHom.range_eq_top.mpr S.rightHom_surjective)).trans Subgroup.topEquiv
  have h := rank_le_rank_ker_add_rank_range S.rightHom
  rw [←Group.rank_congr e,Group.rank_congr f] at h
  exact h.trans (Nat.add_le_add_right hk _)

end Erdos1160

/-- info: 'Erdos1160.gWith_rankBounded_odd_abelian_extension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rankBounded_odd_abelian_extension_le

/-- info: 'Erdos1160.gWith_odd_abelian_extension_le_oddPart_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_abelian_extension_le_oddPart_rank
