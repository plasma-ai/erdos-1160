module

public import Erdos1160.PrimeSylowInvolutionModel
public import Erdos1160.Classes
import all Erdos1160.Order1040SylowFixedPoints
import Erdos1160.EvenInvolutionFixedPoints
import Erdos1160.RepeatedPrimeCycleNormalizer
import all Erdos1160.Order1040SimpleSylow
import all Erdos1160.SmallProperSylowFiveSquare
import all Erdos1160.Order1260SimpleDivisors

public section

open Equiv Subgroup

namespace Erdos1160

private theorem sup_thirteen_sylow_eq_top {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    [Fact (Nat.Prime 13)] {k : ℕ} (hg : Nat.card G = 13 * k)
    (hrow : ∀ d ∈ k.divisors, d ≡ 1 [MOD 13] → d = 1 ∨ d = 40)
    (hsmall : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H < 520) (P : Sylow 13 G)
    (hP : Nat.card P = 13) (t : G) (ht : t ∉ normalizer (P : Set G)) :
    P.toSubgroup ⊔ zpowers t = ⊤ := by
  let H := P.toSubgroup ⊔ zpowers t
  by_contra hne
  have hPH : P.toSubgroup ≤ H := le_sup_left
  let R := P.subtype hPH
  have hR : Nat.card R = 13 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hi := R.card_mul_index
  rw [hR] at hi
  have hdiv : R.index ∣ k := by
    refine ⟨H.index, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 13) ?_⟩
    rw [← Nat.mul_assoc, hi, H.card_mul_index, hg]
  have hd := R.card_dvd_index.trans hdiv
  have hq := hrow _ (Nat.mem_divisors.mpr ⟨hd, by intro he; rw [he, Nat.mul_zero] at hg; exact Nat.card_pos.ne' hg⟩)
    (card_sylow_modEq_one 13 H)
  have hone : Nat.card (Sylow 13 H) = 1 := hq.resolve_right (by
    intro he
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero R.toSubgroup.index_ne_zero_of_finite) R.card_dvd_index
    rw [he] at hle
    have := hsmall H hne
    omega)
  let : Subsingleton (Sylow 13 H) := Finite.card_le_one_iff_subsingleton.mp hone.le
  let : R.toSubgroup.Normal := R.normal_of_subsingleton
  have htop : (normalizer (P : Set G)).subgroupOf H = ⊤ :=
    (subgroupOf_normalizer_eq hPH).trans R.toSubgroup.normalizer_eq_top
  have htm : t ∈ H := (show zpowers t ≤ H from le_sup_right) (mem_zpowers _)
  exact ht (show (⟨t, htm⟩ : H) ∈ (normalizer (P : Set G)).subgroupOf H from htop ▸ mem_top _)

theorem forty_point_sylow_mover_cover {k : ℕ} (hk : ¬13 ∣ k) (hk' : 1 < k)
    (hrow : ∀ d ∈ k.divisors, d ≡ 1 [MOD 13] → d = 1 ∨ d = 40)
    (hfac : ¬13 * k ∣ Nat.factorial 12) (hsize : 13 * k < 520 * 13)
    (c : Perm (Fin 40)) (hc : c.cycleType = Multiset.replicate 3 13)
    (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 13 * k)
    (hinv : 2 ∣ 13 * k) :
    ∃ t : Perm (Fin 40), t ^ 2 = 1 ∧
      (t.cycleType = Multiset.replicate 20 2 ∨ t.cycleType = Multiset.replicate 18 2) ∧
      (¬2 ∣ 13 * k / 40 → ∀ i, t i ≠ i) ∧
      Nonempty (G ≃* ↥(zpowers c ⊔ zpowers t)) := by
  classical
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 13 G := default
  have hinfo (Q : Sylow 13 G) : Nat.card Q = 13 ∧ Q.index = k := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := k)
      (by simpa only [pow_one] using hg) hk
  have hproper : P.toSubgroup ≠ ⊤ := by
    apply order1040_sylow_proper
    rw [(hinfo P).1, hg]
    omega
  have hcount := (hrow _ (Nat.mem_divisors.mpr ⟨(hinfo P).2 ▸ P.card_dvd_index, by omega⟩)
    (card_sylow_modEq_one 13 G)).resolve_left (order1040_sylow_count_ne_one P (hinfo P).1 hproper)
  have hn (Q : Sylow 13 G) : Nat.card (normalizer (Q : Set G)) = 13 * k / 40 := by
    have hh := (normalizer (Q : Set G)).card_mul_index
    rw [← Q.card_eq_index_normalizer, hcount, hg] at hh
    omega
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hg.symm ▸ hinv)
  have ht : ∃ t : G, orderOf t = 2 ∧ t ∉ normalizer (P : Set G) := by
    by_contra! h
    let M := normalizer (P : Set G)
    have hvcore : v ∈ M.normalCore := by
      intro g
      exact h _ (by
        change orderOf (MulAut.conj g v) = 2
        exact (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective v).trans hv)
    have hbot : M.normalCore = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right fun he => by
      have htop : M = ⊤ := top_le_iff.mp (he ▸ M.normalCore_le)
      have h1 : Nat.card (Sylow 13 G) = M.index := P.card_eq_index_normalizer
      rw [htop, Subgroup.index_top, hcount] at h1
      omega
    rw [hbot, mem_bot] at hvcore
    rw [hvcore, orderOf_one] at hv
    omega
  obtain ⟨t, ht, htM⟩ := ht
  have hgen := sup_thirteen_sylow_eq_top hg hrow
    (card_lt_of_factorial_index_bound (k := 12) (hg.symm ▸ hfac) (hg.symm ▸ hsize)) P (hinfo P).1 t htM
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 13 (by rw [(hinfo P).1])
  have hz' : orderOf (z : G) = 13 := (Subgroup.orderOf_coe z).trans hz
  have hzP : zpowers (z : G) = P.toSubgroup := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', (hinfo P).1]
  let u := MulAction.toPermHom G (Sylow 13 G)
  have hu : Function.Injective u := simple_sylow_action_injective (fun Q => (hinfo Q).1) (by rw [hcount]; decide)
  let e : Sylow 13 G ≃ Fin 40 := (Finite.equivFin _).trans (finCongr hcount)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := e.permCongrHom.injective.comp hu
  have hsmul (Q : Sylow 13 G) : (z : G) • Q = Q ↔ Q = P := by
    constructor
    · intro he
      have hle : P.toSubgroup ≤ normalizer (Q : Set G) := hzP ▸ zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp he)
      have hi := P.isPGroup'.inf_normalizer_sylow Q
      rw [inf_of_le_left hle] at hi
      exact Sylow.ext (P.is_maximal' Q.isPGroup' (hi.le.trans inf_le_right))
    · rintro rfl
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer z.property)
  have hfix : Function.fixedPoints (f z) = {e P} := by
    ext i
    obtain ⟨Q, rfl⟩ := e.surjective i
    change e.permCongr (u z) (e Q) = e Q ↔ e Q = e P
    simpa [u] using hsmul Q
  have hnum : Nat.card (Function.fixedPoints (f z)) = 1 := by rw [hfix]; simp
  rw [Nat.card_eq_fintype_card, Perm.card_fixedPoints, Fintype.card_fin] at hnum
  have hp := (orderOf_injective f hf (z : G)).trans hz'
  have hrep := Perm.cycleType_of_pow_prime_eq_one (hp ▸ pow_orderOf_eq_one (f z))
  have hsum := (f z).sum_cycleType_le
  rw [Fintype.card_fin] at hsum
  have hss : (f z).cycleType.sum = 39 := by omega
  conv_lhs at hss => rw [hrep, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  have htype : (f z).cycleType = Multiset.replicate 3 13 := hrep.trans (congrArg (Multiset.replicate · 13) (by omega))
  obtain ⟨a, ha⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr (htype.trans hc.symm))
  let e' := e.trans a
  let F := e'.permCongrHom.toMonoidHom.comp u
  have hF : Function.Injective F := e'.permCongrHom.injective.comp hu
  have hzF : F z = c := ha
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hF2 : F t ^ 2 = 1 := by rw [← map_pow, hsq, map_one]
  refine ⟨F t, hF2, ?_, ?_, ?_⟩
  · let B := MulAction.fixedBy (Sylow 13 G) t
    have he : Nat.card B = Nat.card (Function.fixedPoints (F t)) := by
      apply Nat.card_congr
      apply e'.subtypeEquiv
      intro Q
      change t • Q = Q ↔ e'.permCongr (u t) (e' Q) = e' Q
      simp [u]
    have hmod := card_fixedPoints_modEq_four_of_sign_eq_one _ hF2
      (sign_eq_one_of_simple_of_two_lt_card (by rw [hg]; omega) F t)
    rw [← Nat.card_eq_fintype_card, ← he, Fintype.card_fin] at hmod
    change Nat.card B % 4 = 40 % 4 at hmod
    have hne : t ≠ 1 := by intro ht'; simp [ht'] at ht
    have hlt : Nat.card B < 40 := hcount ▸ order1040_simple_fixedBy_sylow_lt hne (by rw [hcount]; decide)
    have hcard : Nat.card B = 0 ∨ Nat.card B = 4 := by
      by_cases hzero : Nat.card B = 0
      · exact Or.inl hzero
      · obtain ⟨⟨Q, hQ⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hzero)).1
        have htQ := Sylow.smul_eq_iff_mem_normalizer.mp (MulAction.mem_fixedBy.mp hQ)
        rcases involution_centralizes_or_inverts_prime_subgroup Q.toSubgroup (hinfo Q).1 hsq htQ with hC | hI
        · have hr := card_fixedBy_sylow_modEq_one_of_centralizes Q (hinfo Q).1 hC
          change Nat.card B % 13 = 1 % 13 at hr
          omega
        · have hb := card_fixedBy_sylow_le_of_inverts Q (hinfo Q).1 (by decide) hI
          rw [hcount] at hb
          change Nat.card B ≤ 1 + (40 - 1) / 13 at hb
          omega
    rw [he, Nat.card_eq_fintype_card, Perm.card_fixedPoints, Fintype.card_fin] at hcard
    have hrep' := Perm.cycleType_of_pow_prime_eq_one hF2
    have hbound := (F t).sum_cycleType_le
    rw [Fintype.card_fin] at hbound
    have heq : (F t).cycleType.sum = (F t).cycleType.card * 2 := by
      conv_lhs => rw [hrep', Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
    rcases hcard with h | h
    · exact Or.inl (hrep'.trans (congrArg (Multiset.replicate · 2) (by omega)))
    · exact Or.inr (hrep'.trans (congrArg (Multiset.replicate · 2) (by omega)))
  · intro hodd x hx
    let Q := e'.symm x
    have hcomm : F t (e' Q) = e' (t • Q) := by change e'.permCongr (u t) (e' Q) = _; simp [u]
    have hfix' : t • Q = Q := e'.injective (hcomm.symm.trans (by simpa [Q] using hx))
    exact hodd (ht ▸ hn Q ▸ (normalizer (Q : Set G)).orderOf_dvd_natCard (Sylow.smul_eq_iff_mem_normalizer.mp hfix'))
  · have himg : F.range = zpowers c ⊔ zpowers (F t) := by
      rw [← Subgroup.map_top, ← hgen, ← hzP, Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers, hzF]
    exact ⟨(MonoidHom.ofInjective hF).trans (MulEquiv.subgroupCongr himg)⟩

end Erdos1160
