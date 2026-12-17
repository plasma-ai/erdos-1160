module

public import Erdos1160.SplitActionCount
public import Erdos1160.PrimeSylowElements
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Transfer

/-!
# Sylow reductions at order 1344

The Sylow seven subgroup has one, eight, or sixty-four conjugates.
For sixty-four conjugates, transfer applies when the normalizer centralizes
that subgroup. Otherwise the centralizer has order seven, and a normal
subgroup of order prime to seven has order one, eight, or sixty-four.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

local instance order1344PrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order1344PrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

variable {G : Type} [Group G] [Finite G]

/-- The orders and indices of the Sylow seven subgroups at order 1344. -/
theorem order1344_sylow_seven_order_index (hG : Nat.card G = 1344) (P : Sylow 7 G) :
    Nat.card P = 7 ∧ P.index = 192 :=
  sylow_card_index_of_card_eq_prime_pow_mul (a := 1) P hG (by decide)

private theorem sylow_seven_count_cases_of_dvd_192 {d : ℕ} (hd : d ∣ 192)
    (hm : d ≡ 1 [MOD 7]) : d = 1 ∨ d = 8 ∨ d = 64 := by
  have htest : ∀ n : Fin 193, n.val ∣ 192 → n.val ≡ 1 [MOD 7] →
      n.val = 1 ∨ n.val = 8 ∨ n.val = 64 := by decide +kernel
  exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm

/-- The Sylow congruence leaves three possible counts. -/
theorem order1344_sylow_seven_counts (hG : Nat.card G = 1344) :
    Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 ∨ Nat.card (Sylow 7 G) = 64 := by
  let P : Sylow 7 G := default
  have hd : Nat.card (Sylow 7 G) ∣ 192 :=
    (order1344_sylow_seven_order_index hG P).2 ▸ P.card_dvd_index
  exact sylow_seven_count_cases_of_dvd_192 hd (card_sylow_modEq_one 7 G)

/-- With sixty-four conjugates the Sylow seven normalizer has order twenty-one. -/
theorem order1344_sylow_seven_normalizer_card (hG : Nat.card G = 1344) (P : Sylow 7 G)
    (hc : Nat.card (Sylow 7 G) = 64) : Nat.card (normalizer (P : Set G)) = 21 := by
  have h := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hc, hG] at h
  omega

/-- A normal subgroup of order coprime to its index gives a split model. -/
theorem exists_split_of_normal_coprime {G : FiniteGrp.{0}} (N : Subgroup G) [N.Normal]
    (hc : (Nat.card N).Coprime N.index) :
    ∃ Q : FiniteGrp.{0}, Nat.card Q = N.index ∧ HasSplitPresentation (FiniteGrp.of N) Q G := by
  obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hc
  exact ⟨FiniteGrp.of Q, hQ.symm.index_eq_card.symm, _,
    ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩

/-- A split group has specified kernel and complement orders. -/
def HasOrder1344Split (k q : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = k ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ HasSplitPresentation N Q G

/-- A centralizing Sylow seven normalizer gives a split extension by order seven. -/
theorem order1344_split_of_centralizing_seven {G : FiniteGrp.{0}}
    (hG : Nat.card G = 1344) (P : Sylow 7 G)
    (hc : normalizer (P : Set G) ≤ centralizer (P : Set G)) : HasOrder1344Split 192 7 G := by
  let N := (MonoidHom.transferSylow P hc).ker
  have hcomp : N.IsComplement' (P : Subgroup G) :=
    MonoidHom.ker_transferSylow_isComplement' P hc
  obtain ⟨hP, hi⟩ := order1344_sylow_seven_order_index hG P
  exact ⟨FiniteGrp.of N, hcomp.index_eq_card.symm.trans hi, FiniteGrp.of P, hP, _,
    ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm⟩⟩

/-- A normal Sylow two subgroup produces a normal subgroup of order 448. -/
theorem order1344_split_of_normal_sixty_four {G : FiniteGrp.{0}}
    (hG : Nat.card G = 1344) (N : Subgroup G) [N.Normal] (hN : Nat.card N = 64) :
    HasOrder1344Split 448 3 G := by
  have hprod := N.card_mul_index
  rw [hN, hG] at hprod
  have hQ : Nat.card (G ⧸ N) = 21 := N.index_eq_card.symm.trans (by omega)
  let P : Sylow 7 (G ⧸ N) := default
  have hi := (sylow_card_index_of_card_eq_prime_pow_mul (a := 1) (k := 3) P hQ (by decide)).2
  have hd : Nat.card (Sylow 7 (G ⧸ N)) ∣ 3 := hi ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 7 (G ⧸ N)
  have hs : Nat.card (Sylow 7 (G ⧸ N)) = 1 := by
    change Nat.card (Sylow 7 (G ⧸ N)) % 7 = 1 at hm
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  let : Subsingleton (Sylow 7 (G ⧸ N)) := Finite.card_le_one_iff_subsingleton.mp hs.le
  let : (P : Subgroup (G ⧸ N)).Normal := P.normal_of_subsingleton
  let U := (P : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N)
  have hUi : U.index = 3 :=
    (P : Subgroup (G ⧸ N)).index_comap_of_surjective (QuotientGroup.mk'_surjective N) |>.trans hi
  have hUc : Nat.card U = 448 := by
    have hu := U.card_mul_index
    rw [hUi, hG] at hu
    omega
  obtain ⟨Q, hQ, hs⟩ := exists_split_of_normal_coprime U (by rw [hUc, hUi]; decide)
  exact ⟨FiniteGrp.of U, hUc, Q, hQ.trans hUi, hs⟩

/-- If the order-twenty-one normalizer is noncentral, its centralizer is precisely the Sylow seven subgroup. -/
theorem order1344_centralizer_eq_sylow_seven (hG : Nat.card G = 1344) (P : Sylow 7 G)
    (hn : Nat.card (Sylow 7 G) = 64)
    (hc : ¬ normalizer (P : Set G) ≤ centralizer (P : Set G)) :
    centralizer (P : Set G) = (P : Subgroup G) := by
  let C := centralizer (P : Set G)
  let H := normalizer (P : Set G)
  have hP := (order1344_sylow_seven_order_index hG P).1
  have hH : Nat.card H = 21 := order1344_sylow_seven_normalizer_card hG P hn
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hPC : (P : Subgroup G) ≤ C := Subgroup.le_centralizer (P : Subgroup G)
  have hCH : C ≤ H := centralizer_le_normalizer (P : Set G)
  have hdiv : Nat.card C ∣ 21 := hH ▸ card_dvd_of_le hCH
  have h7div : 7 ∣ Nat.card C := hP ▸ card_dvd_of_le hPC
  have hle := Nat.le_of_dvd (by decide : 0 < 21) hdiv
  have hcases : Nat.card C = 7 ∨ Nat.card C = 21 := by
    interval_cases h : Nat.card C <;> norm_num [h] at *
  rcases hcases with h | h
  · exact (eq_of_le_of_card_ge hPC (h.trans hP.symm).le).symm
  · have heq := eq_of_le_of_card_ge hCH (hH.trans h.symm).le
    exact (hc heq.ge).elim

/-- The Sylow seven action on any normal subgroup of order coprime to seven
has just the identity fixed in the noncentral normalizer case. -/
theorem order1344_normal_coprime_order_cases (hG : Nat.card G = 1344) (P : Sylow 7 G)
    (K : Subgroup G) [K.Normal] (hK : ¬ 7 ∣ Nat.card K)
    (hc : centralizer (P : Set G) = (P : Subgroup G)) :
    Nat.card K = 1 ∨ Nat.card K = 8 ∨ Nat.card K = 64 := by
  let : MulDistribMulAction P K := MulDistribMulAction.compHom K
    ((MulAut.conjNormal (H := K)).comp (P : Subgroup G).subtype)
  have hP := (order1344_sylow_seven_order_index hG P).1
  have hKPl : Disjoint K (P : Subgroup G) :=
    disjoint_of_coprime_natCard (by rw [hP]; exact ((Nat.prime_seven.coprime_iff_not_dvd.mpr hK).symm))
  have hset : MulAction.fixedPoints P K = {1} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      have hxc : (x : G) ∈ centralizer (P : Set G) := by
        apply Subgroup.mem_centralizer_iff.mpr
        intro p hp
        have he := congrArg Subtype.val (MulAction.mem_fixedPoints.mp hx (⟨p, hp⟩ : P))
        change p * (x : G) * p⁻¹ = (x : G) at he
        exact mul_inv_eq_iff_eq_mul.mp he
      have hxb : (x : G) ∈ (⊥ : Subgroup G) :=
        (disjoint_iff_inf_le.mp hKPl) ⟨x.property, hc ▸ hxc⟩
      exact Subtype.ext hxb
    · rintro rfl
      exact MulAction.mem_fixedPoints.mpr (fun p => smul_one p)
  have hfix : Nat.card (MulAction.fixedPoints P K) = 1 := by
    rw [hset, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hm := P.isPGroup'.card_modEq_card_fixedPoints K
  rw [hfix] at hm
  have hdG : Nat.card K ∣ 1344 := hG ▸ K.card_subgroup_dvd_card
  have hdiv : Nat.card K ∣ 192 :=
    (Nat.prime_seven.coprime_iff_not_dvd.mpr hK).symm.dvd_of_dvd_mul_left
      (show Nat.card K ∣ 7 * 192 from hdG)
  exact sylow_seven_count_cases_of_dvd_192 hdiv hm

/-- A normal subgroup containing a Sylow seven subgroup is too large to
lie in a subgroup of order at most 168 when there are sixty-four conjugates. -/
theorem order1344_no_seven_div_card_small_normal (hG : Nat.card G = 1344)
    (hn : Nat.card (Sylow 7 G) = 64) (K : Subgroup G) [K.Normal]
    (hsize : Nat.card K ≤ 168) : ¬ 7 ∣ Nat.card K := by
  intro hd
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := K) 7 hd
  let L := zpowers (r : G)
  have hLc : Nat.card L = 7 := (Nat.card_zpowers (r : G)).trans ((Subgroup.orderOf_coe r).trans hr)
  have hpow : (Nat.card G).factorization 7 = 1 := by rw [hG]; decide +kernel
  let S : Sylow 7 G := Sylow.ofCard L (by rw [hLc, hpow, pow_one])
  have hSK : (S : Subgroup G) ≤ K := zpowers_le.mpr r.property
  have hle (P : Sylow 7 G) : (P : Subgroup G) ≤ K := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S P
    rw [← hg, Sylow.coe_subgroup_smul]
    change (S : Subgroup G).map (MulAut.conj g).toMonoidHom ≤ K
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (inferInstance : K.Normal).conj_mem y (hSK hy) g
  let f (x : {x : G // orderOf x = 7}) : K := ⟨x.val, by
    let R := zpowers x.val
    let P : Sylow 7 G := Sylow.ofCard R (by
      change Nat.card (zpowers x.val) = _
      rw [Nat.card_zpowers, x.property, hpow, pow_one])
    exact hle P (mem_zpowers x.val)⟩
  have hf : Function.Injective f := fun x y h =>
    Subtype.ext (congrArg (fun z : K => (z : G)) h)
  have hcount := sylow_card_mul_pred_le_card_orderOf (fun P => (order1344_sylow_seven_order_index hG P).1)
  have hbound := hcount.trans (Nat.card_le_card_of_injective f hf)
  rw [hn] at hbound
  omega

/-- The quotient has eight Sylow seven subgroups, and the kernel has the specified order. -/
def HasOrder1344EightSylowQuotient (q k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ Nat.card (Sylow 7 Q) = 8 ∧ ExtensionOfKernelOrder k Q G

/-- Index dividing forty-eight permits one or eight Sylow seven subgroups. -/
theorem card_sylow_seven_eq_one_or_eight_of_index_dvd_forty_eight (P : Sylow 7 G)
    (hi : P.index ∣ 48) : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by
  have hd := P.card_dvd_index.trans hi
  have htest : ∀ d : Fin 49, d.val ∣ 48 → d.val ≡ 1 [MOD 7] →
      d.val = 1 ∨ d.val = 8 := by decide +kernel
  exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
    (card_sylow_modEq_one 7 G)

/-- In the noncentral normalizer case a nontrivial normal subgroup of coprime
order gives either an order-eight kernel or a normal Sylow two subgroup. -/
theorem order1344_quotient_of_any_nontrivial_coprime_normal {G : FiniteGrp.{0}}
    (hG : Nat.card G = 1344) (P : Sylow 7 G) (hn : Nat.card (Sylow 7 G) = 64)
    (hc : centralizer (P : Set G) = (P : Subgroup G))
    (K : Subgroup G) [K.Normal] (hK : ¬ 7 ∣ Nat.card K) (hne : Nat.card K ≠ 1) :
    HasOrder1344EightSylowQuotient 168 8 G ∨ HasOrder1344Split 448 3 G := by
  rcases (order1344_normal_coprime_order_cases hG P K hK hc).resolve_left hne with h | h
  · let Q := FiniteGrp.of (G ⧸ K)
    have hprod := K.card_mul_index
    rw [h, hG, K.index_eq_card] at hprod
    have hQ : Nat.card Q = 168 := by change Nat.card (G ⧸ K) = 168; omega
    let S : Sylow 7 Q := default
    have hSi := (sylow_card_index_of_card_eq_prime_pow_mul (a := 1) (k := 24) S hQ (by decide)).2
    have hQn : Nat.card (Sylow 7 Q) = 8 := by
      rcases card_sylow_seven_eq_one_or_eight_of_index_dvd_forty_eight S
        (hSi ▸ (by decide : 24 ∣ 48)) with hs | hs
      · let : Subsingleton (Sylow 7 Q) := Finite.card_le_one_iff_subsingleton.mp hs.le
        let : (S : Subgroup Q).Normal := S.normal_of_subsingleton
        let U := (S : Subgroup Q).comap (QuotientGroup.mk' K)
        let : U.Normal := (inferInstance : (S : Subgroup Q).Normal).comap _
        have hUi : U.index = 24 :=
          ((S : Subgroup Q).index_comap_of_surjective (QuotientGroup.mk'_surjective K)).trans hSi
        have hUc : Nat.card U = 56 := by
          have hp := U.card_mul_index
          rw [hUi, hG] at hp
          omega
        exact (order1344_no_seven_div_card_small_normal hG hn U (by rw [hUc]; decide)
          (by rw [hUc]; decide)).elim
      · exact hs
    exact Or.inl ⟨Q, hQ, hQn, h ▸ extensionOfKernelOrder_of_quotient K (MulEquiv.refl Q)⟩
  · exact Or.inr (order1344_split_of_normal_sixty_four hG K h)

end Erdos1160
