module

public import Erdos1160.SubgroupMarksTwoGenerators
import all Erdos1160.SimplePrimeGenerationRank
import Erdos1160.PrimeOrderGeneratorCensus
import Erdos1160.IndexPrimeSubgroupMark
import Erdos1160.NormalAbelianHallCount

public section

open Subgroup Finset
namespace Erdos1160

theorem card_mulAut_le_sylow_two_generators {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {n p a q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqG : q ∣ n) (hG : Nat.card G = n)
    (hP : ∀ P : Sylow p G, Nat.card P = p ^ a)
    (ht : ∀ d ∈ n.divisors, p ^ a ∣ d → d < n → (n / d ≤ 32 → n ∣ (n / d).factorial) →
      d < p ^ a * q * q) :
    Nat.card (MulAut G) ≤ (n / p ^ a) * (p ^ a) ^ a * n ^ 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let P : Sylow p G := default
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) q (hG ▸ hqG)
  have step (H : Subgroup G) : ∃ y : G, orderOf y = q ∧
      (H ⊔ zpowers y = ⊤ ∨ Nat.card H * q ≤ Nat.card ↥(H ⊔ zpowers y)) := by
    by_cases he : H = ⊤
    · exact ⟨x, hx, Or.inl (by rw [he, top_sup_eq])⟩
    obtain ⟨y, hy, hn⟩ := prime_order_outside hq x hx H he
    exact ⟨y, hy, Or.inr (card_mul_prime_le_of_adjoin hq le_sup_left hy hn ((show zpowers y ≤ H ⊔ zpowers y from le_sup_right) (mem_zpowers y)))⟩
  obtain ⟨y, hy, h₁⟩ := step P.toSubgroup
  let K := P.toSubgroup ⊔ zpowers y
  obtain ⟨z, hz, h₂⟩ := step K
  let L := K ⊔ zpowers z
  have htop : L = ⊤ := by
    by_contra hne
    have hnK : K ≠ ⊤ := fun he => hne (by simp [L, he])
    have hlow := (Nat.mul_le_mul_right q (h₁.resolve_left hnK)).trans (h₂.resolve_left hne)
    rw [hP P] at hlow
    have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal L.normalCore).resolve_right
      (fun he => hne (top_le_iff.mp (he ▸ L.normalCore_le)))
    have hfct := card_core_quotient_dvd_factorial L
    rw [← Subgroup.index_eq_card, hc, Subgroup.index_bot, hG, L.index_eq_card_div, hG] at hfct
    have hPL : P.toSubgroup ≤ L := (show P.toSubgroup ≤ K from le_sup_left).trans le_sup_left
    have hdiv : p ^ a ∣ Nat.card L := (hP P) ▸ Subgroup.card_dvd_of_le hPL
    have htest := ht _ (Nat.mem_divisors.mpr ⟨hG ▸ L.card_subgroup_dvd_card, hG ▸ Nat.card_pos.ne'⟩) hdiv
      ((Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hne)).trans_eq (card_top.trans hG)) (fun _ => hfct)
    exact htest.not_ge hlow
  let B := Σ V : Sylow p G, (P →* V)
  let image (e : MulAut G) := (P.isPGroup'.map e.toMonoidHom).exists_le_sylow.choose
  let restrict (e : MulAut G) : P →* image e :=
    (e.toMonoidHom.comp P.toSubgroup.subtype).codRestrict (image e).toSubgroup
      (fun x => (P.isPGroup'.map e.toMonoidHom).exists_le_sylow.choose_spec ⟨x,x.property,rfl⟩)
  let code (e : MulAut G) : B × (G × G) := (⟨image e, restrict e⟩,e y,e z)
  have hi : Function.Injective code := by
    intro e f he
    have h1 : P.toSubgroup ≤ e.toMonoidHom.eqLocus f.toMonoidHom := by
      intro x hx
      exact congrArg (fun v : B × (G × G) => (v.1.2 ⟨x,hx⟩ : G)) he
    have h2 : zpowers y ≤ e.toMonoidHom.eqLocus f.toMonoidHom :=
      zpowers_le.mpr (congrArg (fun v : B × (G × G) => v.2.1) he)
    have h3 : zpowers z ≤ e.toMonoidHom.eqLocus f.toMonoidHom :=
      zpowers_le.mpr (congrArg (fun v : B × (G × G) => v.2.2) he)
    have hl : L ≤ e.toMonoidHom.eqLocus f.toMonoidHom := sup_le (sup_le h1 h2) h3
    rw [htop] at hl
    exact MulEquiv.ext fun x => hl (mem_top x)
  let : Fintype (Sylow p G) := Fintype.ofFinite _
  let (V : Sylow p G) : Finite (P →* V) := Finite.of_injective _ DFunLike.coe_injective
  let (V : Sylow p G) : Fintype (P →* V) := Fintype.ofFinite _
  have hB : Nat.card B ≤ (n / p ^ a) * (p ^ a) ^ a := by
    rw [show B = (Σ V : Sylow p G, P →* V) from rfl, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hV (V : Sylow p G) : Fintype.card (P →* V) ≤ (p ^ a) ^ a := by
      rw [← Nat.card_eq_fintype_card]
      have hh := card_monoidHom_le_pow_rank (P := P) (Q := V)
      rw [hP V] at hh
      exact hh.trans (Nat.pow_le_pow_right (Nat.pow_pos hp.pos) (rank_le_of_card_prime_pow P hp (hP P)))
    have hsum := sum_le_sum (s := univ) (fun V _ => hV V)
    rw [sum_const, nsmul_eq_mul,card_univ,Fintype.card_eq_nat_card] at hsum
    have hindex := Nat.le_of_dvd (show 0 < P.index by rw [Subgroup.index_eq_card]; exact Nat.card_pos) P.card_dvd_index
    rw [Subgroup.index_eq_card_div, hG, hP P] at hindex
    exact hsum.trans (Nat.mul_le_mul_right _ hindex)
  have h := Nat.card_le_card_of_injective code hi
  rw [Nat.card_prod,Nat.card_prod,hG,← pow_two] at h
  exact h.trans (Nat.mul_le_mul_right _ hB)

end Erdos1160
