module

public import Erdos1160.SharedSylowPrimeIndex
import all Erdos1160.SimplePrimeGenerationRank
public import Erdos1160.MarkedMoverDegreeCount
import Mathlib.Data.Finite.Perm

@[expose] public section

open Equiv Finset Subgroup

namespace Erdos1160

/-- Marking a full Sylow subgroup of the ambient group leaves two prime-order generators to choose. -/
theorem gWith_simple_le_marked_sylow_two_generators {n p q u : ℕ} {A : Type} [Group A] [Finite A]
    (hp : p.Prime) (hq : q.Prime) (hqG : q ∣ n)
    (hu : ∀ G : FiniteGrp.{0}, Nat.card G = n → ∀ P : Sylow p G, Nat.card P = u)
    (hA : ¬ p ∣ Nat.card A / u)
    (ht : ∀ d ∈ n.divisors, d < n → (n / d ≤ 32 → n ∣ (n / d).factorial) → d < u * q * q)
    (hfaith : ∀ G : FiniteGrp.{0}, IsSimpleGroup G → Nat.card G = n →
      ∃ f : G →* A, Function.Injective f) :
    gWith (fun G => IsSimpleGroup G) n ≤ Nat.card {z : A // orderOf z = q} ^ 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let V : Sylow p A := default
  let X := {z : A // orderOf z = q}
  let model (t : X × X) := cls (FiniteGrp.of
    ↥((V.toSubgroup ⊔ zpowers t.1.val) ⊔ zpowers t.2.val))
  have hsub : classesWith (fun G => IsSimpleGroup G) n ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hi⟩, rfl⟩
    let : IsSimpleGroup G := hi
    obtain ⟨f, hf⟩ := hfaith G hi hG
    let P : Sylow p G := default
    let D := P.toSubgroup.map f
    have hD : Nat.card D = u := (card_map_of_injective hf).trans (hu G hG P)
    let U := (P.isPGroup'.map f).toSylow (show ¬ p ∣ D.index by rwa [D.index_eq_card_div, hD])
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A U V
    let j := (MulAut.conj a).toMonoidHom.comp f
    have hj : Function.Injective j := (MulAut.conj a).injective.comp hf
    have hmark : P.toSubgroup.map j = V.toSubgroup := by
      rw [← ha]
      change P.toSubgroup.map ((MulAut.conj a).toMonoidHom.comp f) = D.map (MulAut.conj a).toMonoidHom
      exact (Subgroup.map_map _ _ _).symm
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
      rw [hu G hG P] at hlow
      have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal L.normalCore).resolve_right
        (fun he => hne (top_le_iff.mp (he ▸ L.normalCore_le)))
      have hfct := card_core_quotient_dvd_factorial L
      rw [← Subgroup.index_eq_card, hc, Subgroup.index_bot, hG, L.index_eq_card_div, hG] at hfct
      have htest := ht _ (Nat.mem_divisors.mpr ⟨hG ▸ L.card_subgroup_dvd_card, hG ▸ Nat.card_pos.ne'⟩)
        ((Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hne)).trans_eq (card_top.trans hG)) (fun _ => hfct)
      exact htest.not_ge hlow
    let t : X × X := (⟨j y, (orderOf_injective j hj _).trans hy⟩, ⟨j z, (orderOf_injective j hj _).trans hz⟩)
    have hm := congrArg (Subgroup.map j) htop
    change ((P.toSubgroup ⊔ zpowers y) ⊔ zpowers z).map j = (⊤ : Subgroup G).map j at hm
    rw [Subgroup.map_sup, Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers,
      hmark, ← MonoidHom.range_eq_map] at hm
    exact ⟨t, ((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr hm.symm)⟩).symm⟩
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ Nat.card (X × X) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = _ := by rw [Nat.card_prod, pow_two]

theorem exists_embedding_of_simple_subgroup_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {d : ℕ} (H : Subgroup G) (hH : H ≠ ⊤) (hd : H.index = d) :
    ∃ f : G →* Perm (Fin d), Function.Injective f := by
  let X := G ⧸ H
  let f := MulAction.toPermHom G X
  let e := (Finite.equivFin X).trans (finCongr (H.index_eq_card.symm.trans hd))
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hH (top_le_iff.mp (he ▸ H.normalCore_le)))
  exact ⟨e.permCongrHom.toMonoidHom.comp f, e.permCongrHom.injective.comp
    ((MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hc))⟩

end Erdos1160
