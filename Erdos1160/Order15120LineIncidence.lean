module

public import Erdos1160.Order15120DistinguishedLine
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.OrderOneThousandEightInvolutionIncidence
import all Erdos1160.Order7560ThreeSylow
import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

open Subgroup MulAction Equiv
open scoped Pointwise

namespace Erdos1160.Order15120

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem fixed_card_conjugate {G X : Type} [Group G] [MulAction G X] (g : G) (L : Subgroup G) :
    Nat.card (fixedPoints (L.map (MulAut.conj g).toMonoidHom) X) = Nat.card (fixedPoints L X) := by
  let e : X ≃ X := MulAction.toPerm g
  apply (Nat.card_congr (e.subtypeEquiv _)).symm
  intro x
  constructor
  · intro hx
    apply mem_fixedPoints.mpr
    rintro ⟨_, l, hl, rfl⟩
    change (g * l * g⁻¹) • (g • x) = g • x
    rw [← mul_smul, inv_mul_cancel_right, mul_smul]
    exact congrArg (fun u : X => g • u) (mem_fixedPoints.mp hx (⟨l, hl⟩ : L))
  · intro hx
    apply mem_fixedPoints.mpr
    intro l
    have h := mem_fixedPoints.mp hx
      (⟨MulAut.conj g (l : G), ⟨l, l.property, rfl⟩⟩ : L.map (MulAut.conj g).toMonoidHom)
    change (g * l.val * g⁻¹) • (g • x) = g • x at h
    rw [← mul_smul, inv_mul_cancel_right, mul_smul] at h
    exact (MulAction.injective g) h

theorem matched_lines (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 15120)
    (hs : ¬ SmallAction G) (hc : Nat.card (Sylow 7 G) = 120) (P : Sylow 7 G) :
    ∃ L D E : Subgroup G, Nat.card L = 3 ∧ L ≤ centralizer (P : Set G) ∧
      D ≤ normalizer (P : Set G) ∧ E ≤ normalizer (P : Set G) ∧
      ¬ D ≤ centralizer (P : Set G) ∧ ¬ E ≤ centralizer (P : Set G) ∧ L ≤ D ⊔ E ∧
      Nat.card (fixedPoints L (Sylow 7 G)) = Nat.card (fixedPoints D (Sylow 7 G)) ∧
      15 ≤ Nat.card (fixedPoints D (Sylow 7 G)) ∧ 15 ≤ Nat.card (fixedPoints E (Sylow 7 G)) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨L, hL, hLN, hLC, huniq⟩ := distinguished_line G hG hs hc P
  let X := Sylow 7 G
  let N := normalizer (P : Set G)
  have hNi : N.index = 120 := P.card_eq_index_normalizer.symm.trans hc
  have hN : Nat.card N = 126 := by
    have h := N.card_mul_index.trans hG
    rw [hNi] at h
    omega
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2160) hG (by decide)).1
  have hpL : IsPGroup 3 L := IsPGroup.of_card (n := 1) (by simpa using hL)
  have hlow : 15 ≤ Nat.card (fixedPoints L X) := by
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := L) 3 (by rw [hL])
    have ho := (orderOf_coe t).trans ht
    have hz : zpowers (t : G) = L := eq_of_le_of_card_ge (zpowers_le.mpr t.property)
      (by rw [Nat.card_zpowers, ho, hL])
    have hmod := card_fixedBy_sylow_modEq_one_of_centralizes P hP (hLC t.property)
    rw [← fixedPoints_zpowers_eq_fixedBy (t : G), hz] at hmod
    have h3 := hpL.card_modEq_card_fixedPoints X
    rw [show Nat.card X = 120 from hc] at h3
    change 120 % 3 = Nat.card (fixedPoints L X) % 3 at h3
    change Nat.card (fixedPoints L X) % 7 = 1 at hmod
    omega
  let : MulAction G (Subgroup G) := MulAction.compHom (Subgroup G) (MulAut.conj (G := G))
  have hn (a : G) (V : Subgroup G) : a • V = V ↔ a ∈ normalizer (V : Set G) :=
    mem_normalizer_iff_map_conj_eq.symm
  have htrans (a b : G) : a • P = b • P ↔ a • L = b • L := by
    have h₁ : a • P = b • P ↔ (b⁻¹ * a) • P = P := by rw [mul_smul, inv_smul_eq_iff]
    have h₂ : a • L = b • L ↔ (b⁻¹ * a) • L = L := by rw [mul_smul, inv_smul_eq_iff]
    rw [h₁, h₂, Sylow.smul_eq_iff_mem_normalizer, hn, hLN]
  choose k hk using (fun Q : X => MulAction.exists_smul_eq G P Q)
  let B (Q : X) : Subgroup G := k Q • L
  have hB (g : G) (Q : X) : B (g • Q) = g • B Q := by
    change k (g • Q) • L = g • (k Q • L)
    rw [← mul_smul]
    exact (htrans _ _).mp (by rw [hk, mul_smul, hk])
  have hBi : Function.Injective B := by
    intro a b he
    exact (hk a).symm.trans (((htrans _ _).mpr he).trans (hk b))
  have hBP : B P = L := by
    change (k P) • L = L
    simpa only [one_smul] using (htrans (k P) 1).mp (by rw [hk, one_smul])
  have hBc (Q : X) : Nat.card (B Q) = 3 :=
    (card_map_of_injective (MulAut.conj (k Q)).injective).trans hL
  have hF (Q : X) : Nat.card (fixedPoints (B Q) X) = Nat.card (fixedPoints L X) :=
    fixed_card_conjugate (k Q) L
  let U := {Q : X | Q ∈ fixedPoints L X ∧ Q ≠ P}
  have hbig : 7 < Nat.card U := by
    have hh : fixedPoints L X ⊆ insert P U := by
      intro Q hQ
      by_cases he : Q = P
      · exact Set.mem_insert_iff.mpr (Or.inl he)
      · exact Set.mem_insert_iff.mpr (Or.inr ⟨hQ, he⟩)
    have h := (Set.ncard_le_ncard hh).trans (Set.ncard_insert_le _ _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq U] at h
    omega
  have hBN (q : U) : B q.val ≤ N := by
    have hnorm : L ≤ normalizer ((B q.val) : Set G) := by
      intro a ha
      exact (hn _ _).mp ((hB a q.val).symm.trans
        (congrArg B (mem_fixedPoints.mp q.property.1 (⟨a, ha⟩ : L))))
    have hcent := SeedThirteen.centralizes_of_fixed_divisor (B q.val) L hpL hnorm
      (by rw [hBc]; decide +kernel)
    exact ((le_centralizer_iff.mp hcent).trans (centralizer_le_normalizer _)).trans_eq hLN
  have hchoices (q : U) : ∃ T : Sylow 3 N, (B q.val).subgroupOf N ≤ T := by
    have hr := (Nat.card_congr (subgroupOfEquivOfLe (hBN q)).toEquiv).trans (hBc q.val)
    exact (IsPGroup.of_card (p := 3) (n := 1) hr).exists_le_sylow
  choose T hT using hchoices
  have hsmall : Nat.card (Sylow 3 N) ≤ 7 := by
    let R : Sylow 3 N := default
    have hi := (sylow_card_index_of_card_eq_prime_pow_mul R (a := 2) (k := 14) hN (by decide)).2
    have hd : Nat.card (Sylow 3 N) ∣ 14 := by simpa only [hi] using R.card_dvd_index
    exact (by decide +kernel : ∀ i ∈ (14 : ℕ).divisors, i ≡ 1 [MOD 3] → i ≤ 7) _
      (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 3 N)
  have hninj : ¬ Function.Injective T := fun h => (not_lt_of_ge ((Nat.card_le_card_of_injective T h).trans hsmall)) hbig
  obtain ⟨d, e, hde, hne⟩ := Function.not_injective_iff.mp hninj
  let S := (T d).toSubgroup.map N.subtype
  have hS : Nat.card S = 9 := (card_map_of_injective N.subtype_injective).trans
    (sylow_card_index_of_card_eq_prime_pow_mul (T d) (a := 2) (k := 14) hN (by decide)).1
  have hle (q : U) (hh : T q = T d) : B q.val ≤ S := by
    intro a ha
    let aN : N := ⟨a, hBN q ha⟩
    exact ⟨aN, hh ▸ hT q (show aN ∈ (B q.val).subgroupOf N from ha), rfl⟩
  have hNC (q : U) : ¬ B q.val ≤ centralizer (P : Set G) :=
    fun h => q.property.2 (hBi ((huniq _ (hBc q.val) h).trans hBP.symm))
  have hLle : L ≤ S := by
    have hLN' : L ≤ N := hLC.trans (centralizer_le_normalizer _)
    have hLnorm : (L.subgroupOf N).Normal := (normal_subgroupOf_iff_le_normalizer hLN').mpr hLN.ge
    let : (L.subgroupOf N).Normal := hLnorm
    have hLg : IsPGroup 3 (L.subgroupOf N) := IsPGroup.of_card (n := 1)
      ((Nat.card_congr (subgroupOfEquivOfLe hLN').toEquiv).trans hL)
    obtain ⟨R, hR⟩ := hLg.exists_le_sylow
    obtain ⟨g, hg⟩ := exists_smul_eq N R (T d)
    have hconj : L.subgroupOf N ≤ T d := by
      intro a ha
      rw [← hg]
      exact ⟨g⁻¹ * a * g, by apply hR; simpa only [inv_inv] using hLnorm.conj_mem a ha g⁻¹,
        by change g * (g⁻¹ * a * g) * g⁻¹ = a; group⟩
    intro a ha
    exact ⟨⟨a, hLN' ha⟩, hconj ha, rfl⟩
  have hsup : B d.val ⊔ B e.val = S := by
    have dle := hle d rfl
    have ele := hle e hde.symm
    have ls := sup_le dle ele
    have hlt : B d.val < B d.val ⊔ B e.val := by
      refine lt_of_le_of_ne le_sup_left (fun he => hne (Subtype.ext (hBi ?_)))
      apply eq_of_le_of_card_ge (he.symm ▸ (show B e.val ≤ B d.val ⊔ B e.val from le_sup_right)) (by rw [hBc, hBc])
        |>.symm
    have hgt := card_lt_of_lt hlt
    rw [hBc] at hgt
    have hd := card_dvd_of_le ls
    rw [hS] at hd
    have hcard := (by decide +kernel : ∀ i ∈ (9 : ℕ).divisors, 3 < i → i = 9) _
      (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hgt
    exact eq_of_le_of_card_ge ls (hS.trans hcard.symm).le
  exact ⟨L, B d.val, B e.val, hL, hLC, hBN d, hBN e, hNC d, hNC e, hsup ▸ hLle,
    (hF _).symm, (hF _) ▸ hlow, (hF _) ▸ hlow⟩

end Erdos1160.Order15120
