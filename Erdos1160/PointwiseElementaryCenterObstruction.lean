module

public import Erdos1160.ElementaryExtensionChart
public import Erdos1160.FrattiniQuotientStructure

/-!
# Elementary centers fixed by a Frattini chart

When the lifts fix the elementary center and act trivially on the abelian
central quotient, the Frattini kernel is commutative.
-/

@[expose] public section

open GroupExtension Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- If the ordered lifts fix the elementary center of the Frattini kernel
and its commutative central quotient, the kernel is commutative. -/
theorem isMulCommutative_of_pointwise_elementary_center_chart {N E Q ι : Type*}
    [Group N] [Group E] [Finite E] [Group Q] [LT ι]
    (S : GroupExtension N E Q) (x : ι → E) (hE : IsPGroup 2 E)
    (hΦ : S.inl.range = frattini E) (hword : Function.Surjective (elementaryExtensionWord S x))
    (hZ₂ : ∀ z : center N, z ^ 2 = 1)
    (hQcomm : IsMulCommutative (N ⧸ center N))
    (hcenter : ∀ i (z : center N), S.conjAct (x i) (z : N) = (z : N))
    (hquot : ∀ i n, QuotientGroup.mk' (center N) (S.conjAct (x i) n) =
      QuotientGroup.mk' (center N) n) : IsMulCommutative N := by
  let K := (center N).map S.inl
  let q := QuotientGroup.mk' (center N)
  have hcentral : K ≤ center E := by
    rintro _ ⟨z, hz, rfl⟩
    have hlift (i : ι) : Commute (x i) (S.inl z) := by
      have h := S.inl_conjAct_comm (e := x i) (n := z)
      rw [show S.conjAct (x i) z = z from hcenter i ⟨z, hz⟩] at h
      exact mul_inv_eq_iff_eq_mul.mp h.symm
    have hprod (l : List ι) : Commute (l.map x).prod (S.inl z) := by
      induction l with
      | nil => simp
      | cons i l ih =>
        simpa only [List.map_cons, List.prod_cons] using (hlift i).mul_left ih
    apply mem_center_iff.mpr
    intro e
    obtain ⟨⟨n, w⟩, rfl⟩ := hword e
    have hn : Commute n z := mem_center_iff.mp hz n
    exact ((hn.map S.inl).mul_left (hprod w.val)).eq
  have hK₂ : ∀ z ∈ K, z ^ 2 = 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have h : z ^ 2 = 1 := congrArg Subtype.val (hZ₂ ⟨z, hz⟩)
    rw [← map_pow, h, map_one]
  have hkernel (a n : N) : q (S.conjAct (S.inl a) n) = q n := by
    have ha : S.conjAct (S.inl a) n = a * n * a⁻¹ := by
      apply S.inl_injective
      rw [S.inl_conjAct_comm, map_mul, map_mul, map_inv]
    simp only [ha, map_mul, map_inv]
    rw [isMulCommutative_iff.mp hQcomm (q a) (q n), mul_inv_cancel_right]
  have hprod (l : List ι) (n : N) : q (S.conjAct (l.map x).prod n) = q n := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, MulAut.mul_apply]
      exact (hquot i _).trans ih
  have haction (e : E) (n : N) : q (S.conjAct e n) = q n := by
    obtain ⟨⟨a, w⟩, rfl⟩ := hword e
    change q (S.conjAct (S.inl a * (w.val.map x).prod) n) = q n
    rw [map_mul, MulAut.mul_apply, hkernel, hprod]
  have hcomm : ⁅S.inl.range, (⊤ : Subgroup E)⁆ ≤ K := by
    apply commutator_le.mpr
    rintro _ ⟨n, rfl⟩ e _
    have hd : S.conjAct e n / n ∈ center N :=
      QuotientGroup.eq_iff_div_mem.mp (haction e n)
    have hc : ⁅e, S.inl n⁆ ∈ K := by
      have hm : S.inl (S.conjAct e n / n) ∈ K := mem_map_of_mem S.inl hd
      rw [map_div, S.inl_conjAct_comm, div_eq_mul_inv] at hm
      exact hm
    simpa only [commutatorElement_inv] using K.inv_mem hc
  have hR : S.inl.range ≤ exponentTwoLayer (⊤ : Subgroup E) := by
    rw [hΦ, exponentTwoLayer_top_eq_frattini hE]
  apply isMulCommutative_iff.mpr
  intro a b
  have hab := commute_of_le_exponentTwoLayer hcentral hK₂ hcomm hR
    ⟨S.inl a, ⟨a, rfl⟩⟩ ⟨S.inl b, ⟨b, rfl⟩⟩
  apply S.inl_injective
  simpa only [map_mul] using hab.eq

/-- A noncommutative Frattini kernel of order 32 with elementary center
of order eight cannot have both pointwise action properties. -/
theorem false_of_noncommutative_order32_pointwise_elementary_center_chart {N E Q ι : Type*}
    [Group N] [Group E] [Finite E] [Group Q] [LT ι]
    (S : GroupExtension N E Q) (x : ι → E) (hE : IsPGroup 2 E)
    (hΦ : S.inl.range = frattini E) (hword : Function.Surjective (elementaryExtensionWord S x))
    (hN : Nat.card N = 32) (hZ : Nat.card (center N) = 8) (hNnc : ¬ IsMulCommutative N)
    (hZ₂ : ∀ z : center N, z ^ 2 = 1)
    (hcenter : ∀ i (z : center N), S.conjAct (x i) (z : N) = (z : N))
    (hquot : ∀ i n, QuotientGroup.mk' (center N) (S.conjAct (x i) n) =
      QuotientGroup.mk' (center N) n) : False := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hindex := (center N).card_mul_index
  rw [hN, hZ, Subgroup.index_eq_card] at hindex
  have hQ : Nat.card (N ⧸ center N) = 4 := by omega
  exact hNnc (isMulCommutative_of_pointwise_elementary_center_chart S x hE hΦ hword hZ₂
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hQ) hcenter hquot)

end Erdos1160

/-- info: 'Erdos1160.false_of_noncommutative_order32_pointwise_elementary_center_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.false_of_noncommutative_order32_pointwise_elementary_center_chart
