module

public import Erdos1160.Order1512BlockLinear

import Erdos1160.ThirdLayerCommutatorPairing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.Order.Units
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The three linear complements at order 1512
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

local notation "Linear" => Perm (Fin 5) × (ZMod 7)ˣ
local notation "Scalars" => (ZMod 7)ˣ

/-- The unit 3 generates the six scalar multipliers. -/
def order1512ScalarGenerator : Scalars := ⟨3, 5, by decide, by decide⟩

local notation "η" => order1512ScalarGenerator

private def blockSwap : Perm (Fin 5) := swap 0 1
private def blockSwapCycle : Perm (Fin 5) := swap 0 1 * (swap 2 3 * swap 3 4)
private def blockDoubleSwap : Perm (Fin 5) := swap 0 1 * swap 2 3

/-- The full scalar image with a transposition on the five blocks. -/
def order1512LinearChartSwap : Subgroup Linear := zpowers (swap 0 1, η)

/-- The full scalar image with a transposition and a three-cycle on the five blocks. -/
def order1512LinearChartSwapCycle : Subgroup Linear :=
  zpowers (swap 0 1 * (swap 2 3 * swap 3 4), η)

/-- The order-three scalar image with a double transposition in its kernel. -/
def order1512LinearChartSplit : Subgroup Linear := zpowers (swap 0 1 * swap 2 3, η ^ 2)

private theorem order_six_of_small_powers {G : Type*} [Group G] (g : G)
    (h : g ^ 6 = 1) (hsmall : ∀ n : Fin 6, 0 < n.val → g ^ n.val ≠ 1) :
    orderOf g = 6 := by
  refine (orderOf_eq_iff (by decide : 0 < 6)).mpr ⟨h, ?_⟩
  exact fun n hn hpos => hsmall ⟨n, hn⟩ hpos

theorem order1512ScalarGenerator_order : orderOf η = 6 :=
  order_six_of_small_powers _ (by decide +kernel) (by decide +kernel)

private theorem card_order1512Scalars : Nat.card Scalars = 6 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [Nat.card_units, Nat.card_zmod]

private theorem scalarGenerator_square_order : orderOf (η ^ 2) = 3 := by
  have h : 2 ∣ orderOf η := by
    rw [order1512ScalarGenerator_order]
    decide
  rw [orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0) h, order1512ScalarGenerator_order]

private theorem block_sign (s : Perm (Fin 5)) :
    Perm.sign (order1512BlockLinearHom (s, (1 : Scalars))) = Perm.sign s := by
  have h : order1512BlockLinearHom (s, (1 : Scalars)) =
      (Equiv.prodCongrLeft (fun _ : ZMod 7 => s)).optionCongr := by
    apply Equiv.ext
    rintro (_ | ⟨i, x⟩)
    · rfl
    · change some (s i, (1 : ZMod 7) * x) = some (s i, x)
      rw [one_mul]
  rw [h, Equiv.optionCongr_sign, Perm.sign_prodCongrLeft, Finset.prod_const,
    Finset.card_univ, ZMod.card, Int.units_pow_eq_pow_mod_two, show 7 % 2 = 1 by decide, pow_one]

private theorem block_sign_scalar_generator (s : Perm (Fin 5)) :
    Perm.sign (order1512BlockLinearHom (s, η)) = Perm.sign s * (-1) := by
  have h : (s, η) = (s, (1 : Scalars)) * ((1 : Perm (Fin 5)), η) := by
    exact Prod.ext (mul_one s).symm (one_mul η).symm
  have hη : Perm.sign (order1512BlockLinearHom ((1 : Perm (Fin 5)), η)) = -1 := by
    decide +kernel
  rw [h, map_mul, Perm.sign_mul, block_sign, hη]

set_option maxHeartbeats 1000000 in
private theorem odd_block_conjugators :
    ∀ s : Perm (Fin 5), s ^ 6 = 1 → Perm.sign s = -1 →
      ∃ b : Perm (Fin 5), b * s = blockSwap * b ∨ b * s = blockSwapCycle * b := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem even_block_involution_conjugator :
    ∀ s : Perm (Fin 5), s ^ 2 = 1 → s ≠ 1 → Perm.sign s = 1 →
      ∃ b : Perm (Fin 5), b * s = blockDoubleSwap * b := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem cube_eq_one_of_commute_double_swap :
    ∀ s : Perm (Fin 5), s ^ 3 = 1 → s * blockDoubleSwap = blockDoubleSwap * s → s = 1 := by
  decide +kernel

private theorem conj_linear_apply (b s : Perm (Fin 5)) (u : Scalars) :
    MulAut.conj ((b, 1) : Linear) (s, u) = (b * s * b⁻¹, u) := by
  apply Prod.ext
  · rfl
  · change (1 : Scalars) * u * (1 : Scalars)⁻¹ = u
    rw [one_mul, inv_one, mul_one]

private theorem eq_zpowers_of_card_six {K : Subgroup Linear} (hK : Nat.card K = 6)
    {a : Linear} (ha : a ∈ K) (hord : orderOf a = 6) : K = zpowers a := by
  apply Eq.symm
  apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr ha)
  rw [hK, Nat.card_zpowers, hord]

private theorem card_six_map_block_conjugation {K : Subgroup Linear} (hK : Nat.card K = 6)
    (b : Perm (Fin 5)) : Nat.card (K.map (MulAut.conj ((b, 1) : Linear)).toMonoidHom) = 6 :=
  (Subgroup.card_map_of_injective (MulAut.conj ((b, 1) : Linear)).injective).trans hK

private theorem full_linear_scalar_chart (K : Subgroup Linear) (hK : Nat.card K = 6)
    (hf : Nat.card (K.map (MonoidHom.snd (Perm (Fin 5)) Scalars)) = 6)
    (heven : ∀ k ∈ K, Perm.sign (order1512BlockLinearHom k) = 1) :
    ∃ b : Perm (Fin 5),
      K.map (MulAut.conj ((b, 1) : Linear)).toMonoidHom = order1512LinearChartSwap ∨
      K.map (MulAut.conj ((b, 1) : Linear)).toMonoidHom = order1512LinearChartSwapCycle := by
  let f := MonoidHom.snd (Perm (Fin 5)) Scalars
  have htop : K.map f = ⊤ := Subgroup.eq_top_of_card_eq _ (hf.trans card_order1512Scalars.symm)
  have hmem : η ∈ K.map f := by
    rw [htop]
    exact Subgroup.mem_top _
  obtain ⟨g, hg, hscalar⟩ := Subgroup.mem_map.mp hmem
  let s := g.1
  have hpair : g = (s, η) := Prod.ext rfl hscalar
  have hsix : g ^ 6 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (hK ▸ K.orderOf_dvd_natCard hg)
  have hsix' : s ^ 6 = 1 := congrArg Prod.fst hsix
  have hodd : Perm.sign s = -1 := by
    have h := heven g hg
    rw [hpair, block_sign_scalar_generator] at h
    calc
      Perm.sign s = (Perm.sign s * (-1)) * (-1) := by
        rw [mul_assoc, Int.units_mul_self, mul_one]
      _ = -1 := by rw [h, one_mul]
  have hchart (b t : Perm (Fin 5)) (hb : b * s = t * b) (ho : orderOf ((t, η) : Linear) = 6) :
      K.map (MulAut.conj ((b, 1) : Linear)).toMonoidHom = zpowers (t, η) := by
    let c := (MulAut.conj ((b, 1) : Linear)).toMonoidHom
    have hconj : c g = (t, η) := by
      change MulAut.conj ((b, 1) : Linear) g = (t, η)
      rw [hpair, conj_linear_apply, hb, mul_assoc, mul_inv_cancel, mul_one]
    have hg' : (t, η) ∈ K.map c := Subgroup.mem_map.mpr ⟨g, hg, hconj⟩
    exact eq_zpowers_of_card_six (card_six_map_block_conjugation hK b) hg' ho
  obtain ⟨b, hb | hb⟩ := odd_block_conjugators s hsix' hodd
  · have ho : orderOf ((blockSwap, η) : Linear) = 6 :=
      order_six_of_small_powers _ (by decide +kernel) (by decide +kernel)
    exact ⟨b, Or.inl (hchart b blockSwap hb ho)⟩
  · have ho : orderOf ((blockSwapCycle, η) : Linear) = 6 :=
      order_six_of_small_powers _ (by decide +kernel) (by decide +kernel)
    exact ⟨b, Or.inr (hchart b blockSwapCycle hb ho)⟩

private theorem split_linear_scalar_chart (K : Subgroup Linear) (hK : Nat.card K = 6)
    (hf : Nat.card (K.map (MonoidHom.snd (Perm (Fin 5)) Scalars)) = 3)
    (heven : ∀ k ∈ K, Perm.sign (order1512BlockLinearHom k) = 1) :
    ∃ b : Perm (Fin 5),
      K.map (MulAut.conj ((b, 1) : Linear)).toMonoidHom = order1512LinearChartSplit := by
  let f := (MonoidHom.snd (Perm (Fin 5)) Scalars).comp K.subtype
  have hrange : Nat.card f.range = 3 := by
    change Nat.card ((MonoidHom.snd (Perm (Fin 5)) Scalars).comp K.subtype).range = 3
    rw [MonoidHom.range_comp, Subgroup.range_subtype, hf]
  have hker : Nat.card f.ker = 2 := by
    have h := Subgroup.card_ker_mul_card_range f
    rw [hrange, hK] at h
    omega
  let : IsCyclic Scalars :=
    isCyclic_of_orderOf_eq_card η (order1512ScalarGenerator_order.trans card_order1512Scalars.symm)
  have hR : f.range = zpowers (η ^ 2) := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [hrange, Nat.card_zpowers, scalarGenerator_square_order]
  have hmem : η ^ 2 ∈ f.range := by
    rw [hR]
    exact mem_zpowers _
  obtain ⟨y, hy⟩ := hmem
  let z := y ^ (4 : ℕ)
  have hzord : z ^ 3 = 1 := by
    have hy6 : y ^ 6 = 1 := hK ▸ pow_card_eq_one' (x := y)
    change (y ^ (4 : ℕ)) ^ (3 : ℕ) = 1
    rw [← pow_mul, show 4 * 3 = 6 * 2 by decide, pow_mul, hy6, one_pow]
  have hzscalar : (z : Linear).2 = η ^ 2 := by
    change f (y ^ (4 : ℕ)) = _
    rw [map_pow, hy]
    decide +kernel
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨a₀, ha₀⟩ := exists_prime_orderOf_dvd_card' (G := f.ker) 2 (by rw [hker])
  let a : K := a₀
  have hascalar : (a : Linear).2 = 1 := MonoidHom.mem_ker.mp a₀.property
  have hapair : (a : Linear) = ((a : Linear).1, 1) := Prod.ext rfl hascalar
  have haord : orderOf (a : Linear) = 2 :=
    (Subgroup.orderOf_coe a).trans ((Subgroup.orderOf_coe a₀).trans ha₀)
  have hapow : (a : Linear) ^ 2 = 1 := haord ▸ pow_orderOf_eq_one (a : Linear)
  have hablockpow : (a : Linear).1 ^ 2 = 1 := congrArg Prod.fst hapow
  have hablockne : (a : Linear).1 ≠ 1 := by
    intro h
    have ha' : (a : Linear) = 1 := Prod.ext h hascalar
    rw [ha', orderOf_one] at haord
    exact (by decide : 1 ≠ 2) haord
  have hasign : Perm.sign (a : Linear).1 = 1 := by
    have h := heven (a : Linear) a.property
    rwa [hapair, block_sign] at h
  obtain ⟨b, hb⟩ := even_block_involution_conjugator _ hablockpow hablockne hasign
  let c := (MulAut.conj ((b, 1) : Linear)).toMonoidHom
  have hac : c a = (blockDoubleSwap, 1) := by
    change MulAut.conj ((b, 1) : Linear) (a : Linear) = _
    rw [hapair, conj_linear_apply, hb, mul_assoc, mul_inv_cancel, mul_one]
  have hzcscalar : (c z).2 = η ^ 2 := by
    have hzpair : (z : Linear) = ((z : Linear).1, η ^ 2) := Prod.ext rfl hzscalar
    change (MulAut.conj ((b, 1) : Linear) (z : Linear)).2 = _
    rw [hzpair, conj_linear_apply]
  have hcentral : a ∈ center K := normal_card_two_le_center f.ker hker a₀.property
  have hcaz : z * a = a * z := mem_center_iff.mp hcentral z
  let j := c.comp K.subtype
  have hzc_pow : (c z).1 ^ 3 = 1 := by
    have h := congrArg j hzord
    rw [map_pow, map_one] at h
    exact congrArg Prod.fst h
  have hzc_comm : (c z).1 * blockDoubleSwap = blockDoubleSwap * (c z).1 := by
    have h := congrArg j hcaz
    rw [map_mul, map_mul] at h
    change c z * c a = c a * c z at h
    rw [hac] at h
    exact congrArg Prod.fst h
  have hzc : c z = (1, η ^ 2) :=
    Prod.ext (cube_eq_one_of_commute_double_swap _ hzc_pow hzc_comm) hzcscalar
  have ha' : (blockDoubleSwap, (1 : Scalars)) ∈ K.map c :=
    Subgroup.mem_map.mpr ⟨a, a.property, hac⟩
  have hz' : ((1 : Perm (Fin 5)), η ^ 2) ∈ K.map c :=
    Subgroup.mem_map.mpr ⟨z, z.property, hzc⟩
  have hg : (blockDoubleSwap, η ^ 2) ∈ K.map c := by
    have h := (K.map c).mul_mem ha' hz'
    have heq : ((blockDoubleSwap, 1) : Linear) * (1, η ^ 2) = (blockDoubleSwap, η ^ 2) :=
      Prod.ext (mul_one _) (one_mul _)
    exact heq ▸ h
  have ho : orderOf ((blockDoubleSwap, η ^ 2) : Linear) = 6 :=
    order_six_of_small_powers _ (by decide +kernel) (by decide +kernel)
  exact ⟨b, eq_zpowers_of_card_six (card_six_map_block_conjugation hK b) hg ho⟩

/-- A linear complement with a nontrivial scalar three-part has one of three block charts. -/
theorem exists_order1512_linear_chart (K : Subgroup Linear) (hK : Nat.card K = 6)
    (hthree : 3 ∣ Nat.card (K.map (MonoidHom.snd (Perm (Fin 5)) Scalars)))
    (heven : ∀ k ∈ K, Perm.sign (order1512BlockLinearHom k) = 1) :
    ∃ b : Perm (Fin 5),
      K.map (MulAut.conj ((b, 1) : Linear)).toMonoidHom = order1512LinearChartSwap ∨
      K.map (MulAut.conj ((b, 1) : Linear)).toMonoidHom = order1512LinearChartSwapCycle ∨
      K.map (MulAut.conj ((b, 1) : Linear)).toMonoidHom = order1512LinearChartSplit := by
  let R := K.map (MonoidHom.snd (Perm (Fin 5)) Scalars)
  have hR : Nat.card R ≤ 6 := card_order1512Scalars ▸ R.card_le_card_group
  have hpositive : 0 < Nat.card R := Nat.card_pos
  change 3 ∣ Nat.card R at hthree
  have hcases : Nat.card R = 3 ∨ Nat.card R = 6 := by omega
  rcases hcases with h | h
  · obtain ⟨b, hb⟩ := split_linear_scalar_chart K hK h heven
    exact ⟨b, Or.inr (Or.inr hb)⟩
  · obtain ⟨b, hb | hb⟩ := full_linear_scalar_chart K hK h heven
    · exact ⟨b, Or.inl hb⟩
    · exact ⟨b, Or.inr (Or.inl hb)⟩

end Erdos1160
