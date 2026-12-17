module

public import Erdos1160.SimpleCharacterTest

import Erdos1160.PrimeDegreeBasics
import all Erdos1160.PrimeSylowNormalizerIncidence

/-!
# Involution values at order 26880

The normalizers of Sylow subgroups of orders five and seven exclude
64 Sylow seven-subgroups. The other possibilities give two multipliers,
three exceptional characters and one common nonprincipal character.
-/

@[expose] public section

open Finset Subgroup Erdos1160.SeedThirteen Erdos1160.CharacterRows

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem seven_normalizer {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    (hn : Nat.card G = 26880) (hns : ¬ Group.IsSolvable G) (Q : Sylow 7 G) :
    Nat.card Q = 7 ∧
      (Nat.card (normalizer (Q : Set G)) = 224 ∨ Nat.card (normalizer (Q : Set G)) = 28) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp (P : Sylow 5 G) := actual_incidence_conditions 3 (a := 5376)
    (by decide) hn (by decide) (by decide) hns P
  obtain ⟨hQ, hN, hr, hc⟩ := actual_incidence_conditions 3 (a := 3840)
    (by decide) hn (by decide) (by decide) hns Q
  have ht : ∀ r ∈ socleFactoredDivisors 3840, primeSylowIncidenceConditions 3 26880 7 r →
      26880 / r = 224 ∨ 26880 / r = 28 ∨ 26880 / r = 420 := by decide +kernel
  rw [socleFactoredDivisors_eq] at ht
  refine ⟨hQ, ?_⟩
  rcases ht _ hr hc with h | h | h
  · exact Or.inl (hN.trans h)
  · exact Or.inr (hN.trans h)
  have he := hN.trans h
  obtain ⟨c, hc, hm, P, d, hd, hm', hprod⟩ := exists_normalizer_incidence_of_coprime_primes
    (p := 5) Q hQ (fun P => (hp P).1) (by decide) (by rw [he]; decide)
  obtain ⟨_, hM, hr', hc'⟩ := hp P
  rw [he] at hc hprod
  rw [hM] at hd hprod
  have hbad : ∀ r ∈ socleFactoredDivisors 5376, primeSylowIncidenceConditions 3 26880 5 r →
      ∀ c ∈ (420 / 5 : ℕ).divisors, c ≡ 1 [MOD 5] →
        ∀ d ∈ socleFactoredDivisors (26880 / r / 7), d ≡ 1 [MOD 7] →
          420 * d ≠ 26880 / r * c := by decide +kernel
  simp only [socleFactoredDivisors_eq] at hbad
  exact (hbad _ hr' hc' c hc hm d hd hm' hprod).elim

variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] in
private theorem one_entry (S : Finset α) (v : α → ℤ) (hn : ∑ z ∈ S, v z ^ 2 = 1) :
    ∃ x ∈ S, (v x = 1 ∨ v x = -1) ∧ ∀ z ∈ S, z ≠ x → v z = 0 := by
  have hex : ∃ x ∈ S, v x ≠ 0 := by
    by_contra! h
    have hzero : ∑ z ∈ S, v z ^ 2 = 0 := sum_eq_zero fun z hz => by rw [h z hz]; decide
    omega
  obtain ⟨x, hx, hne⟩ := hex
  have hle := (single_le_sum (fun z _ => sq_nonneg (v z)) hx).trans_eq hn
  have hp := sq_pos_of_ne_zero hne
  have he : v x ^ 2 = 1 := by omega
  refine ⟨x, hx, sq_eq_one_iff.mp he, ?_⟩
  intro z hz hzx
  have hn' : ∑ z ∈ S.erase x, v z ^ 2 = 0 := by rw [sum_erase_eq_sub hx, hn, he, sub_self]
  have hl := (single_le_sum (fun k _ => sq_nonneg (v k)) (mem_erase.mpr ⟨hzx, hz⟩)).trans_eq hn'
  exact sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg _))

private theorem degrees_of_two_multipliers (c : ℕ) (hc : 2 ∣ c) (d : α → ℕ) (e : α)
    (he : d e = 1) (hd : ∀ z, z ≠ e → d z ∈ degreeTable 26880)
    (v : α → ℤ) (s h : ℤ) (D : ℕ) (E : Finset α)
    (hs : s = 1 ∨ s = -1) (hve : v e = 1) (hne : e ∉ E) (hk : E.card = 3)
    (hE : ∀ z ∈ E, d z = D ∧ v z = h)
    (hn : (∑ z, v z ^ 2) + 2 * s * h = 2)
    (hw : (∑ z, (d z : ℤ) * v z) + (D : ℤ) * s = 0)
    (hr : ∀ z, z ≠ e → DegreeResidue 7 c 0 (d z) (v z - if z ∈ E then 2 * s else 0)) :
    h = 0 ∧ D = 16 ∧ ∃ x, x ∉ E ∧ x ≠ e ∧ d x = 15 ∧ (v x = 1 ∨ v x = -1) := by
  let S := univ.erase e \ E
  have hsub : E ⊆ univ.erase e :=
    fun z hz => mem_erase.mpr ⟨fun h => hne (h ▸ hz), mem_univ _⟩
  have hsum (f : α → ℤ) (a : ℤ) (ha : ∀ z ∈ E, f z = a) :
      ∑ z ∈ S, f z = (∑ z, f z) - f e - 3 * a := by
    have hb := sum_sdiff hsub (f := f)
    rw [sum_congr rfl ha, sum_const, nsmul_eq_mul, hk, sum_erase_eq_sub (mem_univ e)] at hb
    exact eq_sub_of_add_eq (by simpa using hb)
  have hm : ∑ z ∈ S, v z ^ 2 = 1 - 2 * s * h - 3 * h ^ 2 := by
    rw [hsum _ (h ^ 2) (fun z hz => by rw [(hE z hz).2]), hve]
    linarith
  have ht : ∑ z ∈ S, (d z : ℤ) * v z = -1 - D * (3 * h + s) := by
    rw [hsum _ ((D : ℤ) * h) (fun z hz => by rw [(hE z hz).1, (hE z hz).2]), he, hve]
    push_cast
    linarith
  have hpos := sum_nonneg (s := S) fun z _ => sq_nonneg (v z)
  have hh : h = 0 := by
    by_contra hne'
    have hsq : 1 ≤ h ^ 2 := by have := sq_pos_of_ne_zero hne'; omega
    have hs' : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hz : ∑ z ∈ S, v z ^ 2 = 0 := by nlinarith [sq_nonneg (s + h)]
    have hv (z : α) (hz' : z ∈ S) : v z = 0 := by
      have hl := (single_le_sum (fun k _ => sq_nonneg (v k)) hz').trans_eq hz
      exact sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg _))
    rw [sum_eq_zero (fun z hz => by rw [hv z hz, mul_zero])] at ht
    have heq : h = -s := by nlinarith [sq_nonneg (s + h)]
    rw [heq] at ht
    rcases hs with rfl | rfl <;> norm_num at ht <;> omega
  subst h
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_add] at hm ht
  obtain ⟨x, hx, hv, hrest⟩ := one_entry S v hm
  rw [sum_eq_single_of_mem x hx (fun z hz hzx => by rw [hrest z hz hzx, mul_zero])] at ht
  obtain ⟨hx', hxE⟩ := mem_sdiff.mp hx
  have hxe := (mem_erase.mp hx').1
  have hxr := hr x hxe
  rw [ite_eq_right hxE, sub_zero] at hxr
  have hxn : ¬ (7 : ℤ) ∣ v x := by rcases hv with h | h <;> rw [h] <;> decide
  obtain ⟨hcong, hlow, _⟩ := hxr.resolve_left hxn
  have h14 : 14 ≤ d x := hlow.resolve_left (by omega)
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < E.card by omega)
  have hD : D ∈ degreeTable 26880 := (hE z hz).1 ▸ hd z (fun h => hne (h ▸ hz))
  have hcheck : ∀ d ∈ degreeTable 26880, 14 ≤ d →
      ∀ b ∈ ({1, -1} : Finset ℤ), (7 : ℤ) ∣ (d : ℤ) - b →
        ((d : ℤ) * b + 1).natAbs ∈ degreeTable 26880 →
        d = 15 ∧ ((d : ℤ) * b + 1).natAbs = 16 := by decide +kernel
  have hd' : ((d x : ℤ) * v x + 1).natAbs = D := by
    rw [ht]
    rcases hs with rfl | rfl <;> simp
    omega
  obtain ⟨hx15, h16⟩ := hcheck _ (hd x hxe) h14 (v x) (by simp [hv]) hcong (hd' ▸ hD)
  exact ⟨rfl, hd'.symm.trans h16, x, hxE, hxe, hx15, hv⟩

private theorem traces_incompatible (u : ℕ) (hu : 0 < u) (f : α → ℤ)
    (hbound : (u : ℤ) * (∑ z, f z ^ 2) ≤ 26880)
    (E : Finset α) (hk : E.card = 3) (x : α) (hx : x ∉ E)
    (h15 : TraceAtInvolution 7 u 15 (f x)) (h16 : ∀ z ∈ E, TraceAtInvolution 7 u 16 (f z)) :
    False := by
  obtain ⟨hl, hh, hm, hp, hd⟩ := h15
  norm_num at hl hh hm hp hd
  have hfx : f x = -13 := by omega
  have hfe (z : α) (hz : z ∈ E) : f z = -12 := by
    obtain ⟨hl', hh', hm', hp', _⟩ := h16 z hz
    norm_num at hl' hh' hm' hp'
    omega
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < E.card by omega)
  have hd' := (h16 z hz).2.2.2.2
  rw [hfe z hz] at hd'
  rw [hfx] at hd
  norm_num at hd'
  have hu' : 60 ≤ (u : ℤ) := by omega
  have hsum := sum_le_univ_sum_of_nonneg (s := insert x E) (fun z => sq_nonneg (f z))
  rw [sum_insert hx, hfx, sum_congr rfl (show ∀ z ∈ E, f z ^ 2 = (144 : ℤ) from
    fun z hz => by rw [hfe z hz]; decide), sum_const, hk] at hsum
  norm_num at hsum
  nlinarith only [hbound, mul_le_mul hu' hsum (by decide) (by omega)]

/-- Three degree-sixteen characters and one degree-fifteen character
exceed the sum of squares at any possible involution class. -/
theorem simple_26880_eq_zero : gWith (fun G => IsSimpleGroup G) 26880 = 0 := by
  classical
  change (classesWith (fun G => IsSimpleGroup G) 26880).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ _)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G, ⟨hG, hi⟩, rfl⟩
  let : IsSimpleGroup G := hi
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fintype G := Fintype.ofFinite G
  have hns : ¬ Group.IsSolvable G := by
    intro h
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
    have hp := IsSimpleGroup.prime_card (α := G)
    rw [hG] at hp
    have := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 26880)
    omega
  let Q : Sylow 7 G := default
  obtain ⟨hQ, hN⟩ := seven_normalizer hG hns Q
  obtain ⟨t, c, ht, hdiv, hsize, _, v, s, h, D, E, hs, hve, hne, hk, hE, hnorm, hw,
    u, hu, f, hsum, _, htr, hr⟩ := prime_character_constraints hns Q hQ
  rw [hsize] at hN
  have hand : t = 2 ∧ 2 ∣ c := by
    have hd : t ∈ (6 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdiv, by decide⟩
    have hh : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6 := by
      have : ∀ j ∈ (6 : ℕ).divisors, j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6 := by decide
      exact this t hd
    rcases hh with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨rfl, hc⟩ := hand
  have hk' : E.card = 3 := by omega
  have hone : (Irr.one : Irr G).degreeNat = 1 := by
    have h : ((Irr.one : Irr G).degreeNat : ℂ) = 1 := by
      rw [← Irr.degreeNat_spec]
      exact Irr.one_apply _
    exact_mod_cast h
  have hd (z : Irr G) (hz : z ≠ Irr.one) : z.degreeNat ∈ degreeTable 26880 := by
    apply mem_degreeTable (by decide)
    rw [← hG]
    exact degree_bounds hns (by rw [hG]; decide) z hz
  norm_num only [Nat.cast_ofNat] at hnorm hr htr
  obtain ⟨rfl, rfl, x, hx, hxe, hd15, hv⟩ := degrees_of_two_multipliers c hc Irr.degreeNat
    Irr.one hone hd v s h D E hs hve hne hk' hE hnorm hw (hr 0 (Or.inl rfl))
  rw [hG] at hsum
  refine traces_incompatible u (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hu).1
    Nat.card_pos) f hsum E hk' x hx ?_ ?_
  · rw [← hd15]
    apply htr x hxe hc
    rw [ite_eq_right hx, sub_zero]
    rcases hv with h | h <;> rw [h] <;> decide
  · intro z hz
    rw [← (hE z hz).1]
    apply htr z (fun he => hne (he ▸ hz)) hc
    rw [ite_eq_left hz, (hE z hz).2]
    rcases hs with rfl | rfl <;> decide

end Erdos1160.SeedFifteen
