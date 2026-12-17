module

public import Erdos1160.PairedPrimeFusionObstruction
import all Erdos1160.PairedPrimeFusionObstruction

@[expose] public section

open Finset
open scoped Classical

namespace Erdos1160.PairedPrime

/-- Each inverse pair gives an edge between consecutive nonprincipal character degrees. -/
structure DegreeGraph (n p k : ℕ) (α : Type*) where
  degree : α → ℕ
  left : Fin k → α
  right : Fin k → α
  min_degree : ∀ x, 2 ≤ degree x
  degree_dvd : ∀ x, degree x ∣ n
  step : ∀ i, degree (right i) = degree (left i) + 1
  congruence : ∀ x, (p : ℤ) ∣ (degree x : ℤ) + 2 * ∑ i : Fin k,
    ((if left i = x then (1 : ℤ) else 0) - (if right i = x then (1 : ℤ) else 0))

/-- The degree graph together with the signed restriction column for each edge. -/
theorem exists_degreeGraph_with_restriction {p k n : ℕ} [Fact p.Prime] (hp : 2 < p) (hpk : p = 2 * k + 1)
    {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G] (hG : Nat.card G = n)
    (x : G) (horder : orderOf x = p)
    (hcent : ∀ a : ZMod p, a ≠ 0 →
      Nat.card (Subgroup.centralizer ({x ^ a.val} : Set G)) = p)
    (hfusion : ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 →
      (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a)) :
    ∃ (g : DegreeGraph n p k {χ : Irr G // χ ≠ Irr.one}) (m : Irr G → ZMod p → ℕ),
      (∀ χ, g.degree χ = χ.val.degreeNat) ∧
      (∀ χ a, χ (x ^ a.val) = ∑ j, (m χ j : ℂ) * phase j a) ∧
      (∀ i : Fin k, (m Irr.one 0 : ℤ) - m Irr.one (rep p i) = 1) ∧
      ∀ (i : Fin k) (χ : {χ : Irr G // χ ≠ Irr.one}),
        (m χ.val 0 : ℤ) - m χ.val (rep p i) =
          (if g.left i = χ then 1 else 0) - (if g.right i = χ then 1 else 0) := by
  classical
  obtain ⟨m,hm,hsym,hrows⟩ := representation_columns hp x horder hcent hfusion
  let T : Irr G := Irr.one
  let X := {χ : Irr G // χ ≠ T}
  let w (i : Fin k) (χ : Irr G) : ℤ := (m χ 0 : ℤ) - m χ (rep p i)
  have hrep (i : Fin k) : rep p i ≠ 0 := by
    change ((i.val + 1 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := i.isLt; omega)
  have hdegree (χ : Irr G) : χ.degreeNat = m χ 0 + 2 * ∑ i : Fin k, m χ (rep p i) := by
    have h := hm χ 0
    simp only [ZMod.val_zero, pow_zero, phase_zero_right, mul_one, Irr.degreeNat_spec] at h
    have hd : χ.degreeNat = ∑ j, m χ j := by exact_mod_cast h
    exact hd.trans (sum_paired hpk (m χ) (hsym χ))
  have hone : T.degreeNat = 1 := by
    have h : (T.degreeNat : ℂ) = 1 := by rw [← T.degreeNat_spec]; exact Irr.one_apply _
    exact_mod_cast h
  have hlinear (χ : Irr G) (hχ : χ.degreeNat = 1) : m χ 0 = 1 ∧ ∀ i : Fin k, m χ (rep p i) = 0 := by
    have h := hdegree χ
    have hs : ∑ i : Fin k, m χ (rep p i) = 0 := by omega
    refine ⟨by omega, fun i => ?_⟩
    have hi := single_le_sum (f := fun j : Fin k => m χ (rep p j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hwone (i : Fin k) : w i T = 1 := by
    obtain ⟨h₀,hi⟩ := hlinear T hone
    simp [w,h₀,hi]
  have hmin (χ : X) : 2 ≤ χ.val.degreeNat := by
    by_contra h
    have hp := χ.val.degreeNat_pos
    have he : χ.val.degreeNat = 1 := by omega
    obtain ⟨h₀,hi⟩ := hlinear χ.val he
    have hz (j : ZMod p) (hj : j ≠ 0) : m χ.val j = 0 := by
      obtain ⟨i,hi' | hi'⟩ := covers_nonzero hpk j hj
      · rw [hi',hi]
      · rw [hi',hsym,hi]
    have hv := hm χ.val 1
    rw [sum_eq_single 0 (fun j _ hj => by simp [hz j hj]) (by simp)] at hv
    have h1 : (1 : ZMod p).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    have hmem : x ∈ χ.val.ker := by
      apply (Irr.mem_ker_iff χ.val x).mpr
      simpa [h1,h₀,phase_zero_left,χ.val.degreeNat_spec,he] using hv
    rcases Subgroup.Normal.eq_bot_or_eq_top χ.val.ker with hk | hk
    · rw [hk,Subgroup.mem_bot] at hmem
      rw [hmem,orderOf_one] at horder
      omega
    · exact χ.property (Irr.eq_one_of_ker_eq_top χ.val hk)
  have hd (χ : X) : χ.val.degreeNat ∣ n := by
    obtain ⟨d,hχ,hd⟩ := Irr.exists_degree_dvd_card χ.val
    have he : χ.val.degreeNat = d := by exact_mod_cast χ.val.degreeNat_spec.symm.trans hχ
    rwa [he,← hG]
  have hnorm (i : Fin k) : ∑ χ : X, w i χ.val ^ 2 = 2 := by
    have h : ∑ χ, w i χ ^ 2 = 3 := (hrows (rep p i) (hrep i)).1
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ => w i χ ^ 2) T, hwone] at h
    linarith
  have hweight (i : Fin k) : ∑ χ : X, (χ.val.degreeNat : ℤ) * w i χ.val = -1 := by
    have h : ∑ χ, (χ.degreeNat : ℤ) * w i χ = 0 := (hrows (rep p i) (hrep i)).2
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ : Irr G => (χ.degreeNat : ℤ) * w i χ) T,
      hwone,hone] at h
    norm_num at h
    linarith
  choose a b hstep huv using fun i =>
    exists_character_degree_edge (fun χ : X => χ.val.degreeNat) hmin (fun χ => w i χ.val)
      (hnorm i) (hweight i)
  refine ⟨⟨_,a,b,hmin,hd,hstep,fun χ => ?_⟩,m,fun _ => rfl,hm,hwone,huv⟩
  have hev (i : Fin k) : (@ite ℤ (a i = χ) (Classical.propDecidable _) 1 0 -
      @ite ℤ (b i = χ) (Classical.propDecidable _) 1 0) = w i χ.val := by
    rw [huv i χ]
    split_ifs <;> rfl
  simp_rw [hev]
  have h : (χ.val.degreeNat : ℤ) = (m χ.val 0 : ℤ) + 2 * ∑ i : Fin k, (m χ.val (rep p i) : ℤ) := by
    exact_mod_cast hdegree χ.val
  refine ⟨(m χ.val 0 : ℤ), ?_⟩
  simp only [w,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hp : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hpk
  rw [hp]
  linear_combination h

/-- Orthogonality and restriction to a cyclic Sylow subgroup give the degree graph. -/
theorem exists_degreeGraph {p k n : ℕ} [Fact p.Prime] (hp : 2 < p) (hpk : p = 2 * k + 1)
    {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G] (hG : Nat.card G = n)
    (x : G) (horder : orderOf x = p)
    (hcent : ∀ a : ZMod p, a ≠ 0 →
      Nat.card (Subgroup.centralizer ({x ^ a.val} : Set G)) = p)
    (hfusion : ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 →
      (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a)) :
    Nonempty (DegreeGraph n p k {χ : Irr G // χ ≠ Irr.one}) := by
  obtain ⟨g, _⟩ := exists_degreeGraph_with_restriction hp hpk hG x horder hcent hfusion
  exact ⟨g⟩

end Erdos1160.PairedPrime
