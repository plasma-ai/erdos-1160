module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-!
# Comparison subgroups for actions on a group of order three

A character on the action kernel can be replaced by its difference from
its conjugate. The difference is equivariant and retains its values on
the two copies of the kernel.
-/

@[expose] public section

namespace Erdos1160

local notation "C₃" => Multiplicative (ZMod 3)

private theorem inv_div_self_c3 (n : C₃) : n⁻¹ / n = n := by
  exact (by decide +kernel : ∀ n : C₃, n⁻¹ / n = n) n

private theorem eq_one_of_eq_inv_c3 (n : C₃) (hn : n = n⁻¹) : n = 1 := by
  exact (by decide +kernel : ∀ n : C₃, n = n⁻¹ → n = 1) n hn

private theorem c3_aut_apply_eq_inv_of_ne_one (e : MulAut C₃) (h : e ≠ 1) (n : C₃) :
    e n = n⁻¹ := by
  let z : C₃ := Multiplicative.ofAdd 1
  have hcases : ∀ a : C₃, a = 1 ∨ a = z ∨ a = z⁻¹ := by decide +kernel
  have hz : z ≠ 1 := by decide +kernel
  rcases hcases (e z) with he | he | he
  · exact (hz (e.injective (he.trans e.map_one.symm))).elim
  · exfalso
    apply h
    ext x
    rcases hcases x with rfl | rfl | rfl
    · simp
    · exact he
    · simp only [map_inv, he, MulAut.one_apply]
  · rcases hcases n with rfl | rfl | rfl
    · simp
    · exact he
    · simp only [map_inv, he]

private theorem comparison_subgroup_of_coset_character {G : Type*} [Group G]
    {H : Subgroup G} [H.Normal] (χ : H →* C₃) (J : Bool → C₃ →* H)
    (hJ : ∀ b n, χ (J b n) = if b then n⁻¹ else n)
    (t : G) (ht : t ∉ H ∨ t = 1) (htcoset : ∀ g : G, g ∈ H ∨ g * t⁻¹ ∈ H)
    (htSq : ∃ ht₂ : t ^ 2 ∈ H, χ ⟨t ^ 2, ht₂⟩ = 1)
    (hConj : ∀ x : H, χ x = 1 → χ (MulAut.conjNormal t x) = 1) :
    ∃ K : Subgroup G, ∀ b,
      (∀ n, ((J b n : H) : G) ∈ K ↔ n = 1) ∧
        ∀ f : G, ∃ n, ((J b n : H) : G) * f ∈ K := by
  let K₀ := χ.ker.map H.subtype
  have hmem (x : G) : x ∈ K₀ ↔ ∃ hx : x ∈ H, χ ⟨x, hx⟩ = 1 := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.property, MonoidHom.mem_ker.mp ha⟩
    · rintro ⟨hx, he⟩
      exact ⟨⟨x, hx⟩, MonoidHom.mem_ker.mpr he, rfl⟩
  have hK₀ : K₀ ≤ H := fun x hx => ((hmem x).mp hx).choose
  have hconj (x : G) (hx : x ∈ K₀) : t * x * t⁻¹ ∈ K₀ := by
    obtain ⟨hxH, hxχ⟩ := (hmem x).mp hx
    exact ⟨MulAut.conjNormal t ⟨x, hxH⟩, MonoidHom.mem_ker.mpr (hConj ⟨x, hxH⟩ hxχ), rfl⟩
  have hsq : t ^ 2 ∈ K₀ := (hmem _).mpr htSq
  let K : Subgroup G :=
    { carrier := {g | g ∈ K₀ ∨ g * t⁻¹ ∈ K₀}
      one_mem' := Or.inl K₀.one_mem
      mul_mem' := by
        intro a b ha hb
        change a ∈ K₀ ∨ a * t⁻¹ ∈ K₀ at ha
        change b ∈ K₀ ∨ b * t⁻¹ ∈ K₀ at hb
        change a * b ∈ K₀ ∨ (a * b) * t⁻¹ ∈ K₀
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact Or.inl (K₀.mul_mem ha hb)
        · exact Or.inr (by simpa only [mul_assoc] using K₀.mul_mem ha hb)
        · exact Or.inr ((show (a * t⁻¹) * (t * b * t⁻¹) = a * b * t⁻¹ by group) ▸
            K₀.mul_mem ha (hconj b hb))
        · exact Or.inl ((show (a * t⁻¹) * (t * (b * t⁻¹) * t⁻¹) * t ^ 2 = a * b by group) ▸
            K₀.mul_mem (K₀.mul_mem ha (hconj (b * t⁻¹) hb)) hsq)
      inv_mem' := by
        intro a ha
        change a ∈ K₀ ∨ a * t⁻¹ ∈ K₀ at ha
        change a⁻¹ ∈ K₀ ∨ a⁻¹ * t⁻¹ ∈ K₀
        rcases ha with ha | ha
        · exact Or.inl (K₀.inv_mem ha)
        · exact Or.inr ((show (t ^ 2)⁻¹ * (t * (a * t⁻¹)⁻¹ * t⁻¹) = a⁻¹ * t⁻¹ by group) ▸
            K₀.mul_mem (K₀.inv_mem hsq) (hconj _ (K₀.inv_mem ha))) }
  have hinter (x : G) (hx : x ∈ H) : x ∈ K ↔ x ∈ K₀ := by
    change x ∈ K₀ ∨ x * t⁻¹ ∈ K₀ ↔ x ∈ K₀
    refine ⟨fun h => h.elim id ?_, Or.inl⟩
    intro h
    rcases ht with ht | ht
    · exact (ht ((show (x * t⁻¹)⁻¹ * x = t by group) ▸
        H.mul_mem (H.inv_mem (hK₀ h)) hx)).elim
    · simpa only [ht, inv_one, mul_one] using h
  refine ⟨K, fun b => ⟨?_, ?_⟩⟩
  · intro n
    constructor
    · intro h
      have he := ((hmem _).mp ((hinter _ (J b n).property).mp h)).choose_spec
      change χ (J b n) = 1 at he
      rw [hJ] at he
      cases b <;> simpa using he
    · rintro rfl
      simp [map_one, K.one_mem]
  · intro f
    have hcorrect (x : H) : ∃ n, ((J b n : H) : G) * (x : G) ∈ K₀ := by
      let n := if b then χ x else (χ x)⁻¹
      refine ⟨n, ⟨J b n * x, MonoidHom.mem_ker.mpr ?_, rfl⟩⟩
      rw [map_mul, hJ]
      cases b <;> simp [n]
    rcases htcoset f with hf | hf
    · obtain ⟨n, hn⟩ := hcorrect ⟨f, hf⟩
      exact ⟨n, Or.inl hn⟩
    · obtain ⟨n, hn⟩ := hcorrect ⟨f * t⁻¹, hf⟩
      exact ⟨n, Or.inr (by simpa only [mul_assoc] using hn)⟩

/-- A character on the action kernel gives a subgroup that meets each coset of
either indicated order-three subgroup in exactly one element. -/
theorem exists_comparison_subgroup_of_c3_action {G : Type*} [Group G]
    (ψ : G →* MulAut C₃) (η : ψ.ker →* C₃) (J : Bool → C₃ →* ψ.ker)
    (hJ : ∀ b n, η (J b n) = if b then n⁻¹ else n)
    (hConjJ : ∀ (t : G) b n, MulAut.conjNormal t (J b n) = J b (ψ t n)) :
    ∃ K : Subgroup G, ∀ b,
      (∀ n, ((J b n : ψ.ker) : G) ∈ K ↔ n = 1) ∧
        ∀ f : G, ∃ n, ((J b n : ψ.ker) : G) * f ∈ K := by
  classical
  by_cases h : ∃ t : G, ψ t ≠ 1
  · obtain ⟨t, ht⟩ := h
    let c := MulAut.conjNormal (H := ψ.ker) t
    have hInv (n : C₃) : ψ t n = n⁻¹ := c3_aut_apply_eq_inv_of_ne_one (ψ t) ht n
    have ht2 : t ^ 2 ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_pow, pow_two]
      ext n
      rw [MulAut.mul_apply, hInv, hInv, inv_inv, MulAut.one_apply]
    let χ : ψ.ker →* C₃ := (η.comp c.toMonoidHom) / η
    have hc2 (x : ψ.ker) : c (c x) = MulAut.conj (⟨t ^ 2, ht2⟩ : ψ.ker) x := by
      apply Subtype.ext
      simp only [c, MulAut.conjNormal_apply, MulAut.conj_apply, pow_two, Subgroup.coe_mul,
        Subgroup.coe_inv]
      group
    have hχ (x : ψ.ker) : χ (c x) = (χ x)⁻¹ := by
      change η (c (c x)) / η (c x) = (η (c x) / η x)⁻¹
      rw [hc2, MulAut.conj_apply, map_mul, map_mul, map_inv, inv_div]
      simp [mul_comm]
    have hcPow : c (⟨t ^ 2, ht2⟩ : ψ.ker) = ⟨t ^ 2, ht2⟩ := by
      apply Subtype.ext
      change t * t ^ 2 * t⁻¹ = t ^ 2
      group
    have hsq : χ ⟨t ^ 2, ht2⟩ = 1 := by
      have hEq := hχ ⟨t ^ 2, ht2⟩
      rw [hcPow] at hEq
      exact eq_one_of_eq_inv_c3 _ hEq
    have hJ' (b : Bool) (n : C₃) : χ (J b n) = if b then n⁻¹ else n := by
      change η (c (J b n)) / η (J b n) = _
      rw [show c (J b n) = J b (ψ t n) from hConjJ t b n, hInv, map_inv, map_inv,
        inv_div_self_c3, hJ]
    refine comparison_subgroup_of_coset_character χ J hJ' t (Or.inl ht) ?_ ⟨ht2, hsq⟩ ?_
    · intro f
      by_cases hf : ψ f = 1
      · exact Or.inl (MonoidHom.mem_ker.mpr hf)
      · right
        have hft : ψ f = ψ t := by
          ext n
          rw [c3_aut_apply_eq_inv_of_ne_one (ψ f) hf, hInv]
        rw [MonoidHom.mem_ker, map_mul, map_inv, hft, mul_inv_cancel]
    · intro x hx
      rw [show MulAut.conjNormal t x = c x from rfl, hχ, hx, inv_one]
  · have htriv : ∀ t : G, ψ t = 1 := by simpa only [not_exists, not_ne_iff] using h
    refine comparison_subgroup_of_coset_character η J hJ 1 (Or.inr rfl)
      (fun g => Or.inl (MonoidHom.mem_ker.mpr (htriv g))) ?_ ?_
    · refine ⟨by simp, ?_⟩
      have he (hp : (1 : G) ^ 2 ∈ ψ.ker) : (⟨1 ^ 2, hp⟩ : ψ.ker) = 1 :=
        Subtype.ext (one_pow 2)
      rw [he, map_one]
    · intro x hx
      simpa using hx

end Erdos1160
