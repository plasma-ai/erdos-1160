module

public import Erdos1160.NormalPrimeCoreCharacteristic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Pulling back a normal subgroup of index two over a binary core
-/

@[expose] public section

namespace Erdos1160

/-- The pullback of a normal subgroup of index two retains a characteristic
binary kernel over a quotient with trivial binary core. -/
theorem exists_indexTwo_subgroup_binary_core_quotient
    {G Q : Type*} [Group G] [Finite G] [Group Q] [Finite Q] {r : ℕ}
    (f : G →* Q) (hf : Function.Surjective f) (hker : Nat.card f.ker = 2 ^ r)
    (hcore : ∀ H : Subgroup Q, H.Normal → IsPGroup 2 H → H = ⊥)
    (Q₀ : Subgroup Q) [Q₀.Normal] (hindex : Q₀.index = 2) :
    ∃ G₀ : Subgroup G, G₀.Normal ∧ G₀.index = 2 ∧ Nat.card G₀ = Nat.card Q₀ * 2 ^ r ∧
      ∃ f₀ : G₀ →* Q₀, Function.Surjective f₀ ∧ Nat.card f₀.ker = 2 ^ r ∧
        f₀.ker.Characteristic ∧ (∀ P : Sylow 2 G₀, P.normalCore = f₀.ker) ∧
        (∀ H : Subgroup Q₀, H.Normal → IsPGroup 2 H → H = ⊥) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G₀ := Q₀.comap f
  let f₀ : G₀ →* Q₀ := f.subgroupComap Q₀
  have hf₀ : Function.Surjective f₀ := f.subgroupComap_surjective Q₀ hf
  have hKer : f₀.ker = f.ker.subgroupOf G₀ := by
    ext x
    change f₀ x = 1 ↔ f x = 1
    exact Subtype.ext_iff
  have hfG : f.ker ≤ G₀ := by
    intro x hx
    change f x ∈ Q₀
    rw [MonoidHom.mem_ker.mp hx]
    exact Q₀.one_mem
  have hKcard : Nat.card f₀.ker = 2 ^ r := by
    rw [hKer]
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hfG).toEquiv).trans hker
  have hcore₀ (H : Subgroup Q₀) (hH : H.Normal) (hp : IsPGroup 2 H) : H = ⊥ := by
    let : H.Normal := hH
    exact no_normal_p_subgroup_of_normal_subgroup Q₀ hcore H hp
  have hKpg : IsPGroup 2 f₀.ker := IsPGroup.of_card hKcard
  have hKchar := characteristic_ker_of_no_normal_p_subgroup f₀ hf₀ hKpg hcore₀
  let e := QuotientGroup.quotientKerEquivOfSurjective f₀ hf₀
  have hG₀card : Nat.card G₀ = Nat.card Q₀ * 2 ^ r := by
    rw [f₀.ker.card_eq_card_quotient_mul_card_subgroup, Nat.card_congr e.toEquiv, hKcard]
  have hcoreK (P : Sylow 2 G₀) : P.normalCore = f₀.ker := by
    apply le_antisymm
    · exact (Subgroup.map_eq_bot_iff P.normalCore).mp
        (hcore₀ _ ((inferInstance : P.normalCore.Normal).map f₀ hf₀)
          ((P.isPGroup'.to_le P.normalCore_le).map f₀))
    · exact Subgroup.normal_le_normalCore.mpr (hKpg.le_sylow_of_normal P)
  have hG₀idx : G₀.index = 2 := (Q₀.index_comap_of_surjective hf).trans hindex
  exact ⟨G₀, inferInstanceAs (Q₀.comap f).Normal, hG₀idx, hG₀card,
    f₀, hf₀, hKcard, hKchar, hcoreK, hcore₀⟩

end Erdos1160
