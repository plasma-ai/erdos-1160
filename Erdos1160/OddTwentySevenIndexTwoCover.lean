module

public import Erdos1160.NormalPrimeCoreCharacteristic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Passing to a normal subgroup of index two over the binary core
-/

@[expose] public section

namespace Erdos1160

/-- Nonnormal Sylow subgroups stay nonnormal in a normal subgroup whose
index is prime to the Sylow prime. -/
theorem no_normal_sylow_of_normal_subgroup_of_not_dvd_index
    {Q : Type*} [Group Q] [Finite Q] {p : ℕ} [Fact p.Prime]
    (Q₀ : Subgroup Q) [Q₀.Normal] (hindex : ¬ p ∣ Q₀.index)
    (hQ : ∀ P : Sylow p Q, ¬ P.toSubgroup.Normal) :
    ∀ P : Sylow p Q₀, ¬ P.toSubgroup.Normal := by
  intro P hP
  let : P.toSubgroup.Characteristic := Sylow.characteristic_of_normal P hP
  let L := P.toSubgroup.map Q₀.subtype
  have hLidx : ¬ p ∣ L.index := by
    change ¬ p ∣ (P.toSubgroup.map Q₀.subtype).index
    rw [Subgroup.index_map_subtype]
    exact (Fact.out : p.Prime).not_dvd_mul P.not_dvd_index hindex
  let T : Sylow p Q := (P.isPGroup'.map Q₀.subtype).toSylow hLidx
  have hL : L.Normal := inferInstanceAs (P.toSubgroup.map Q₀.subtype).Normal
  exact hQ T hL

/-- Pulling back a normal subgroup of index two across a surjection with
binary kernel preserves that kernel as the Sylow-two core of the preimage. -/
theorem exists_indexTwo_subgroup_core_quotient
    {G Q : Type*} [Group G] [Finite G] [Group Q] [Finite Q] {r : ℕ}
    (f : G →* Q) (hf : Function.Surjective f) (hker : Nat.card f.ker = 2 ^ r)
    (hcore : ∀ H : Subgroup Q, H.Normal → IsPGroup 2 H → H = ⊥)
    (Q₀ : Subgroup Q) [Q₀.Normal] (hindex : Q₀.index = 2)
    (hn3 : ∀ P : Sylow 3 Q, ¬ P.toSubgroup.Normal) :
    ∃ G₀ : Subgroup G, G₀.Normal ∧ G₀.index = 2 ∧ Nat.card G₀ = Nat.card Q₀ * 2 ^ r ∧
      ∃ (K : Subgroup G₀) (hK : K.Characteristic),
        letI : K.Characteristic := hK
        Nat.card K = 2 ^ r ∧ (∀ P : Sylow 2 G₀, P.normalCore = K) ∧
          Nonempty (G₀ ⧸ K ≃* Q₀) ∧
          (∀ H : Subgroup Q₀, H.Normal → IsPGroup 2 H → H = ⊥) ∧
          (∀ P : Sylow 3 Q₀, ¬ P.toSubgroup.Normal) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let G₀ := Q₀.comap f
  let f₀ : G₀ →* Q₀ := (f.comp G₀.subtype).codRestrict Q₀ (fun x => x.property)
  have hf₀ : Function.Surjective f₀ := by
    intro x
    obtain ⟨y, hy⟩ := hf (x : Q)
    have hyG : y ∈ G₀ := by change f y ∈ Q₀; rw [hy]; exact x.property
    exact ⟨⟨y, hyG⟩, Subtype.ext hy⟩
  let K := f₀.ker
  have hKer : K = f.ker.subgroupOf G₀ := by
    ext x
    change f₀ x = 1 ↔ f x = 1
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hfG : f.ker ≤ G₀ := by
    intro x hx
    change f x ∈ Q₀
    rw [MonoidHom.mem_ker.mp hx]
    exact Q₀.one_mem
  have hKcard : Nat.card K = 2 ^ r := by
    rw [hKer]
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hfG).toEquiv).trans hker
  have hcore₀ (H : Subgroup Q₀) (hH : H.Normal) (hp : IsPGroup 2 H) : H = ⊥ := by
    let : H.Normal := hH
    exact no_normal_p_subgroup_of_normal_subgroup Q₀ hcore H hp
  have hKpg : IsPGroup 2 K := IsPGroup.of_card hKcard
  have hKchar : K.Characteristic := characteristic_ker_of_no_normal_p_subgroup f₀ hf₀ hKpg hcore₀
  let : K.Characteristic := hKchar
  let e : G₀ ⧸ K ≃* Q₀ := QuotientGroup.quotientKerEquivOfSurjective f₀ hf₀
  have hG₀card : Nat.card G₀ = Nat.card Q₀ * 2 ^ r := by
    rw [K.card_eq_card_quotient_mul_card_subgroup, Nat.card_congr e.toEquiv, hKcard]
  have hcoreK (P : Sylow 2 G₀) : P.normalCore = K := by
    apply le_antisymm
    · apply (Subgroup.map_eq_bot_iff P.normalCore).mp
      exact hcore₀ _ ((inferInstance : P.normalCore.Normal).map f₀ hf₀)
        ((P.isPGroup'.to_le P.normalCore_le).map f₀)
    · exact Subgroup.normal_le_normalCore.mpr (hKpg.le_sylow_of_normal P)
  have hn3₀ := no_normal_sylow_of_normal_subgroup_of_not_dvd_index Q₀ (p := 3)
    (by rw [hindex]; decide) hn3
  have hG₀idx : G₀.index = 2 := by
    change (Q₀.comap f).index = 2
    rw [Q₀.index_comap_of_surjective hf, hindex]
  exact ⟨G₀, inferInstanceAs (Q₀.comap f).Normal, hG₀idx, hG₀card,
    K, hKchar, hKcard, hcoreK, ⟨e⟩, hcore₀, hn3₀⟩

end Erdos1160

/-- info: 'Erdos1160.exists_indexTwo_subgroup_core_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_indexTwo_subgroup_core_quotient
