module

public import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

/-- For a fixed-point-free automorphism whose cube is the identity, each
element times its two successive images is the identity. -/
theorem mul_apply_mul_apply_apply_eq_one_of_fixed_free_cube (f : MulAut G)
    (hc : f ^ 3 = 1) (hf : ∀ x : G, f x = x → x = 1) (x : G) :
    x * f x * f (f x) = 1 := by
  let p (z : G) := z⁻¹ * f z
  have hinj : Function.Injective p := by
    intro u v h
    have h' : f (u * v⁻¹) = u * v⁻¹ := by
      rw [map_mul, map_inv]
      change u⁻¹ * f u = v⁻¹ * f v at h
      calc
        f u * (f v)⁻¹ = u * (u⁻¹ * f u) * (f v)⁻¹ := by group
        _ = u * (v⁻¹ * f v) * (f v)⁻¹ := by rw [h]
        _ = u * v⁻¹ := by group
    exact mul_inv_eq_one.mp (hf _ h')
  obtain ⟨z, rfl⟩ := Finite.surjective_of_injective hinj x
  have hz := DFunLike.congr_fun hc z
  change f (f (f z)) = z at hz
  dsimp only [p]
  simp only [map_mul, map_inv]
  rw [hz]
  group

/-- An element commutes with its image under a fixed-point-free automorphism
whose cube is the identity. -/
theorem commute_apply_of_fixed_free_cube (f : MulAut G)
    (hc : f ^ 3 = 1) (hf : ∀ x : G, f x = x → x = 1) (x : G) :
    Commute x (f x) := by
  have h := mul_apply_mul_apply_apply_eq_one_of_fixed_free_cube f hc hf x
  have hi := mul_apply_mul_apply_apply_eq_one_of_fixed_free_cube f hc hf x⁻¹
  simp only [map_inv] at hi
  have hh : f x * x = (f (f x))⁻¹ := by
    simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv (eq_inv_of_mul_eq_one_left hi)
  exact (eq_inv_of_mul_eq_one_left h).trans hh.symm

/-- A subgroup preserved by a fixed-point-free automorphism whose cube is
the identity has cardinality congruent to one modulo three. -/
theorem card_modEq_one_of_fixed_free_cube_of_stable (f : MulAut G)
    (hc : f ^ 3 = 1) (hf : ∀ x : G, f x = x → x = 1) (H : Subgroup G)
    (hstable : ∀ x ∈ H, f x ∈ H) : Nat.card H ≡ 1 [MOD 3] := by
  let q : H →* H := (f.toMonoidHom.comp H.subtype).codRestrict H fun h => hstable h h.property
  have hi : Function.Injective q := fun _ _ h =>
    Subtype.ext (f.injective (congrArg Subtype.val h))
  let t : MulAut H := MulEquiv.ofBijective q ⟨hi, Finite.surjective_of_injective hi⟩
  have ht : t ^ 3 = 1 := by
    ext x
    exact DFunLike.congr_fun hc (x : G)
  let R := Subgroup.zpowers t
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hR : IsPGroup 3 R := by
    by_cases h : t = 1
    · apply IsPGroup.of_card (n := 0)
      rw [Nat.card_zpowers, h, orderOf_one, pow_zero]
    · apply IsPGroup.of_card (n := 1)
      rw [Nat.card_zpowers, orderOf_eq_prime ht h, pow_one]
  let F := FixedPoints.subgroup R H
  have hF : Nat.card F = 1 := Nat.card_eq_one_iff_exists.mpr ⟨1, fun x => by
    apply Subtype.ext
    apply Subtype.ext
    exact hf _ (congrArg Subtype.val (x.property ⟨t, Subgroup.mem_zpowers t⟩))⟩
  have h := hR.card_modEq_card_fixedPoints H
  change Nat.card H ≡ Nat.card F [MOD 3] at h
  exact hF ▸ h

/-- A group of order sixteen admitting a fixed-point-free automorphism
whose cube is the identity is commutative. -/
theorem isMulCommutative_of_order_sixteen_fixed_free_cube (hG : Nat.card G = 16)
    (f : MulAut G) (hc : f ^ 3 = 1) (hf : ∀ x : G, f x = x → x = 1) :
    IsMulCommutative G := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let Z := Subgroup.center G
  have hpg : IsPGroup 2 G := IsPGroup.of_card (n := 4) hG
  let : Nontrivial Z := hpg.center_nontrivial
  have hZ (x : G) (hx : x ∈ Z) : f x ∈ Z := by
    have h : Z.map f.toMonoidHom = Z := Subgroup.map_center_eq f
    exact h ▸ Subgroup.mem_map_of_mem f.toMonoidHom hx
  have hzmod := card_modEq_one_of_fixed_free_cube_of_stable f hc hf Z hZ
  have hzpos : 1 < Nat.card Z := Finite.one_lt_card
  have hzge : 4 ≤ Nat.card Z := by
    change Nat.card Z % 3 = 1 at hzmod
    omega
  suffices hall : ∀ x : G, x ∈ Z by
    exact ⟨⟨fun x y => Subgroup.mem_center_iff.mp (hall y) x⟩⟩
  intro x
  by_contra hx
  let U : Set G := {x, f x} ∪ (Z : Set G)
  let H := Subgroup.closure U
  have hxH : x ∈ H := Subgroup.subset_closure (by simp [U])
  have hfxH : f x ∈ H := Subgroup.subset_closure (by simp [U])
  have hZH : Z ≤ H := fun _ hy => Subgroup.subset_closure (Set.mem_union_right _ hy)
  have hlt : Z < H := lt_of_le_of_ne hZH (fun h => hx (h.symm ▸ hxH))
  have hstab : H.map f.toMonoidHom ≤ H := by
    change (Subgroup.closure U).map f.toMonoidHom ≤ H
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with h | h
    · rcases Set.mem_insert_iff.mp h with rfl | h
      · exact hfxH
      · obtain rfl := Set.mem_singleton_iff.mp h
        have hf2 := eq_inv_of_mul_eq_one_right
          (mul_apply_mul_apply_apply_eq_one_of_fixed_free_cube f hc hf x)
        change f (f x) ∈ H
        rw [hf2]
        exact H.inv_mem (H.mul_mem hxH hfxH)
    · exact hZH (hZ y h)
  have hHmod := card_modEq_one_of_fixed_free_cube_of_stable f hc hf H
    (fun _ hy => hstab (Subgroup.mem_map_of_mem _ hy))
  have hHbig : 4 < Nat.card H := hzge.trans_lt (Subgroup.card_lt_of_lt hlt)
  have hHdvd : Nat.card H ∣ 16 := hG ▸ H.card_subgroup_dvd_card
  have hHcard : Nat.card H = 16 := by
    obtain ⟨b, hb, hcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show Nat.card H ∣ 2 ^ 4 from hHdvd)
    have hb3 : 3 ≤ b := by
      by_contra! h
      have hp : 2 ^ b ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [hcard] at hHbig
      omega
    have hb4 : b = 4 := by
      by_contra h
      have hb3' : b = 3 := by omega
      change Nat.card H % 3 = 1 at hHmod
      rw [hcard, hb3'] at hHmod
      norm_num at hHmod
    rw [hcard, hb4]
    decide
  have htop : H = ⊤ := H.eq_top_of_card_eq (hHcard.trans hG.symm)
  have hle : H ≤ Subgroup.centralizer ({x} : Set G) := by
    change Subgroup.closure U ≤ _
    rw [Subgroup.closure_le]
    intro y hy
    rcases hy with h | h
    · rcases Set.mem_insert_iff.mp h with rfl | h
      · exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact Subgroup.mem_centralizer_singleton_iff.mpr
          (commute_apply_of_fixed_free_cube f hc hf x).eq.symm
    · exact Subgroup.center_le_centralizer _ h
  apply hx
  exact Subgroup.mem_center_iff.mpr fun y => Subgroup.mem_centralizer_singleton_iff.mp
    (hle (htop.symm ▸ Subgroup.mem_top y))

end Erdos1160

/-- info: 'Erdos1160.isMulCommutative_of_order_sixteen_fixed_free_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isMulCommutative_of_order_sixteen_fixed_free_cube
