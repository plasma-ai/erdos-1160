module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.IndexNormal

/-!
# Recovery of cyclic order-four replacements

When every normal cyclic subgroup of order four in the complement lies in
its Frattini subgroup, an isomorphism of the semidirect products recovers
the complement and its action on the cyclic factor.
-/

@[expose] public section

namespace Erdos1160

open SemidirectProduct

private theorem cyclic_four_aut_eq_one_or_inv (a : MulAut (Multiplicative (ZMod 4))) :
    a = 1 ∨ a = MulEquiv.inv (Multiplicative (ZMod 4)) := by
  let N := Multiplicative (ZMod 4)
  have hN : Nat.card N = 4 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let : Finite N := Nat.finite_of_card_ne_zero (by rw [hN]; decide)
  have hAut : Nat.card (MulAut N) = 2 := by
    rw [IsCyclic.card_mulAut, hN]
    decide
  have hinv : MulEquiv.inv N ≠ 1 := by
    intro h
    have h' := congrArg (fun b : MulAut N => b (Multiplicative.ofAdd 1)) h
    exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ ≠ Multiplicative.ofAdd 1) h'
  obtain ⟨b, _, hb⟩ := (Nat.card_eq_two_iff' (1 : MulAut N)).mp hAut
  by_cases h : a = 1
  · exact Or.inl h
  · exact Or.inr ((hb a h).trans (hb _ hinv).symm)

/-- An element generating a normal cyclic subgroup of order four acts trivially
on the standard cyclic kernel of order four. -/
theorem normal_cyclic_four_generator_right_action_eq_one {P : Type*} [Group P]
    (χ : P →* MulAut (Multiplicative (ZMod 4))) {x : Multiplicative (ZMod 4) ⋊[χ] P}
    (hx : orderOf x = 4) (hn : (Subgroup.zpowers x).Normal) : χ x.right = 1 := by
  classical
  let N := Multiplicative (ZMod 4)
  let H := N ⋊[χ] P
  let r : N := Multiplicative.ofAdd (1 : ZMod 4)
  rcases cyclic_four_aut_eq_one_or_inv (χ x.right) with h | h
  · exact h
  have ha (n : N) : χ x.right n = n⁻¹ := by rw [h]; rfl
  have hconj : (inl r : H) * x * (inl r)⁻¹ = inl (r ^ 2) * x := by
    rw [← map_inv]
    apply SemidirectProduct.ext
    · simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply, ha, pow_two,
        mul_assoc]
      rw [inv_inv, mul_comm x.left r]
    · simp only [mul_right, right_inl, mul_one, one_mul]
  have hmem : (inl (r ^ 2) : H) ∈ Subgroup.zpowers x := by
    have hm := hn.conj_mem x (Subgroup.mem_zpowers x) (inl r)
    rw [hconj] at hm
    simpa using (Subgroup.zpowers x).mul_mem hm ((Subgroup.zpowers x).inv_mem
      (Subgroup.mem_zpowers x))
  have hr : orderOf (inl (r ^ 2) : H) = 2 := by
    apply (orderOf_eq_iff (by decide : 0 < 2)).mpr
    refine ⟨?_, fun m hm hp => ?_⟩
    · rw [← map_pow, show (r ^ 2) ^ 2 = 1 by decide, map_one]
    have h₁ : m = 1 := by omega
    rw [h₁, pow_one]
    intro heq
    exact (by decide : r ^ 2 ≠ 1) (inl_injective (by simpa using heq))
  have hfin : IsOfFinOrder x := orderOf_pos_iff.mp (by rw [hx]; decide)
  obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (hfin.mem_zpowers_iff_mem_range_orderOf.mp hmem)
  have hk' : k < 4 := hx ▸ Finset.mem_range.mp hk
  have ho : orderOf (x ^ k) = 2 := heq ▸ hr
  have hk₂ : k = 2 := by
    have hk0 : k ≠ 0 := by
      intro hzero
      simp [hzero] at ho
    rw [orderOf_pow' x hk0, hx] at ho
    have hnum : ∀ j : Fin 4, 4 / Nat.gcd 4 j.val = 2 → j.val = 2 := by decide
    exact hnum ⟨k, hk'⟩ ho
  rw [hk₂] at heq
  have hs := congrArg SemidirectProduct.left heq
  have hs' : (1 : N) = r ^ 2 := by
    simpa only [pow_two, mul_left, ha, mul_inv_cancel, left_inl] using hs
  exact False.elim ((by decide : (1 : N) ≠ r ^ 2) hs')

private theorem semidirect_action_eq_one_iff_commutes_inl {N P : Type*}
    [CommGroup N] [Group P] (χ : P →* MulAut N) (g : N ⋊[χ] P) :
    χ g.right = 1 ↔ ∀ n : N, Commute g (inl n) := by
  constructor
  · intro h n
    change g * inl n = inl n * g
    ext <;> simp [h, mul_comm]
  · intro h
    ext n
    have hn := congrArg SemidirectProduct.left (h n).eq
    simpa only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply,
      mul_comm n g.left, mul_left_cancel_iff] using hn

private theorem normal_cyclic_four_marked_complement_of_kernel_map
    {P P' : Type*} [Group P] [Group P']
    (χ : P →* MulAut (Multiplicative (ZMod 4)))
    (χ' : P' →* MulAut (Multiplicative (ZMod 4)))
    (f : (Multiplicative (ZMod 4) ⋊[χ] P) ≃* (Multiplicative (ZMod 4) ⋊[χ'] P'))
    (hf : (inl (φ := χ)).range.map f.toMonoidHom = (inl (φ := χ')).range) :
    ∃ e : P ≃* P', ∀ p, χ' (e p) = χ p := by
  let N := Multiplicative (ZMod 4)
  let H := N ⋊[χ] P
  let H' := N ⋊[χ'] P'
  let K := (inl (φ := χ)).range
  let K' := (inl (φ := χ')).range
  have hN : Nat.card N = 4 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hfs : K'.map f.symm.toMonoidHom = K :=
    (Subgroup.map_symm_eq_iff_map_eq K (e := f)).mpr hf
  have hfinl (n : N) : f (inl n) ∈ K' := by
    change f (inl n) ∈ (inl (φ := χ')).range
    rw [← hf]
    exact ⟨inl n, ⟨n, rfl⟩, rfl⟩
  have hfsinl (n : N) : f.symm (inl n) ∈ K := hfs ▸ ⟨inl n, ⟨n, rfl⟩, rfl⟩
  -- The projections of the adjusted isomorphism and its inverse descend to the complements.
  let e₁ : P →* P' := rightHom.comp (f.toMonoidHom.comp inr)
  let e₂ : P' →* P := rightHom.comp (f.symm.toMonoidHom.comp inr)
  have he₁ (x : H) : (f x).right = e₁ x.right := by
    obtain ⟨n, hn⟩ := hfinl x.left
    have h := congrArg SemidirectProduct.right hn
    change (f x).right = (f (inr x.right)).right
    conv_lhs => rw [← inl_left_mul_inr_right x, map_mul, mul_right, ← h, right_inl, one_mul]
  have he₂ (x : H') : (f.symm x).right = e₂ x.right := by
    obtain ⟨n, hn⟩ := hfsinl x.left
    have h := congrArg SemidirectProduct.right hn
    change (f.symm x).right = (f.symm (inr x.right)).right
    conv_lhs => rw [← inl_left_mul_inr_right x, map_mul, mul_right, ← h, right_inl, one_mul]
  let e : P ≃* P' :=
    { e₁ with
      invFun := e₂
      left_inv := fun p => by
        change e₂ (e₁ (inr p : H).right) = p
        rw [← he₁, ← he₂, f.symm_apply_apply, right_inr]
      right_inv := fun p => by
        change e₁ (e₂ (inr p : H').right) = p
        rw [← he₂, ← he₁, f.apply_symm_apply, right_inr] }
  have hAut : Nat.card (MulAut N) = 2 := by
    let : Finite N := Nat.finite_of_card_ne_zero (by rw [hN]; decide)
    rw [IsCyclic.card_mulAut, hN]
    decide
  obtain ⟨b, _, hb⟩ := (Nat.card_eq_two_iff' (1 : MulAut N)).mp hAut
  refine ⟨e, fun p => ?_⟩
  -- The action is trivial exactly when the element centralizes the standard kernel.
  have hp : χ' (e p) = 1 ↔ χ p = 1 := by
    change χ' (f (inr p)).right = 1 ↔ χ (inr p : H).right = 1
    rw [semidirect_action_eq_one_iff_commutes_inl, semidirect_action_eq_one_iff_commutes_inl]
    constructor
    · intro h n
      obtain ⟨m, hm⟩ := hfinl n
      apply f.injective
      rw [map_mul, map_mul, ← hm]
      exact (h m).eq
    · intro h n
      obtain ⟨m, hm⟩ := hfsinl n
      have hm' : f (inl m) = (inl n : H') := by rw [hm, f.apply_symm_apply]
      simpa only [← hm'] using (h m).map f
  by_cases h : χ p = 1
  · exact (hp.mpr h).trans h.symm
  · exact (hb _ (fun h' => h (hp.mp h'))).trans (hb _ h).symm

private theorem binary_character_eq_one_of_mem_frattini {P : Type*} [Group P]
    (η : P →* Multiplicative (ZMod 2)) {p : P} (hp : p ∈ frattini P) : η p = 1 := by
  let D := Multiplicative (ZMod 2)
  by_contra! h
  obtain ⟨b, _, hb⟩ := (Nat.card_eq_two_iff' (1 : D)).mp (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  have hsurj : Function.Surjective η := by
    intro a
    by_cases ha : a = 1
    · exact ⟨1, (map_one η).trans ha.symm⟩
    · exact ⟨p, (hb _ h).trans (hb _ ha).symm⟩
  have hbot : frattini D ≤ ⊥ := frattini_le_coatom (Subgroup.isCoatom_of_index_prime (by
    rw [Subgroup.index_bot, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact Nat.prime_two))
  have hm : η p ∈ frattini D := frattini_le_comap_frattini_of_surjective hsurj hp
  exact h (Subgroup.mem_bot.mp (hbot hm))

/-- If normal cyclic subgroups of order four in the complement lie in its
Frattini subgroup, any normal cyclic order-four generator detected by a binary
character has a primitive left coordinate. -/
theorem normal_cyclic_four_generator_left_order_of_binary_character {P : Type*} [Group P]
    (χ : P →* MulAut (Multiplicative (ZMod 4)))
    (hP : ∀ C : Subgroup P, C.Normal → IsCyclic C → Nat.card C = 4 → C ≤ frattini P)
    {x : Multiplicative (ZMod 4) ⋊[χ] P} (hx : orderOf x = 4) (hn : (Subgroup.zpowers x).Normal)
    (η : (Multiplicative (ZMod 4) ⋊[χ] P) →* Multiplicative (ZMod 2))
    (hη : η x ≠ 1) : orderOf x.left = 4 := by
  let N := Multiplicative (ZMod 4)
  have hχ := normal_cyclic_four_generator_right_action_eq_one χ hx hn
  have hxsq : x ^ 2 ≠ 1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hx] at hd
    exact (by decide : ¬ 4 ∣ 2) hd
  have hord (p : ℕ) (hd : p ∣ 2 ^ 2) (hp : ¬ p ∣ 2) : p = 4 := by
    obtain ⟨i, hi, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hi₂ : i = 2 := by
      by_contra! h
      apply hp
      rw [heq]
      change 2 ^ i ∣ 2 ^ 1
      exact pow_dvd_pow 2 (by omega)
    exact heq.trans (by rw [hi₂]; decide)
  have hd : orderOf x.left ∣ 2 ^ 2 := by
    have h := orderOf_dvd_natCard x.left
    change orderOf x.left ∣ Nat.card N at h
    have hN : Nat.card N = 4 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [hN] at h
    exact h
  apply hord _ hd
  intro hd₂
  have hs := orderOf_dvd_iff_pow_eq_one.mp hd₂
  have hright : orderOf x.right = 4 := by
    have h := orderOf_map_dvd (rightHom (φ := χ)) x
    rw [hx] at h
    apply hord _ h
    intro hp
    have hp := orderOf_dvd_iff_pow_eq_one.mp hp
    apply hxsq
    apply SemidirectProduct.ext
    · simpa only [pow_two, mul_left, hχ, MulAut.one_apply, one_left] using hs
    · simpa only [pow_two, mul_right, one_right, rightHom_eq_right] using hp
  have hnormal : (Subgroup.zpowers x.right).Normal := by
    simpa only [MonoidHom.map_zpowers, rightHom_eq_right] using
      hn.map (rightHom (φ := χ)) rightHom_surjective
  have hΦ := hP (Subgroup.zpowers x.right) hnormal inferInstance
    (by rwa [Nat.card_zpowers])
  have hηr : η (inr x.right) = 1 :=
    binary_character_eq_one_of_mem_frattini (η.comp inr) (hΦ (Subgroup.mem_zpowers _))
  have hsq : ∀ a : ZMod 4, a + a = 0 → ∃ b : ZMod 4, b + b = a := by decide
  have hxl : x.left.toAdd + x.left.toAdd = 0 := by
    rw [pow_two] at hs
    exact congrArg Multiplicative.toAdd hs
  obtain ⟨b, hb⟩ := hsq x.left.toAdd hxl
  have hxleft : (Multiplicative.ofAdd b : N) ^ 2 = x.left := by
    rw [pow_two]
    exact congrArg Multiplicative.ofAdd hb
  have hηl : η (inl x.left) = 1 := by
    rw [← hxleft, map_pow, map_pow]
    rw [pow_two]
    exact congrArg Multiplicative.ofAdd
      ((by decide : ∀ a : ZMod 2, a + a = 0) (η (inl (Multiplicative.ofAdd b))).toAdd)
  apply hη
  calc
    η x = η (inl x.left * inr x.right) := by rw [inl_left_mul_inr_right]
    _ = 1 := by rw [map_mul, hηl, hηr, mul_one]

private theorem normal_cyclic_four_kernel_map_of_left_order {P : Type*} [Group P]
    (χ : P →* MulAut (Multiplicative (ZMod 4)))
    {x : Multiplicative (ZMod 4) ⋊[χ] P} (hx : orderOf x = 4)
    (hn : (Subgroup.zpowers x).Normal) (hxleft : orderOf x.left = 4) :
    ∃ a : MulAut (Multiplicative (ZMod 4) ⋊[χ] P),
      Subgroup.zpowers x = (inl (φ := χ)).range.map a.toMonoidHom := by
  let N := Multiplicative (ZMod 4)
  let H := N ⋊[χ] P
  let B := Subgroup.zpowers x
  have hχ := normal_cyclic_four_generator_right_action_eq_one χ hx hn
  have hχB (y : B) : χ (y : H).right = 1 := by
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp y.property
    change (χ.comp (rightHom (φ := χ))) (y : H) = 1
    rw [← hi, map_zpow]
    simp [hχ]
  let l : B →* N :=
    { toFun y := (y : H).left
      map_one' := rfl
      map_mul' y z := by
        change ((y : H) * (z : H)).left = _
        simp [hχB y] }
  have hN : Nat.card N = 4 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hB : Nat.card B = 4 := (Nat.card_zpowers x).trans hx
  let : Finite N := Nat.finite_of_card_ne_zero (by rw [hN]; decide)
  let : Finite B := Nat.finite_of_card_ne_zero (by rw [hB]; decide)
  have hl : Function.Surjective l := by
    have htop : Subgroup.zpowers x.left = ⊤ := by
      apply (Subgroup.card_eq_iff_eq_top _).mp
      rw [Nat.card_zpowers, hxleft, hN]
    intro n
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (htop.ge (Subgroup.mem_top n))
    exact ⟨(⟨x, Subgroup.mem_zpowers x⟩ : B) ^ i, (map_zpow l _ _).trans hi⟩
  let f : B ≃* N := MulEquiv.ofBijective l
    ((Nat.bijective_iff_surjective_and_card l).mpr ⟨hl, hB.trans hN.symm⟩)
  let k := B.subtype.comp f.symm.toMonoidHom
  have hk (n : N) : (k n).left = n := f.apply_symm_apply n
  have hcov (p : P) : k.comp (χ p).toMonoidHom =
      (MulAut.conj (inr p : H)).toMonoidHom.comp k := by
    apply MonoidHom.ext
    intro n
    let z : B := ⟨inr p * k n * (inr p : H)⁻¹, hn.conj_mem (k n) (f.symm n).property (inr p)⟩
    have hz : f z = χ p n := by
      change ((inr p : H) * k n * (inr p : H)⁻¹).left = χ p n
      rw [← map_inv]
      simp [hk]
    change (f.symm (χ p n) : H) = (z : H)
    rw [← hz, f.symm_apply_apply]
  let A := SemidirectProduct.lift k inr hcov
  have hA (y : H) : A y = ⟨y.left, (k y.left).right * y.right⟩ := by
    change k y.left * inr y.right = _
    ext <;> simp [hk]
  have hBij : Function.Bijective A := by
    constructor
    · intro y z h
      rw [hA, hA] at h
      have hleft := congrArg SemidirectProduct.left h
      have hright := congrArg SemidirectProduct.right h
      change y.left = z.left at hleft
      change (k y.left).right * y.right = (k z.left).right * z.right at hright
      apply SemidirectProduct.ext hleft
      exact mul_left_cancel (hleft ▸ hright)
    · intro y
      refine ⟨⟨y.left, (k y.left).right⁻¹ * y.right⟩, ?_⟩
      rw [hA]
      ext <;> simp
  let a := MulEquiv.ofBijective A hBij
  refine ⟨a, ?_⟩
  have ha (n : N) : a (inl n) = k n := SemidirectProduct.lift_inl k inr hcov n
  ext y
  constructor
  · intro hy
    exact ⟨inl (f ⟨y, hy⟩), ⟨_, rfl⟩, by
      rw [MulEquiv.coe_toMonoidHom, ha]
      change (f.symm (f ⟨y, hy⟩) : H) = y
      rw [f.symm_apply_apply]⟩
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, ha]
    exact (f.symm n).property

private def cyclic_four_replacement_parity {P : Type*} [Group P]
    (χ : P →* MulAut (Multiplicative (ZMod 4))) :
    (Multiplicative (ZMod 4) ⋊[χ] P) →* Multiplicative (ZMod 2) := by
  let N := Multiplicative (ZMod 4)
  let D := Multiplicative (ZMod 2)
  let μ : N →* D := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative
  have hμ (p : P) (n : N) : μ (χ p n) = μ n := by
    rcases cyclic_four_aut_eq_one_or_inv (χ p) with hp | hp
    · simp [hp]
    · rw [hp]
      change μ n⁻¹ = μ n
      rw [map_inv]
      exact congrArg Multiplicative.ofAdd
        ((by decide : ∀ a : ZMod 2, -a = a) (μ n).toAdd)
  exact
    { toFun := fun y => μ y.left
      map_one' := map_one μ
      map_mul' := fun y z => by
        change μ (y.left * χ y.right z.left) = μ y.left * μ z.left
        rw [map_mul, hμ] }

private theorem cyclic_four_replacement_parity_generator_ne_one {P : Type*} [Group P]
    (χ : P →* MulAut (Multiplicative (ZMod 4))) :
    cyclic_four_replacement_parity χ (inl (Multiplicative.ofAdd (1 : ZMod 4))) ≠ 1 := by
  change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (1 : ZMod 4) ≠ 0
  rw [map_one]
  exact one_ne_zero

/-- The standard generator in the cyclic order-four kernel lies outside the
Frattini subgroup of the semidirect product. -/
theorem normal_cyclic_four_replacement_generator_not_mem_frattini {P : Type*} [Group P]
    (χ : P →* MulAut (Multiplicative (ZMod 4))) :
    (inl (Multiplicative.ofAdd (1 : ZMod 4)) : Multiplicative (ZMod 4) ⋊[χ] P) ∉
      frattini (Multiplicative (ZMod 4) ⋊[χ] P) := by
  intro h
  exact cyclic_four_replacement_parity_generator_ne_one χ
    (binary_character_eq_one_of_mem_frattini (cyclic_four_replacement_parity χ) h)

/-- The standard order-four generator spans the cyclic kernel. -/
theorem zpowers_inl_cyclic_four {P : Type*} [Group P]
    (χ : P →* MulAut (Multiplicative (ZMod 4))) :
    Subgroup.zpowers (inl (φ := χ) (Multiplicative.ofAdd (1 : ZMod 4))) =
      (inl (φ := χ)).range := by
  rw [← MonoidHom.map_zpowers, ← Subgroup.map_top]
  congr 1
  apply (Subgroup.card_eq_iff_eq_top _).mp
  have hr : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := ZMod.addOrderOf_one 4
  rw [Nat.card_zpowers, hr, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- A primitive left coordinate of the transported generator suffices to
recover the marked complement. -/
theorem normal_cyclic_four_recover_marked_complement_of_left_order {P P' : Type*}
    [Group P] [Group P']
    (χ : P →* MulAut (Multiplicative (ZMod 4)))
    (χ' : P' →* MulAut (Multiplicative (ZMod 4)))
    (g : (Multiplicative (ZMod 4) ⋊[χ] P) ≃* (Multiplicative (ZMod 4) ⋊[χ'] P'))
    (hxleft : orderOf (g (inl (Multiplicative.ofAdd (1 : ZMod 4)))).left = 4) :
    ∃ e : P ≃* P', ∀ p, χ' (e p) = χ p := by
  let N := Multiplicative (ZMod 4)
  let H := N ⋊[χ] P
  let r : N := Multiplicative.ofAdd (1 : ZMod 4)
  let x := g (inl r)
  let K := (inl (φ := χ)).range
  let K' := (inl (φ := χ')).range
  have hr : orderOf r = 4 := ZMod.addOrderOf_one 4
  have hx : orderOf x = 4 := by
    change orderOf (g (inl r)) = 4
    rw [MulEquiv.orderOf_eq, orderOf_injective inl inl_injective, hr]
  have hK : K.Normal := by
    change (inl (φ := χ)).range.Normal
    rw [range_inl_eq_ker_rightHom]
    infer_instance
  have himage : K.map g.toMonoidHom = Subgroup.zpowers x := by
    change (inl (φ := χ)).range.map g.toMonoidHom =
      Subgroup.zpowers (g.toMonoidHom (inl r))
    rw [← zpowers_inl_cyclic_four, MonoidHom.map_zpowers]
  have hn : (Subgroup.zpowers x).Normal := himage ▸ hK.map g.toMonoidHom g.surjective
  obtain ⟨a, ha⟩ := normal_cyclic_four_kernel_map_of_left_order χ' hx hn hxleft
  let f := g.trans a.symm
  apply normal_cyclic_four_marked_complement_of_kernel_map χ χ' f
  change K.map (a.symm.toMonoidHom.comp g.toMonoidHom) = K'
  rw [← Subgroup.map_map, himage]
  exact (Subgroup.map_symm_eq_iff_map_eq K' (e := a)).mpr ha.symm

/-- The marked complement can also be recovered when every normal cyclic
subgroup of order four in the target complement lies in its Frattini subgroup. -/
theorem normal_cyclic_four_recover_marked_complement_of_frattini {P P' : Type*}
    [Group P] [Group P']
    (χ : P →* MulAut (Multiplicative (ZMod 4)))
    (χ' : P' →* MulAut (Multiplicative (ZMod 4)))
    (hP' : ∀ C : Subgroup P', C.Normal → IsCyclic C → Nat.card C = 4 → C ≤ frattini P')
    (g : (Multiplicative (ZMod 4) ⋊[χ] P) ≃* (Multiplicative (ZMod 4) ⋊[χ'] P')) :
    ∃ e : P ≃* P', ∀ p, χ' (e p) = χ p := by
  let r : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  let x := g (inl r)
  have hx : orderOf x = 4 := by
    change orderOf (g (inl r)) = 4
    rw [MulEquiv.orderOf_eq, orderOf_injective inl inl_injective]
    exact ZMod.addOrderOf_one 4
  have hk : (Subgroup.zpowers (inl (φ := χ) r)).Normal := by
    rw [zpowers_inl_cyclic_four, range_inl_eq_ker_rightHom]
    infer_instance
  have hn : (Subgroup.zpowers x).Normal := by
    change (Subgroup.zpowers (g.toMonoidHom (inl r))).Normal
    rw [← MonoidHom.map_zpowers]
    exact hk.map g.toMonoidHom g.surjective
  let π := cyclic_four_replacement_parity χ
  let η := π.comp g.symm.toMonoidHom
  have hη : η x ≠ 1 := by
    change π (g.symm (g (inl r))) ≠ 1
    rw [g.symm_apply_apply]
    exact cyclic_four_replacement_parity_generator_ne_one χ
  exact normal_cyclic_four_recover_marked_complement_of_left_order χ χ' g
    (normal_cyclic_four_generator_left_order_of_binary_character χ' hP' hx hn η hη)

end Erdos1160

/-- info: 'Erdos1160.normal_cyclic_four_generator_right_action_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_cyclic_four_generator_right_action_eq_one

/-- info: 'Erdos1160.normal_cyclic_four_generator_left_order_of_binary_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_cyclic_four_generator_left_order_of_binary_character

/-- info: 'Erdos1160.normal_cyclic_four_recover_marked_complement_of_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_cyclic_four_recover_marked_complement_of_frattini

/-- info: 'Erdos1160.normal_cyclic_four_replacement_generator_not_mem_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_cyclic_four_replacement_generator_not_mem_frattini
