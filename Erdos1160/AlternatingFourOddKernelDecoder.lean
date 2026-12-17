module

public import Erdos1160.GroupExtensionCount
import all Erdos1160.GroupExtensionCount
import Mathlib.Tactic.Group

/-! # Reconstruction from a lifted subgroup and a cyclic quotient of order three -/

@[expose] public section

namespace Erdos1160

variable {N E Q : Type*} [Group N] [Group E] [Group Q]

/-- The coordinates in the quotient place the cyclic power before the subgroup element. -/
def cubeQuotientPack (V : Subgroup Q) (c : Q) (x : V × Fin 3) : Q :=
  c ^ x.2.val * x.1.val

private noncomputable def cubeSection (V : Subgroup Q) (c : Q)
    (hp : Function.Bijective (cubeQuotientPack V c)) (S : GroupExtension N E Q)
    (a : V →* E) (ha : ∀ v, S.rightHom (a v) = v.val) (t : E) (ht : S.rightHom t = c) :
    S.Section where
  toFun q := let x := (Equiv.ofBijective _ hp).symm q; t ^ x.2.val * a x.1
  rightInverse_rightHom q := by
    change S.rightHom (_ * _) = _
    simp only [map_mul, map_pow, ht, ha]
    exact (Equiv.ofBijective _ hp).apply_symm_apply q

private theorem cubeSection_pack (V : Subgroup Q) (c : Q)
    (hp : Function.Bijective (cubeQuotientPack V c)) (S : GroupExtension N E Q)
    (a : V →* E) (ha : ∀ v, S.rightHom (a v) = v.val) (t : E) (ht : S.rightHom t = c)
    (x : V × Fin 3) :
    cubeSection V c hp S a ha t ht (cubeQuotientPack V c x) = t ^ x.2.val * a x.1 := by
  change t ^ ((Equiv.ofBijective _ hp).symm ((Equiv.ofBijective _ hp) x)).2.val * a ((Equiv.ofBijective _ hp).symm ((Equiv.ofBijective _ hp) x)).1 = _
  simp only [Equiv.symm_apply_apply]

private theorem cubeSection_one (V : Subgroup Q) (c : Q)
    (hp : Function.Bijective (cubeQuotientPack V c)) (S : GroupExtension N E Q)
    (a : V →* E) (ha : ∀ v, S.rightHom (a v) = v.val) (t : E) (ht : S.rightHom t = c) :
    cubeSection V c hp S a ha t ht 1 = 1 := by
  simpa only [cubeQuotientPack, Fin.val_zero, pow_zero, OneMemClass.coe_one, mul_one, map_one] using
    cubeSection_pack V c hp S a ha t ht (1, 0)

private theorem cubeSection_factor (V : Subgroup Q) (c : Q)
    (hp : Function.Bijective (cubeQuotientPack V c)) (S : GroupExtension N E Q)
    (a : V →* E) (ha : ∀ v, S.rightHom (a v) = v.val) (t : E) (ht : S.rightHom t = c)
    (hn : t ∈ Subgroup.normalizer (a.range : Set E)) (k : N) (hk : S.inl k = t ^ 3)
    (x y : V × Fin 3) :
    (cubeSection V c hp S a ha t ht).factorSet (cubeQuotientPack V c x) (cubeQuotientPack V c y) =
      k ^ ((x.2.val + y.2.val) / 3) := by
  let s := cubeSection V c hp S a ha t ht
  let i := x.2.val
  let j := y.2.val
  let rem : Fin 3 := ⟨(i+j)%3, Nat.mod_lt _ (by decide)⟩
  have hn' := (Subgroup.normalizer (a.range : Set E)).inv_mem
    ((Subgroup.normalizer (a.range : Set E)).pow_mem hn j)
  obtain ⟨w, hw⟩ := (Subgroup.mem_normalizer_iff.mp hn' (a x.1)).mp ⟨_, rfl⟩
  have hw' : a x.1 * t ^ j = t ^ j * a w := by rw [hw]; group
  have hsum : i + j = 3 * ((i+j)/3) + rem.val := (Nat.div_add_mod _ _).symm
  have hmul : s (cubeQuotientPack V c x) * s (cubeQuotientPack V c y) =
      S.inl (k ^ ((i+j)/3)) * (t ^ rem.val * a (w * y.1)) := by
    simp only [s, cubeSection_pack, map_pow, hk, map_mul, ← pow_mul]
    change (t ^ i * a x.1) * (t ^ j * a y.1) = _
    calc
      _ = (t ^ i * (a x.1 * t ^ j)) * a y.1 := by group
      _ = t ^ (i+j) * (a w * a y.1) := by rw [hw', pow_add]; group
      _ = _ := by
        conv_lhs => rw [hsum, pow_add]
        group
  have hql : cubeQuotientPack V c x * cubeQuotientPack V c y = cubeQuotientPack V c (w*y.1,rem) := by
    have hh := congrArg S.rightHom hmul
    simpa only [map_mul, GroupExtension.Section.rightHom_section, S.rightHom_inl,
      one_mul, one_pow, map_pow, ht, ha, cubeQuotientPack, Subgroup.coe_mul] using hh
  apply S.inl_injective
  rw [GroupExtension.Section.inl_factorSet, ← show s = cubeSection V c hp S a ha t ht from rfl,
    hmul, hql, show s (cubeQuotientPack V c (w*y.1,rem)) = _ from cubeSection_pack _ _ _ _ _ _ _ _ _]
  group
  rfl

private theorem cubeSection_conjugate (V : Subgroup Q) (c : Q)
    (v w : V) (hw : (w : Q) = c * v * c⁻¹) (S : GroupExtension N E Q)
    (a : V →* E) (ha : ∀ y, S.rightHom (a y) = y.val) (t : E) (ht : S.rightHom t = c)
    (hn : t ∈ Subgroup.normalizer (a.range : Set E)) : a w = t * a v * t⁻¹ := by
  obtain ⟨y, hy⟩ := (Subgroup.mem_normalizer_iff.mp hn (a v)).mp ⟨_, rfl⟩
  have hy' : (y : Q) = w := by
    simpa only [map_mul, map_inv, ht, ha, ← hw] using congrArg S.rightHom hy
  exact Subtype.ext hy' ▸ hy

/-- A single subgroup-generator action, the normalizing lift action and its cube
determine a group extension when the quotient has three cosets and the generator
and its conjugate generate the subgroup. -/
theorem nonempty_mulEquiv_of_cube_normalizer_data {E' : Type*} [Group E']
    (V : Subgroup Q) (c : Q) (hp : Function.Bijective (cubeQuotientPack V c))
    (v w : V) (hw : (w : Q) = c * v * c⁻¹) (hv : Subgroup.closure ({v, w} : Set V) = ⊤)
    (S : GroupExtension N E Q) (T : GroupExtension N E' Q)
    (a : V →* E) (b : V →* E') (ha : ∀ y, S.rightHom (a y) = y.val)
    (hb : ∀ y, T.rightHom (b y) = y.val) (t : E) (u : E')
    (ht : S.rightHom t = c) (hu : T.rightHom u = c)
    (hn : t ∈ Subgroup.normalizer (a.range : Set E)) (hm : u ∈ Subgroup.normalizer (b.range : Set E'))
    (hact : S.conjAct (a v) = T.conjAct (b v)) (hc : S.conjAct t = T.conjAct u)
    (k : N) (hk : S.inl k = t ^ 3) (hk' : T.inl k = u ^ 3) : Nonempty (E ≃* E') := by
  have hwact : S.conjAct (a w) = T.conjAct (b w) := by
    rw [cubeSection_conjugate V c v w hw S a ha t ht hn, cubeSection_conjugate V c v w hw T b hb u hu hm]
    simp only [map_mul, map_inv, hact, hc]
  have heq : S.conjAct.comp a = T.conjAct.comp b := by
    apply MonoidHom.eq_of_eqOn_dense hv
    rintro y (rfl | hy)
    · exact hact
    · rcases hy with rfl
      exact hwact
  apply GroupExtension.Section.mulEquiv_of_same_data _ _
    (cubeSection_one V c hp S a ha t ht) (cubeSection_one V c hp T b hb u hu)
  · intro q _
    obtain ⟨x, rfl⟩ := hp.2 q
    have hx := DFunLike.congr_fun heq x.1
    simp only [cubeSection_pack, map_mul, map_pow, hc, MonoidHom.comp_apply] at hx ⊢
    rw [hx]
  · intro q r _ _
    obtain ⟨x, rfl⟩ := hp.2 q
    obtain ⟨y, rfl⟩ := hp.2 r
    rw [cubeSection_factor V c hp S a ha t ht hn k hk,
      cubeSection_factor V c hp T b hb u hu hm k hk']

end Erdos1160

/-- info: 'Erdos1160.nonempty_mulEquiv_of_cube_normalizer_data' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonempty_mulEquiv_of_cube_normalizer_data
