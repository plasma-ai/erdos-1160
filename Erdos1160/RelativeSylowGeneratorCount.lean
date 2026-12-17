module

public import Erdos1160.RelativeSylowExtensionCount

import Erdos1160.DihedralBinaryKernelCount
import Mathlib.GroupTheory.Complement
import Mathlib.Tactic.Group

/-!
# Relative extension counts from right multiplication by generators

Once the first subgroup and its quotient map are fixed, the action of the
second subgroup on the kernel determines multiplication by kernel elements.
The remaining data record how the second subgroup multiplies with each
generator lift of the first quotient factor.
-/

@[expose] public section

namespace Erdos1160

namespace RelativeSylowExtension

variable {P Q E E' : Type} [Group P] [Group Q] [Group E] [Group E']
variable {T H : Subgroup Q} {f : P →* T}
variable (d : RelativeSylowExtension T H f E)

private theorem generatorChart_rightHom_left (p : P) :
    d.extension.rightHom (d.left p) = (f p).val :=
  DFunLike.congr_fun d.left_quotient p

private theorem generatorChart_rightHom_right (h : H) :
    d.extension.rightHom (d.right h) = h.val :=
  DFunLike.congr_fun d.right_quotient h

private theorem generatorChart_inl (k : f.ker) :
    d.extension.inl k = d.left k.val :=
  DFunLike.congr_fun d.inl_eq k

private theorem generatorChart_left_injective : Function.Injective d.left := by
  apply (injective_iff_map_eq_one d.left).2
  intro p hp
  have hpK : p ∈ f.ker := by
    apply MonoidHom.mem_ker.mpr
    apply T.subtype_injective
    change (f p).val = 1
    rw [← d.generatorChart_rightHom_left, hp, map_one]
  let k : f.ker := ⟨p, hpK⟩
  have hk : d.extension.inl k = d.extension.inl 1 := by
    rw [d.generatorChart_inl k, map_one]
    exact hp
  exact congrArg Subtype.val (d.extension.inl_injective hk)

private noncomputable def generatorCoordinates
    (hf : Function.Surjective f) (hTH : T.IsComplement' H) : P × H ≃ E := by
  refine Equiv.ofBijective (fun v : P × H => d.left v.1 * d.right v.2) ⟨?_, ?_⟩
  · rintro ⟨p, h⟩ ⟨p', h'⟩ hp
    have hq : (f p, h) = (f p', h') := by
      apply hTH.1
      simpa only [map_mul, d.generatorChart_rightHom_left, d.generatorChart_rightHom_right]
        using congrArg d.extension.rightHom hp
    have hh : h = h' := congrArg Prod.snd hq
    subst h'
    exact Prod.ext (d.generatorChart_left_injective (mul_right_cancel hp)) rfl
  · intro x
    obtain ⟨⟨t, h⟩, hq⟩ := hTH.2 (d.extension.rightHom x)
    obtain ⟨p, hp⟩ := hf t
    have hker : x * (d.left p * d.right h)⁻¹ ∈ d.extension.inl.range := by
      rw [d.extension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        map_mul, d.generatorChart_rightHom_left, d.generatorChart_rightHom_right, hp]
      change t.val * h.val = d.extension.rightHom x at hq
      rw [hq, mul_inv_cancel]
    obtain ⟨k, hk⟩ := hker
    refine ⟨(k.val * p, h), ?_⟩
    change d.left (k.val * p) * d.right h = x
    rw [map_mul, ← d.generatorChart_inl k, hk]
    group

private theorem generatorCoordinates_apply
    (hf : Function.Surjective f) (hTH : T.IsComplement' H) (p : P) (h : H) :
    d.generatorCoordinates hf hTH (p, h) = d.left p * d.right h := rfl

private noncomputable def crossedFactors (hTH : T.IsComplement' H) (h : H) (t : T) : T × H :=
  hTH.equiv (h.val * t.val)

private noncomputable def crossedWord (hTH : T.IsComplement' H)
    (lift : T → P) (h : H) (t : T) : E :=
  let w := crossedFactors hTH h t
  d.right h * d.left (lift t) * (d.left (lift w.1) * d.right w.2)⁻¹

/-- The kernel error when a second-factor element crosses a first-factor lift. -/
private noncomputable def crossedDefect (hTH : T.IsComplement' H)
    (lift : T → P) (h : H) (t : T) : f.ker :=
  Function.invFun d.extension.inl (d.crossedWord hTH lift h t)

private theorem generatorChart_inl_defect (hTH : T.IsComplement' H) (lift : T → P)
    (hlift : Function.RightInverse lift f) (h : H) (t : T) :
    d.extension.inl (d.crossedDefect hTH lift h t) = d.crossedWord hTH lift h t := by
  classical
  unfold crossedDefect
  apply Function.invFun_eq
  rw [← MonoidHom.mem_range, d.extension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  unfold crossedWord
  have hl (v : T) : f (lift v) = v := hlift v
  simp only [map_mul, map_inv, d.generatorChart_rightHom_left,
    d.generatorChart_rightHom_right, hl]
  unfold crossedFactors
  rw [hTH.equiv_fst_mul_equiv_snd, mul_inv_cancel]

private theorem generatorCoordinates_mul_right (hf : Function.Surjective f)
    (hTH : T.IsComplement' H) (p : P) (h h' : H) :
    d.generatorCoordinates hf hTH (p, h) * d.right h' =
      d.generatorCoordinates hf hTH (p, h * h') := by
  simp only [generatorCoordinates_apply, map_mul, mul_assoc]

private theorem generatorCoordinates_mul_kernel (hf : Function.Surjective f)
    (hTH : T.IsComplement' H) (p : P) (h : H) (k : f.ker) :
    d.generatorCoordinates hf hTH (p, h) * d.left k.val =
      d.generatorCoordinates hf hTH (p * (d.rightAction h k).val, h) := by
  simp only [generatorCoordinates_apply, map_mul]
  rw [← d.generatorChart_inl k, ← d.generatorChart_inl (d.rightAction h k)]
  have ha : d.extension.inl (d.rightAction h k) =
      d.right h * d.extension.inl k * (d.right h)⁻¹ :=
    d.extension.inl_conjAct_comm
  rw [ha]
  group

private theorem generatorCoordinates_mul_lift (hf : Function.Surjective f)
    (hTH : T.IsComplement' H) (lift : T → P) (hlift : Function.RightInverse lift f)
    (p : P) (h : H) (t : T) :
    d.generatorCoordinates hf hTH (p, h) * d.left (lift t) =
      d.generatorCoordinates hf hTH
        (p * (d.crossedDefect hTH lift h t).val * lift (crossedFactors hTH h t).1,
          (crossedFactors hTH h t).2) := by
  simp only [generatorCoordinates_apply, map_mul]
  rw [← d.generatorChart_inl (d.crossedDefect hTH lift h t),
    d.generatorChart_inl_defect hTH lift hlift, crossedWord]
  group

private def rightMultiplicationDomain {G K : Type*} [Group G] [Group K] (F : G → K)
    (hF : F 1 = 1) : Subgroup G where
  carrier := {y | ∀ x, F (x * y) = F x * F y}
  one_mem' := by
    intro x
    rw [mul_one, hF, mul_one]
  mul_mem' := by
    intro y z hy hz x
    change ∀ w, F (w * y) = F w * F y at hy
    change ∀ w, F (w * z) = F w * F z at hz
    rw [← mul_assoc, hz, hy, hz, mul_assoc]
  inv_mem' := by
    intro y hy x
    change ∀ w, F (w * y) = F w * F y at hy
    have hi : F y⁻¹ * F y = 1 := by
      simpa only [inv_mul_cancel, hF] using (hy y⁻¹).symm
    calc
      F (x * y⁻¹) = F ((x * y⁻¹) * y) * F y⁻¹ := by
        rw [hy, mul_assoc, mul_eq_one_iff_eq_inv.mp hi, mul_inv_cancel, mul_one]
      _ = F x * F y⁻¹ := by rw [mul_assoc, inv_mul_cancel, mul_one]

/-- The action of the second factor and its multiplication with lifts of
generators of the first quotient factor determine the extension group. -/
private theorem mulEquiv_of_same_generator_data {ι : Type*}
    (d' : RelativeSylowExtension T H f E') (hf : Function.Surjective f)
    (hTH : T.IsComplement' H) (u : ι → T) (hu : Subgroup.closure (Set.range u) = ⊤)
    (lift : T → P) (hlift : Function.RightInverse lift f)
    (ha : d.rightAction = d'.rightAction)
    (hd : ∀ h j, d.crossedDefect hTH lift h (u j) = d'.crossedDefect hTH lift h (u j)) :
    Nonempty (E ≃* E') := by
  let F := (d.generatorCoordinates hf hTH).symm.trans (d'.generatorCoordinates hf hTH)
  have hcoords (p : P) (h : H) :
      F (d.generatorCoordinates hf hTH (p, h)) = d'.generatorCoordinates hf hTH (p, h) :=
    congrArg (d'.generatorCoordinates hf hTH) ((d.generatorCoordinates hf hTH).symm_apply_apply _)
  have hleft (p : P) : F (d.left p) = d'.left p := by
    simpa only [generatorCoordinates_apply, map_one, mul_one] using hcoords p 1
  have hright (h : H) : F (d.right h) = d'.right h := by
    simpa only [generatorCoordinates_apply, map_one, one_mul] using hcoords 1 h
  have hF : F 1 = 1 := by simpa only [map_one] using hleft 1
  let M := rightMultiplicationDomain F hF
  have hK : f.ker ≤ M.comap d.left := by
    intro p hp
    let k : f.ker := ⟨p, hp⟩
    change ∀ x, F (x * d.left k.val) = F x * F (d.left k.val)
    intro x
    obtain ⟨⟨a, b⟩, rfl⟩ := (d.generatorCoordinates hf hTH).surjective x
    rw [d.generatorCoordinates_mul_kernel, hcoords, hcoords, hleft,
      d'.generatorCoordinates_mul_kernel, ha]
  have hU (j : ι) : lift (u j) ∈ M.comap d.left := by
    change ∀ x, F (x * d.left (lift (u j))) = F x * F (d.left (lift (u j)))
    intro x
    obtain ⟨⟨a, b⟩, rfl⟩ := (d.generatorCoordinates hf hTH).surjective x
    rw [d.generatorCoordinates_mul_lift hf hTH lift hlift, hcoords, hcoords, hleft,
      d'.generatorCoordinates_mul_lift hf hTH lift hlift, hd]
  have hmap : (M.comap d.left).map f = ⊤ := by
    apply top_unique
    rw [← hu, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨lift (u j), hU j, hlift (u j)⟩
  have hMleft : M.comap d.left = ⊤ := by
    rw [← Subgroup.comap_map_eq_self hK, hmap, Subgroup.comap_top]
  have hMright (h : H) : d.right h ∈ M := by
    change ∀ x, F (x * d.right h) = F x * F (d.right h)
    intro x
    obtain ⟨⟨a, b⟩, rfl⟩ := (d.generatorCoordinates hf hTH).surjective x
    rw [d.generatorCoordinates_mul_right, hcoords, hcoords, hright,
      d'.generatorCoordinates_mul_right]
  refine ⟨{ F with map_mul' := ?_ }⟩
  intro x y
  have hy : y ∈ M := by
    obtain ⟨⟨p, h⟩, rfl⟩ := (d.generatorCoordinates hf hTH).surjective y
    rw [generatorCoordinates_apply]
    have hp : p ∈ M.comap d.left := by rw [hMleft]; exact Subgroup.mem_top p
    exact M.mul_mem hp (hMright h)
  exact hy x

end RelativeSylowExtension

/-- A generator of the first quotient factor requires one kernel value
for each element of the second factor. -/
theorem gWith_relativeSylowExtension_generator_le {P Q : Type} [Group P] [Group Q]
    [Finite P] [Finite Q] (T H : Subgroup Q) (f : P →* T) (hf : Function.Surjective f)
    (hTH : T.IsComplement' H) (n : ℕ) :
    gWith (fun E => Nonempty (RelativeSylowExtension T H f E)) n ≤
      Nat.card (H →* MulAut f.ker) * Nat.card f.ker ^ (Nat.card H * Group.rank T) := by
  classical
  obtain ⟨U, hUcard, hU⟩ := Group.rank_spec T
  let u : U → T := Subtype.val
  have hu : Subgroup.closure (Set.range u) = ⊤ := by
    rw [show Set.range u = (U : Set T) from Subtype.range_coe, hU]
  let lift := Function.surjInv hf
  let : Finite (MulAut f.ker) := Finite.of_injective
    (fun e : MulAut f.ker => (e : f.ker → f.ker)) DFunLike.coe_injective
  let : Finite (H →* MulAut f.ker) := Finite.of_injective
    (fun e : H →* MulAut f.ker => (e : H → MulAut f.ker)) DFunLike.coe_injective
  let X := classesWith (fun E => Nonempty (RelativeSylowExtension T H f E)) n
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (d : RelativeSylowExtension T H f E),
      cls E = x.val := by
    obtain ⟨E, ⟨_, ⟨d⟩⟩, hE⟩ := x.property
    exact ⟨E, d, hE⟩
  choose E d hd using hrep
  let code (x : X) : (H →* MulAut f.ker) × (H → U → f.ker) :=
    ((d x).rightAction, fun h j => (d x).crossedDefect hTH lift h (u j))
  have hinj : Function.Injective code := by
    intro x y hxy
    have he := (d x).mulEquiv_of_same_generator_data (d y) hf hTH u hu lift
      (Function.surjInv_eq hf) (congrArg Prod.fst hxy)
      (fun h j => congrFun (congrFun (congrArg Prod.snd hxy) h) j)
    exact Subtype.ext ((hd x).symm.trans (((cls_eq_iff _ _).2 he).trans (hd y)))
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ((H →* MulAut f.ker) × (H → U → f.ker)) :=
      Nat.card_le_card_of_injective code hinj
    _ = _ := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, ← pow_mul, mul_comm (Nat.card U),
        Nat.card_eq_fintype_card (α := U), Fintype.card_coe, hUcard]

/-- A quotient with odd part twenty-one and binary exponent `u` needs at
most `21 * u` kernel transition values. -/
theorem gWith_relativeSylowExtension_oddTwentyOne_le {P Q : Type} [Group P] [Group Q]
    [Finite P] [Finite Q] (T H : Subgroup Q) (f : P →* T) (hf : Function.Surjective f)
    (hTH : T.IsComplement' H) {u : ℕ} (hT : Nat.card T = 2 ^ u)
    (hH : Nat.card H = 21) (n : ℕ) :
    gWith (fun E => Nonempty (RelativeSylowExtension T H f E)) n ≤
      Nat.card (H →* MulAut f.ker) * Nat.card f.ker ^ (21 * u) := by
  have hr := rank_le_of_card_two_pow T hT
  have hpow : Nat.card H * Group.rank T ≤ 21 * u := by
    rw [hH]
    exact Nat.mul_le_mul_left 21 hr
  exact (gWith_relativeSylowExtension_generator_le T H f hf hTH n).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.card_pos hpow))

end Erdos1160

/-- info: 'Erdos1160.gWith_relativeSylowExtension_oddTwentyOne_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_relativeSylowExtension_oddTwentyOne_le
