module

public import Erdos1160.FrattiniExtensionQuotientAction

/-!
# Actions fixing an abelian subgroup and its quotient pointwise
-/

@[expose] public section

namespace Erdos1160

section

variable {N B C : Type*} [CommGroup N] [CommGroup B] [CommGroup C]
variable (p : N →* B) (j : C →* N) (hz : ∀ c, p (j c) = 1)

def abelianKernelShearMap (f : B →* C) (z : N) : N := z * j (f (p z))

theorem abelianKernelShearMap_comp (hz : ∀ c, p (j c) = 1) (f g : B →* C) (z : N) :
    abelianKernelShearMap p j f (abelianKernelShearMap p j g z) = abelianKernelShearMap p j (f*g) z := by
  simp only [abelianKernelShearMap,map_mul,hz,mul_one,MonoidHom.mul_apply]
  ac_rfl

theorem abelianKernelShearMap_one (z : N) : abelianKernelShearMap p j 1 z = z := by
  simp [abelianKernelShearMap]

/-- A homomorphism from the quotient to the fixed subgroup adds a shear to the kernel. -/
def abelianKernelShearAction (hz : ∀ c, p (j c) = 1) : (B →* C) →* MulAut N where
  toFun f :=
    { toFun := abelianKernelShearMap p j f
      invFun := abelianKernelShearMap p j f⁻¹
      left_inv z := by rw [abelianKernelShearMap_comp p j hz, inv_mul_cancel, abelianKernelShearMap_one]
      right_inv z := by rw [abelianKernelShearMap_comp p j hz, mul_inv_cancel, abelianKernelShearMap_one]
      map_mul' x y := by simp [abelianKernelShearMap]; ac_rfl }
  map_one' := MulEquiv.ext (abelianKernelShearMap_one p j)
  map_mul' f g := MulEquiv.ext fun z => (abelianKernelShearMap_comp p j hz f g z).symm

theorem abelianKernelShearAction_apply (f : B →* C) (z : N) :
    abelianKernelShearAction p j hz f z = z * j (f (p z)) := rfl

theorem abelianKernelShearAction_injective (hp : Function.Surjective p) (hj : Function.Injective j) :
    Function.Injective (abelianKernelShearAction p j hz) := by
  intro f g he
  apply MonoidHom.ext
  intro b
  obtain ⟨z,rfl⟩ := hp b
  exact hj (mul_left_cancel (congrArg (fun e : MulAut N => e z) he))

/-- Every automorphism acting identically on both ends of the short exact sequence is a shear. -/
theorem mem_abelianKernelShearAction_range (hp : Function.Surjective p) (hj : Function.Injective j)
    (hker : p.ker = j.range) (α : MulAut N) (hfix : ∀ c, α (j c) = j c)
    (hproj : ∀ z, p (α z) = p z) : α ∈ (abelianKernelShearAction p j hz).range := by
  let d := α.toMonoidHom / MonoidHom.id N
  have hd (z : N) : d z ∈ j.range := by
    rw [← hker, MonoidHom.mem_ker]
    change p (α z / z) = 1
    rw [map_div,hproj,div_self']
  let v := (MonoidHom.ofInjective hj).symm.toMonoidHom.comp (d.codRestrict j.range hd)
  have hv (z : N) : j (v z) = d z := MonoidHom.apply_ofInjective_symm hj _
  have hker' : p.ker ≤ v.ker := by
    intro z h
    rw [hker] at h
    obtain ⟨c,rfl⟩ := h
    apply MonoidHom.mem_ker.mpr
    apply hj
    rw [hv,map_one]
    change α (j c) / j c = 1
    rw [hfix,div_self']
  let e := QuotientGroup.quotientKerEquivOfSurjective p hp
  let f := (QuotientGroup.lift p.ker v hker').comp e.symm.toMonoidHom
  have hf (z : N) : f (p z) = v z := by
    have he : e (QuotientGroup.mk z) = p z := rfl
    change QuotientGroup.lift p.ker v hker' (e.symm (p z)) = _
    rw [← he,e.symm_apply_apply]
    rfl
  refine ⟨f,MulEquiv.ext fun z => ?_⟩
  rw [abelianKernelShearAction_apply,hf,hv]
  change z * (α z / z) = α z
  rw [mul_comm, div_mul_cancel]

end

end Erdos1160
