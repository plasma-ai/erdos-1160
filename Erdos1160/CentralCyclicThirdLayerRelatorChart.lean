module

public import Erdos1160.CyclicKernelRelatorCount
public import Erdos1160.ThirdLayerCyclicSquareFibers
public import Erdos1160.GroupExtensionKernelCount

/-!
# Chart coverage for central cyclic third layers
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

private theorem binaryExtensionGenerator_sq {d : ℕ} (i : Fin d) : binaryExtensionGenerator i ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  change 2 • (Pi.single i 1 : Fin d → ZMod 2) = 0
  ext j
  change 2 • (Pi.single i 1 : Fin d → ZMod 2) j = 0
  rw [two_nsmul, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- A central cyclic third layer gives an extension chart whose strict commutators
are constrained by the twisted-square equation. -/
theorem exists_centralCyclicThirdLayerRelatorChart {N : Type} [Group N] [Finite N]
    (G : FiniteGrp.{0}) {d k s : ℕ} (hp : IsPGroup 2 G) (hd : Group.rank G = d) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    IsCyclic K → K ≤ center G → Nat.card K = 2 ^ s → 2 ≤ s → Nat.card R = 2 ^ (k + s) →
      (N ≃* R) → ∃ c : CyclicKernelRelatorCode N d k, Nonempty (BinaryExtensionRelatorChart c.data G) := by
  classical
  dsimp only
  intro hcyc hcent hs hs₂ hR e
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let : IsCyclic K := hcyc
  obtain ⟨q⟩ := exists_exponentTwoLayerQuotient_mulEquiv_rank hp
  rw [hd] at q
  let S := changeKernel e (extensionOfQuotient R q)
  choose x hx using fun i : Fin d => S.rightHom_surjective (binaryExtensionGenerator i)
  have hsq (i : Fin d) : ∃ v : N, S.inl v = x i ^ 2 := by
    rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow, hx,
      binaryExtensionGenerator_sq]
  choose sq hsq using hsq
  have hc (i : Fin d) (j : Fin i.val) : ∃ v : N, S.inl v = ⁅x i, x (Fin.castLE i.isLt.le j)⁆ := by
    rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_commutatorElement,
      hx, hx]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  choose comm hcomm using hc
  obtain ⟨z, _, _, hz⟩ := exists_cyclicThirdLayer_involution hs (by omega)
  let zN := e.symm ⟨(z : G), exponentTwoLayer_le R z.property⟩
  have hzn : S.inl zN = (z : G) := by
    change ((e (e.symm ⟨(z : G), exponentTwoLayer_le R z.property⟩)) : G) = (z : G)
    rw [MulEquiv.apply_symm_apply]
  let a (i : Fin d) := S.conjAct (x i)
  have hdef (i : Fin d) (u : N) : S.inl (kernelActionDefect (a i) u) = ⁅(e u : G), x i⁆ := by
    rw [kernelActionDefect, map_mul, map_inv, S.inl_conjAct_comm]
    rw [← thirdLayer_commutator_swap_of_central hcent (e u) (x i)]
    rfl
  have hbin (i : Fin d) (u : N) :
      kernelActionDefect (a i) u = 1 ∨ kernelActionDefect (a i) u = zN := by
    let v : K := ⟨⁅(e u : G), x i⁆, mem_sup_left
      (commutator_mem_commutator (e u).property (mem_top (x i)))⟩
    have hv : v ^ 2 = 1 := Subtype.ext (commutator_sq_eq_one_of_central_nextLayer hcent (e u) (x i))
    rcases hz v hv with he | he
    · apply Or.inl
      apply S.inl_injective
      rw [hdef, map_one]
      exact congrArg Subtype.val he
    · apply Or.inr
      apply S.inl_injective
      rw [hdef, hzn]
      exact congrArg Subtype.val he
  have hcap (i : Fin d) (v : N) : Nat.card {u : N // kernelTwistedSquare (a i) u = v} ≤ 2 ^ k := by
    let f (u : {u : N // kernelTwistedSquare (a i) u = v}) :
        {r : R // (r : G) ^ 2 * ⁅(r : G), x i⁆ = (e v : G)} :=
      ⟨e u.val, by
        rw [← hdef i u.val]
        change (S.inl u.val) ^ 2 * S.inl (kernelActionDefect (a i) u.val) = S.inl v
        rw [← map_pow, ← map_mul, ← kernelTwistedSquare, u.property]⟩
    have hf : Function.Injective f := by
      intro u v hu
      exact Subtype.ext (e.injective (congrArg Subtype.val hu))
    exact (Nat.card_le_card_of_injective f hf).trans
      (natCard_twistedSquareFiber_le_of_cyclic_thirdLayer hcent hs hs₂ hR (x i) (e v))
  let a' : CyclicKernelActionTuple N d k := ⟨(zN, a), hbin, hcap⟩
  have hrel (i : Fin d) (j : Fin i.val) :
      kernelTwistedSquare (a i) (comm i j) = kernelActionDefect (a (Fin.castLE i.isLt.le j)) (sq i) := by
    apply S.inl_injective
    rw [kernelTwistedSquare, map_mul, map_pow, hdef, hdef]
    change S.inl (comm i j) ^ 2 * ⁅S.inl (comm i j), x i⁆ =
      ⁅S.inl (sq i), x (Fin.castLE i.isLt.le j)⁆
    rw [hcomm, hsq, thirdLayer_square_commutator_of_central hcent]
    let u := ⁅x i, x (Fin.castLE i.isLt.le j)⁆
    have hu : u ∈ R := mem_sup_left (commutator_mem_commutator (mem_top _) (mem_top _))
    have hmem : ⁅u, x i⁆ ∈ K := mem_sup_left (commutator_mem_commutator hu (mem_top _))
    exact mem_center_iff.mp (hcent hmem) (u ^ 2)
  exact ⟨⟨(a', sq), fun i j => ⟨comm i j, hrel i j⟩⟩,
    ⟨S, x, hx, fun _ => rfl, fun i => (hsq i).symm, fun i j => (hcomm i j).symm⟩⟩

end Erdos1160

/-- info: 'Erdos1160.exists_centralCyclicThirdLayerRelatorChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_centralCyclicThirdLayerRelatorChart
