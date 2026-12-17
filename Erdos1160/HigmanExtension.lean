module

public import Erdos1160.HigmanWordMul
public import Erdos1160.HigmanSectionBijection

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {G : Type*} [Group G]

/-- A binary vector in multiplicative coordinates has trivial square. -/
private theorem binary_squares_eq_one {d : ℕ} (v : Multiplicative (Fin d → ZMod 2)) :
    v ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd v) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

/-- A central extension between two binary vector groups has Higman coordinates.
The isomorphism respects the supplied coordinates on the quotient and the kernel. -/
theorem exists_higman_coordinates_of_central_extension_with_projection {d k : ℕ}
    (π : G →* Multiplicative (Fin d → ZMod 2))
    (ι : Multiplicative (Fin k → ZMod 2) →* G)
    (hπ : Function.Surjective π) (hι : Function.Injective ι)
    (hker : ι.range = π.ker) (hcenter : π.ker ≤ Subgroup.center G) :
    ∃ b : Idx d → Fin k → ZMod 2, ∃ e : HG b ≃* G,
      (∀ x : HG b, π (e x) = Multiplicative.ofAdd x.v) ∧
        ∀ w, e ⟨0, w⟩ = ι (Multiplicative.ofAdd w) := by
  classical
  choose a ha using fun j : Fin d => hπ (Multiplicative.ofAdd (Pi.single j 1))
  let C (w : Fin k → ZMod 2) := ι (Multiplicative.ofAdd w)
  have hC (w : Fin k → ZMod 2) (g : G) : Commute (C w) g := by
    have hm : C w ∈ ι.range := ⟨Multiplicative.ofAdd w, rfl⟩
    rw [hker] at hm
    exact (Subgroup.mem_center_iff.mp (hcenter hm) g).symm
  let c (p : Idx d) := if p.1.1 = p.1.2 then a p.1.1 ^ 2 else classTwoSwap (a p.1.1) (a p.1.2)
  have hc (p : Idx d) : c p ∈ ι.range := by
    rw [hker]
    dsimp only [c]
    split_ifs
    · exact sq_mem_ker_of_sq_eq_one π _ (binary_squares_eq_one _)
    · exact classTwoSwap_mem_ker π _ _ (mul_comm _ _)
  let b (p : Idx d) := Multiplicative.toAdd (hc p).choose
  have hb (p : Idx d) : C (b p) = c p := (hc p).choose_spec
  have hdiag (j : Fin d) : a j ^ 2 = C (b ⟨(j, j), le_rfl⟩) := by
    rw [hb]
    simp [c]
  have hswap (p : Idx d) (hp : p.1.1 < p.1.2) :
      a p.1.1 * a p.1.2 = a p.1.2 * a p.1.1 * C (b p) := by
    have h := (classTwoSwap_mul_right (a p.1.1) (a p.1.2)).symm
    rw [hb, show c p = classTwoSwap (a p.1.1) (a p.1.2) by simp [c, hp.ne]]
    exact h.trans (Subgroup.mem_center_iff.mp
      (classTwoSwap_mem_center π hcenter _ _ (mul_comm _ _)) _).symm
  have hCadd (x y : Fin k → ZMod 2) : C (x + y) = C x * C y := map_mul ι _ _
  let F : HG b →* G :=
    { toFun := fun z => bitWord a z.v * C z.w
      map_one' := by simp [one_def, C]
      map_mul' := fun x y => by
        let q := beta b x.v y.v
        have hword := bitWord_mul_of_coefficients ι hC a b hdiag hswap x.v y.v
        change bitWord a (x.v + y.v) * C (x.w + y.w + q) =
          (bitWord a x.v * C x.w) * (bitWord a y.v * C y.w)
        calc
          _ = bitWord a (x.v + y.v) * (C (x.w + y.w) * C q) := by rw [hCadd]
          _ = (bitWord a (x.v + y.v) * C q) * (C x.w * C y.w) := by
            rw [← (hC q (C (x.w + y.w))).eq, hCadd]
            simp only [mul_assoc]
          _ = (bitWord a x.v * bitWord a y.v) * (C x.w * C y.w) := by
            change (bitWord a (x.v + y.v) * ι (Multiplicative.ofAdd (beta b x.v y.v))) * _ = _
            rw [← hword]
          _ = bitWord a x.v * (bitWord a y.v * C x.w) * C y.w := by simp only [mul_assoc]
          _ = bitWord a x.v * (C x.w * bitWord a y.v) * C y.w := by rw [(hC x.w _).eq]
          _ = _ := by simp only [mul_assoc] }
  have hF : Function.Bijective F := bijective_higman_section π ι (bitWord a)
    (map_bitWord_coordinates π a ha) hι hker
  refine ⟨b, MulEquiv.ofBijective F hF, ?_, fun w => ?_⟩
  · intro x
    change π (bitWord a x.v * C x.w) = Multiplicative.ofAdd x.v
    have hm : C x.w ∈ π.ker := hker ▸ ⟨Multiplicative.ofAdd x.w, rfl⟩
    rw [map_mul, map_bitWord_coordinates π a ha, MonoidHom.mem_ker.mp hm, mul_one]
  · change bitWord a 0 * C w = C w
    rw [bitWord_zero, one_mul]

/-- A central extension with binary source and kernel has a Higman model
whose second coordinate agrees with the specified kernel coordinates. -/
theorem exists_higman_coordinates_of_central_extension {d k : ℕ}
    (π : G →* Multiplicative (Fin d → ZMod 2))
    (ι : Multiplicative (Fin k → ZMod 2) →* G)
    (hπ : Function.Surjective π) (hι : Function.Injective ι)
    (hker : ι.range = π.ker) (hcenter : π.ker ≤ Subgroup.center G) :
    ∃ b : Idx d → Fin k → ZMod 2, ∃ e : HG b ≃* G,
      ∀ w, e ⟨0, w⟩ = ι (Multiplicative.ofAdd w) := by
  obtain ⟨b, e, _, he⟩ := exists_higman_coordinates_of_central_extension_with_projection
    π ι hπ hι hker hcenter
  exact ⟨b, e, he⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_higman_coordinates_of_central_extension_with_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_higman_coordinates_of_central_extension_with_projection

/-- info: 'Erdos1160.Higman.exists_higman_coordinates_of_central_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_higman_coordinates_of_central_extension
