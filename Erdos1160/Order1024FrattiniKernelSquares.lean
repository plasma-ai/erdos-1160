module

public import Erdos1160.FrattiniKernelSquareSubgroupAction
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SingleActiveExtension

/-!
# Squares in an abelian Frattini kernel at order 1024

A possible involution on the four-element square subgroup contradicts
generation of the Frattini subgroup by squares.
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

private theorem order1024_frattini_extension_fixes_kernel_squares {N : Type} {E Q : Type*}
    [CommGroup N] [Finite N] [Group E] [Finite E] [CommGroup Q]
    (hE : Nat.card E = 1024) (S : GroupExtension N E Q)
    (hΦ : S.inl.range = frattini E) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hN : ∀ a : N, a ^ 4 = 1) (hW : Nat.card (powMonoidHom 2 : N →* N).range = 4) :
    ∀ (x : E) (b : N), S.conjAct x (b ^ 2) = b ^ 2 := by
  let W := (powMonoidHom 2 : N →* N).range
  let : W.Characteristic := squareMonoidHom_range_characteristic N
  let π : N →* W := (powMonoidHom 2 : N →* N).rangeRestrict
  let ρ := (MulAut.characteristic W).comp S.conjAct
  let : Finite (MulAut W) := Finite.of_injective
    (fun a : MulAut W => (a : W → W)) DFunLike.coe_injective
  have hπ (x : E) (a : N) : π (S.conjAct x a) = ρ x (π a) :=
    Subtype.ext ((map_pow (S.conjAct x) a 2).symm)
  have hπ2 (a : N) : π a * π a = 1 := by
    apply Subtype.ext
    change a ^ 2 * a ^ 2 = 1
    rw [← pow_add]
    exact hN a
  have hd₁ : Nat.card ρ.range ∣ 1024 := hE ▸ Subgroup.card_range_dvd ρ
  have hd₂ : Nat.card ρ.range ∣ 6 :=
    ρ.range.card_subgroup_dvd_card.trans (card_mulAut_prime_square_dvd Nat.prime_two hW)
  have hd : Nat.card ρ.range ∣ 2 := by
    simpa only [show Nat.gcd 1024 6 = 2 by decide] using Nat.dvd_gcd hd₁ hd₂
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with hc | hc
  · have hs : Subsingleton ρ.range :=
      (Finite.card_le_one_iff_subsingleton).mp (Nat.le_of_eq hc)
    intro x b
    have he : ρ.rangeRestrict x = 1 := Subsingleton.elim _ _
    have hρ := congrArg Subtype.val he
    exact congrArg Subtype.val (DFunLike.congr_fun hρ (π b))
  · exfalso
    obtain ⟨α, hα, hunique⟩ := (Nat.card_eq_two_iff' (1 : ρ.range)).mp hc
    obtain ⟨y, hy⟩ := α.property
    have hposs (x : E) : ρ x = 1 ∨ ρ x = α.val := by
      by_cases hx : ρ.rangeRestrict x = 1
      · exact Or.inl (congrArg Subtype.val hx)
      · exact Or.inr (congrArg Subtype.val (hunique _ hx))
    let L := (α.val.toMonoidHom.eqLocus (MonoidHom.id W)).comap π
    let K := L.map S.inl
    let : K.Normal := ⟨fun _ hz x => by
      obtain ⟨a, ha, rfl⟩ := hz
      rw [← S.inl_conjAct_comm]
      apply mem_map_of_mem
      change α.val (π a) = π a at ha
      change α.val (π (S.conjAct x a)) = π (S.conjAct x a)
      rw [hπ]
      rcases hposs x with hx | hx
      · rwa [hx, MulAut.one_apply]
      · rwa [hx, ha]⟩
    have hsquare (x : E) : x ^ 2 ∈ K := by
      have hk : x ^ 2 ∈ S.rightHom.ker := by
        change S.rightHom (x ^ 2) = 1
        rw [map_pow, hQ]
      obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
      rw [← ha]
      apply mem_map_of_mem
      change α.val (π a) = π a
      rcases hposs x with hx | hx
      · have hs : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
          change S.rightHom (y * x * (x * y)⁻¹) = 1
          simp only [map_mul, map_inv]
          rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
        obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hs)
        have hb' : y * x = S.inl b * (x * y) := by rw [hb, inv_mul_cancel_right]
        have hn := congrArg π (frattini_extension_swap_norm S x y a b ha.symm hb')
        rw [hπ, hy, map_mul, map_mul, hπ, hx, MulAut.one_apply, hπ2, one_mul] at hn
        exact hn
      · have hf := congrArg π (fixed_square_of_active_lift S x a ha.symm)
        rwa [hπ, hx] at hf
    have hP : IsPGroup 2 E := IsPGroup.of_card (n := 10) hE
    have hK := frattini_le_normal_of_squares_mem hP K hsquare
    rw [← hΦ] at hK
    apply hα
    apply Subtype.ext
    apply MulEquiv.ext
    intro w
    obtain ⟨a, rfl⟩ := MonoidHom.rangeRestrict_surjective (powMonoidHom (α := N) 2) w
    obtain ⟨b, hb, hba⟩ := hK (show S.inl a ∈ S.inl.range from ⟨a, rfl⟩)
    have he := S.inl_injective hba
    change α.val (π b) = π b at hb
    exact he ▸ hb

end Erdos1160
