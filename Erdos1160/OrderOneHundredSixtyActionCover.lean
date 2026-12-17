module

public import Erdos1160.OrderFiveOrbitSixteen
public import Erdos1160.OrderSixteenPrimeActions
public import Erdos1160.SylowCore

/-!
# Actions of an order-ten group on an order-sixteen group

The two generators of the quotient have orders five and two. Conjugating
the rotation image into a fixed Sylow five subgroup bounds its choices.
The reflection image is determined by its value at a single nonidentity
element whose rotation orbit generates the kernel.
-/

@[expose] public section

open scoped Pointwise
open MulAction SemidirectProduct

namespace Erdos1160

variable {N H : Type} [Group N] [Finite N] [Group H] [Finite H]

private theorem order_ten_generators (hH : Nat.card H = 10) :
    ∃ r s : H, orderOf r = 5 ∧ Subgroup.closure ({r, s} : Set H) = ⊤ ∧
      (Subgroup.zpowers r).Normal ∧ ∀ t : H, orderOf t = 5 → t ∈ Subgroup.zpowers r := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 5 H := Classical.choice inferInstance
  have hP : Nat.card P = 5 ∧ P.index = 2 :=
    sylow_card_index_of_card_eq_two_pow_mul_prime P (a := 1) (by decide) hH
  have hd : Nat.card (Sylow 5 H) ∣ 2 := hP.2 ▸ P.card_dvd_index
  have hmod := card_sylow_modEq_one (p := 5) (G := H)
  change Nat.card (Sylow 5 H) % 5 = 1 at hmod
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  let : Subsingleton (Sylow 5 H) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨r₀, hr₀⟩ := exists_prime_orderOf_dvd_card' (G := P) 5 (by rw [hP.1])
  let r : H := r₀
  have hr : orderOf r = 5 := (Subgroup.orderOf_coe r₀).trans hr₀
  have hz : Subgroup.zpowers r = (P : Subgroup H) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr r₀.property)
    rw [Nat.card_zpowers, hr]
    exact hP.1.le
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [hH]; decide)
  let K := Subgroup.closure ({r, s} : Set H)
  let rK : K := ⟨r, Subgroup.subset_closure (by simp)⟩
  let sK : K := ⟨s, Subgroup.subset_closure (by simp)⟩
  have hd₅ : 5 ∣ Nat.card K := by
    have h := orderOf_dvd_natCard rK
    rwa [← Subgroup.orderOf_coe rK, show (rK : H) = r from rfl, hr] at h
  have hd₂ : 2 ∣ Nat.card K := by
    have h := orderOf_dvd_natCard sK
    rwa [← Subgroup.orderOf_coe sK, show (sK : H) = s from rfl, hs] at h
  have hd₁₀ : 10 ∣ Nat.card K :=
    (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd hd₂ hd₅
  have hKtop : K = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    have hlo := Nat.le_of_dvd (Nat.card_pos (α := K)) hd₁₀
    have hhi := Nat.le_of_dvd (Nat.card_pos (α := H)) K.card_subgroup_dvd_card
    omega
  refine ⟨r, s, hr, hKtop, hz.symm ▸ P.normal_of_subsingleton, ?_⟩
  intro t ht
  have hp : IsPGroup 5 (Subgroup.zpowers t) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ht, pow_one])
  obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
  rw [Subsingleton.elim Q P] at hQ
  exact hz.symm ▸ hQ (Subgroup.mem_zpowers t)

omit [Finite N] [Finite H] in
private theorem action_on_rotation_orbit (φ : H →* MulAut N) (r s : H) (x : N) (n : ℕ) :
    φ s ((φ r ^ n) x) = (φ (s * r * s⁻¹) ^ n) (φ s x) := by
  have h : SemiconjBy (φ s) (φ r) (φ (s * r * s⁻¹)) := by
    change φ s * φ r = φ (s * r * s⁻¹) * φ s
    rw [← map_mul, ← map_mul]
    simp [mul_assoc]
  exact DFunLike.congr_fun (h.pow_right n).eq x

omit [Finite N] [Finite H] in
private theorem action_eq_of_generator_values
    {r s : H} (hgen : Subgroup.closure ({r, s} : Set H) = ⊤)
    (hconj : s * r * s⁻¹ ∈ Subgroup.zpowers r)
    {φ ψ : H →* MulAut N} (hr : φ r = ψ r)
    {x : N} (hx : φ s x = ψ s x)
    (horbit : Subgroup.closure (Set.range fun n : ℕ => (φ r ^ n) x) = ⊤) : φ = ψ := by
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hconj
  have hc : φ (s * r * s⁻¹) = ψ (s * r * s⁻¹) := by
    rw [← hj, map_zpow, map_zpow, hr]
  have hφs : (φ s).toMonoidHom = (ψ s).toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense horbit
    rintro _ ⟨n, rfl⟩
    change φ s ((φ r ^ n) x) = ψ s ((φ r ^ n) x)
    calc
      _ = (φ (s * r * s⁻¹) ^ n) (φ s x) := action_on_rotation_orbit φ r s x n
      _ = (ψ (s * r * s⁻¹) ^ n) (ψ s x) := by rw [hc, hx]
      _ = ψ s ((ψ r ^ n) x) := (action_on_rotation_orbit ψ r s x n).symm
      _ = _ := by rw [hr]
  have hs : φ s = ψ s := MulEquiv.ext fun y => DFunLike.congr_fun hφs y
  apply MonoidHom.eq_of_eqOn_dense hgen
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | hy
  · exact hr
  · rcases Set.mem_singleton_iff.mp hy with rfl
    exact hs

omit [Finite N] [Finite H] in
private theorem action_image_order_five {r : H} (hr : orderOf r = 5)
    (φ : H →* MulAut N) (hφ : φ r ≠ 1) : orderOf (φ r) = 5 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply orderOf_eq_prime _ hφ
  rw [← map_pow, ← hr, pow_orderOf_eq_one, map_one]

/-- At most eighty actions represent every order-ten action with a nontrivial
order-five image on the fixed order-sixteen kernel. -/
theorem exists_nontrivial_order_five_action_cover
    (hN : Nat.card N = 16) (hH : Nat.card H = 10) :
    ∃ A : Finset (H →* MulAut N), A.card ≤ 80 ∧
      ∀ φ : H →* MulAut N, (∃ r : H, orderOf r = 5 ∧ φ r ≠ 1) →
        ∃ ψ ∈ A, Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H)) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by rw [hN]; decide)
  obtain ⟨x, hx⟩ := exists_ne (1 : N)
  obtain ⟨r, s, hr, hgen, hnormal, hall⟩ := order_ten_generators hH
  have hconj := hnormal.conj_mem r (Subgroup.mem_zpowers r) s
  let S : Sylow 5 (MulAut N) := Classical.choice inferInstance
  have hS : Nat.card S ≤ 5 := by
    obtain ⟨d, hd⟩ := S.isPGroup'.exists_card_eq
    have hd₁ : d ≤ 1 := by
      by_contra! h
      apply twenty_five_not_dvd_card_mulAut_order_sixteen hN
      have hdvd := S.toSubgroup.card_subgroup_dvd_card
      rw [show Nat.card S.toSubgroup = 5 ^ d from hd] at hdvd
      exact (pow_dvd_pow 5 h).trans hdvd
    rw [hd]
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 5) hd₁
  let T := {f : H →* MulAut N // f r ∈ S.toSubgroup ∧ f r ≠ 1}
  let code (f : T) : S × N := (⟨f.val r, f.property.1⟩, f.val s x)
  have hcode : Function.Injective code := by
    intro f g h
    have ha : f.val r = g.val r := congrArg (fun z : S × N => (z.1 : MulAut N)) h
    have hs : f.val s x = g.val s x := congrArg Prod.snd h
    apply Subtype.ext
    exact action_eq_of_generator_values hgen hconj ha hs
      (closure_orbit_order_five_eq_top hN (f.val r)
        (action_image_order_five hr f.val f.property.2) hx)
  let : Finite T := Finite.of_injective code hcode
  let : Fintype T := Fintype.ofFinite T
  let A : Finset (H →* MulAut N) := Finset.univ.image (fun f : T => f.val)
  have hcardT : Nat.card T ≤ 80 := calc
    _ ≤ Nat.card (S × N) := Nat.card_le_card_of_injective code hcode
    _ ≤ 80 := by rw [Nat.card_prod, hN]; omega
  refine ⟨A, ?_, fun φ hφ => ?_⟩
  · have hle := Finset.card_image_le (s := (Finset.univ : Finset T)) (f := fun f => f.val)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
    exact hle.trans hcardT
  have hφr : φ r ≠ 1 := by
    intro he
    obtain ⟨t, ht, hφt⟩ := hφ
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hall t ht)
    exact hφt (by rw [map_zpow, he, one_zpow])
  let a := φ r
  have hp : IsPGroup 5 (Subgroup.zpowers a) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, action_image_order_five hr φ hφr, pow_one])
  obtain ⟨L, hL⟩ := hp.exists_le_sylow
  obtain ⟨e, he⟩ := exists_smul_eq (MulAut N) L S
  let ψ := (MulAut.conj e).toMonoidHom.comp φ
  have hψS : ψ r ∈ S.toSubgroup := by
    change MulAut.conj e a ∈ (S : Set (MulAut N))
    rw [← he, Sylow.coe_smul]
    exact Set.smul_mem_smul_set (hL (Subgroup.mem_zpowers a))
  have hψr : ψ r ≠ 1 := by
    intro h
    change MulAut.conj e (φ r) = 1 at h
    apply hφr
    apply (MulAut.conj e).injective
    simpa only [map_one] using h
  refine ⟨ψ, Finset.mem_image.mpr ⟨⟨ψ, hψS, hψr⟩, Finset.mem_univ _, rfl⟩, ?_⟩
  refine ⟨SemidirectProduct.congr e (MulEquiv.refl H) (fun t => ?_)⟩
  ext y
  change e (φ t y) = (MulAut.conj e (φ t)) (e y)
  rw [MulAut.conj_apply, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply,
    MulEquiv.symm_apply_apply]

end Erdos1160

/-- info: 'Erdos1160.exists_nontrivial_order_five_action_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_nontrivial_order_five_action_cover
