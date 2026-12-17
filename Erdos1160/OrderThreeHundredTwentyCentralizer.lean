module

public import Erdos1160.OrderFiveOrbitSixteen
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Centralizers of order-five actions on the binary kernels at order 320

A commuting automorphism is determined by the image of one point moved
by the order-five action. If its orbit generates only an index-two
subgroup, the unique nonidentity fixed point supplies the other generator.
-/

@[expose] public section

namespace Erdos1160

open MulAction

variable {N : Type*} [Group N] [Finite N]

private def orderFiveFixedSubgroup (α : MulAut N) : Subgroup N :=
  FixedPoints.subgroup (Subgroup.zpowers α) N

omit [Finite N] in
private theorem mem_orderFiveFixedSubgroup_iff (α : MulAut N) (x : N) :
    x ∈ orderFiveFixedSubgroup α ↔ α x = x := by
  rw [orderFiveFixedSubgroup, FixedPoints.mem_subgroup]
  constructor
  · exact fun h => h ⟨α, Subgroup.mem_zpowers α⟩
  · intro h a
    have hle : Subgroup.zpowers α ≤ stabilizer (MulAut N) x :=
      Subgroup.zpowers_le.mpr (mem_stabilizer_iff.mpr h)
    exact mem_stabilizer_iff.mp (hle a.property)

private theorem binary_order_five_fixed_card (hN : Nat.card N ∣ 32)
    (α : MulAut N) (hα : orderOf α = 5) :
    (Nat.card N = 16 ∧ Nat.card (orderFiveFixedSubgroup α) = 1) ∨
      (Nat.card N = 32 ∧ Nat.card (orderFiveFixedSubgroup α) = 2) := by
  let A := Subgroup.zpowers α
  let F := orderFiveFixedSubgroup α
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hA : IsPGroup 5 A := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, hα, pow_one])
  have hproper : F ≠ ⊤ := by
    intro hF
    have he : α = 1 := by
      apply MulEquiv.ext
      intro x
      apply (mem_orderFiveFixedSubgroup_iff α x).mp
      change x ∈ F
      rw [hF]
      exact Subgroup.mem_top x
    simp [he] at hα
  have hlt : Nat.card F < Nat.card N := by
    have hle := F.card_le_of_le (K := ⊤) le_top
    rw [Subgroup.card_top] at hle
    exact lt_of_le_of_ne hle (fun h => hproper (F.eq_top_of_card_eq h))
  have hn := Nat.le_of_dvd (by decide : 0 < 32) hN
  have hm := hA.card_modEq_card_fixedPoints N
  change Nat.card N % 5 = Nat.card F % 5 at hm
  have hcases : ∀ n f : Fin 33, n.val ∣ 32 → f.val ∣ n.val → f.val < n.val →
      n.val % 5 = f.val % 5 → (n.val = 16 ∧ f.val = 1) ∨ (n.val = 32 ∧ f.val = 2) := by
    decide +kernel
  exact hcases ⟨_, Nat.lt_succ_of_le hn⟩ ⟨_, hlt.trans_le (Nat.lt_succ_of_le hn).le⟩
    hN F.card_subgroup_dvd_card hlt hm

/-- An order-five automorphism on a group of order sixteen or thirty-two
fixes at most two elements. -/
theorem card_fixed_by_order_five_le_two_of_card_sixteen_or_thirty_two
    (hN : Nat.card N = 16 ∨ Nat.card N = 32) (α : MulAut N) (hα : orderOf α = 5) :
    Nat.card {x : N // α x = x} ≤ 2 := by
  have hdiv : Nat.card N ∣ 32 := by
    rcases hN with h | h
    · exact h.symm ▸ (by decide : 16 ∣ 32)
    · exact h.symm ▸ dvd_refl 32
  rw [← Nat.card_congr (Equiv.subtypeEquivRight (fun x => mem_orderFiveFixedSubgroup_iff α x))]
  rcases binary_order_five_fixed_card hdiv α hα with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private theorem order_five_orbit_closure_action {α : MulAut N} (hα : orderOf α = 5)
    {x : N} (hx : α x ≠ x) :
    let K := Subgroup.closure (Set.range fun i : ℕ => (α ^ i) x)
    ∃ β : MulAut K, orderOf β = 5 ∧ ∀ z : K, (β z : N) = α z := by
  let K := Subgroup.closure (Set.range fun i : ℕ => (α ^ i) x)
  have hxK : x ∈ K := Subgroup.subset_closure ⟨0, by simp⟩
  have hstable : K ≤ K.comap α.toMonoidHom := by
    refine (Subgroup.closure_le (K.comap α.toMonoidHom)).mpr ?_
    rintro _ ⟨i, rfl⟩
    refine Subgroup.subset_closure ⟨i + 1, ?_⟩
    change (α ^ (i + 1)) x = α ((α ^ i) x)
    rw [pow_succ', MulAut.mul_apply]
  let f : K →* K := (α.toMonoidHom.comp K.subtype).codRestrict K (fun y => hstable y.property)
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (α.injective (congrArg Subtype.val h))
  let β : MulAut K := MulEquiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  have hβpow (i : ℕ) (y : K) : ((β ^ i) y : N) = (α ^ i) y := by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [pow_succ', MulAut.mul_apply]
      change α (((β ^ i) y : K) : N) = _
      rw [ih]
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hβ : orderOf β = 5 := by
    apply orderOf_eq_prime _ ?_
    · apply MulEquiv.ext
      intro y
      apply Subtype.ext
      rw [hβpow, ← hα, pow_orderOf_eq_one]
      rfl
    · intro he
      apply hx
      exact congrArg (fun γ : MulAut K => (γ ⟨x, hxK⟩ : N)) he
  exact ⟨β, hβ, fun _ => rfl⟩

/-- The centralizer of an order-five automorphism on either binary kernel
at order 320 has at most thirty-two elements. -/
theorem card_centralizer_order_five_mulAut_le_thirty_two
    (hN : Nat.card N = 16 ∨ Nat.card N = 32) (α : MulAut N) (hα : orderOf α = 5) :
    Nat.card (Subgroup.centralizer ({α} : Set (MulAut N))) ≤ 32 := by
  let C := Subgroup.centralizer ({α} : Set (MulAut N))
  let F := orderFiveFixedSubgroup α
  have hdiv : Nat.card N ∣ 32 := by
    rcases hN with h | h
    · exact h.symm ▸ (by decide : 16 ∣ 32)
    · exact h.symm ▸ dvd_refl 32
  have hne : α ≠ 1 := by
    intro he
    simp [he] at hα
  obtain ⟨x, hx⟩ : ∃ x : N, α x ≠ x := by
    by_contra! h
    exact hne (MulEquiv.ext h)
  let R := Set.range fun i : ℕ => (α ^ i) x
  let K := Subgroup.closure R
  obtain ⟨β, hβ, hβapply⟩ := order_five_orbit_closure_action hα hx
  have hKcard : Nat.card K = 16 ∨ Nat.card K = 32 :=
    (binary_order_five_fixed_card (K.card_subgroup_dvd_card.trans hdiv) β hβ).imp
      And.left And.left
  have hcomm (γ : C) : Commute (γ : MulAut N) α :=
    Subgroup.mem_centralizer_singleton_iff.mp γ.property
  have hFpres (γ : C) {y : N} (hy : y ∈ F) : γ.val y ∈ F := by
    apply (mem_orderFiveFixedSubgroup_iff α _).mpr
    calc
      _ = γ.val (α y) := DFunLike.congr_fun (hcomm γ).symm.eq y
      _ = _ := by rw [(mem_orderFiveFixedSubgroup_iff α y).mp hy]
  obtain ⟨y, hyfixed, hgen⟩ : ∃ y : N, (∀ γ : C, γ.val y = y) ∧
      Subgroup.closure (insert y R) = ⊤ := by
    by_cases htop : K = ⊤
    · refine ⟨1, fun γ => map_one γ.val, ?_⟩
      exact top_unique (htop ▸ Subgroup.closure_mono (Set.subset_insert 1 R))
    have hlt : Nat.card K < Nat.card N := by
      have hle := K.card_le_of_le (K := ⊤) le_top
      rw [Subgroup.card_top] at hle
      exact lt_of_le_of_ne hle (fun h => htop (K.eq_top_of_card_eq h))
    have hK16 : Nat.card K = 16 := by omega
    have hN32 : Nat.card N = 32 := by omega
    have hF2 : Nat.card F = 2 := by
      rcases binary_order_five_fixed_card hdiv α hα with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨y, hy, hunique⟩ := (Nat.card_eq_two_iff' (1 : F)).mp hF2
    have hy' : (y : N) ≠ 1 := fun h => hy (Subtype.ext h)
    refine ⟨y, ?_, ?_⟩
    · intro γ
      have hnot : (⟨γ.val y, hFpres γ y.property⟩ : F) ≠ 1 := by
        intro h
        apply hy'
        exact γ.val.injective (by rw [map_one]; exact congrArg Subtype.val h)
      exact congrArg Subtype.val (hunique _ hnot)
    have hyK : (y : N) ∉ K := by
      intro hym
      have hyβ : β ⟨y, hym⟩ = ⟨y, hym⟩ := Subtype.ext
        ((hβapply _).trans ((mem_orderFiveFixedSubgroup_iff α y).mp y.property))
      exact hy' (congrArg Subtype.val (five_aut_of_sixteen_fixed_free hK16 β hβ ⟨y, hym⟩ hyβ))
    let L := Subgroup.closure (insert (y : N) R)
    have hKL : K ≤ L := Subgroup.closure_mono (Set.subset_insert _ _)
    have hL16 : 16 < Nat.card L := by
      have hle := Subgroup.card_le_of_le hKL
      rw [hK16] at hle
      refine lt_of_le_of_ne hle fun he => hyK ?_
      have hKL' : K = L := Subgroup.eq_of_le_of_card_ge hKL (by rw [hK16, ← he])
      exact hKL'.symm ▸ Subgroup.subset_closure (Set.mem_insert _ _)
    have hLdiv : Nat.card L ∣ 32 := L.card_subgroup_dvd_card.trans hdiv
    have hL32 : Nat.card L = 32 := by
      have h : ∀ d : Fin 33, d.val ∣ 32 → 16 < d.val → d.val = 32 := by decide +kernel
      exact h ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hLdiv)⟩ hLdiv hL16
    exact L.eq_top_of_card_eq (hL32.trans hN32.symm)
  have hinj : Function.Injective (fun γ : C => γ.val x) := by
    intro γ δ h
    change γ.val x = δ.val x at h
    apply Subtype.ext
    have he : γ.val.toMonoidHom = δ.val.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨i, rfl⟩
      · exact (hyfixed γ).trans (hyfixed δ).symm
      · calc
          γ.val ((α ^ i) x) = (α ^ i) (γ.val x) :=
            DFunLike.congr_fun ((hcomm γ).pow_right i).eq x
          _ = (α ^ i) (δ.val x) := by rw [h]
          _ = δ.val ((α ^ i) x) := (DFunLike.congr_fun ((hcomm δ).pow_right i).eq x).symm
    exact MulEquiv.ext (fun z => DFunLike.congr_fun he z)
  exact (Nat.card_le_card_of_injective _ hinj).trans (Nat.le_of_dvd (by decide) hdiv)

end Erdos1160

/-- info: 'Erdos1160.card_fixed_by_order_five_le_two_of_card_sixteen_or_thirty_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_fixed_by_order_five_le_two_of_card_sixteen_or_thirty_two

/-- info: 'Erdos1160.card_centralizer_order_five_mulAut_le_thirty_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_centralizer_order_five_mulAut_le_thirty_two
