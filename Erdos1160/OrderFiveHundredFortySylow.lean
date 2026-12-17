module

public import Erdos1160.NormalPrime
import Erdos1160.FourSylowThree
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Transfer

/-!
# The Sylow five action at order 540

Thirty-six Sylow five subgroups give a transfer complement of order 108.
The action of a Sylow five subgroup on this complement fixes it pointwise.
With six Sylow five subgroups the permutation kernel has order nine or
eighteen and supplies a normal subgroup of order nine.
-/

@[expose] public section

open Equiv
open scoped Pointwise

namespace Erdos1160

private theorem order108_centralizes_five {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (P K : Subgroup G) [K.Normal]
    (hP : IsPGroup 5 P) (hK : Nat.card K = 108) : K ≤ Subgroup.centralizer (P : Set G) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let act : P →* MulAut K := MulAut.conjNormal.comp P.subtype
  let : MulDistribMulAction P K := MulDistribMulAction.compHom K act
  have hsmul (p : P) (k : K) : ((p • k : K) : G) = (p : G) * k * (p : G)⁻¹ :=
    MulAut.conjNormal_apply (p : G) k
  let F := (Subgroup.centralizer (P : Set G)).comap K.subtype
  have hfixed : (F : Set K) = MulAction.fixedPoints P K := by
    ext k
    rw [MulAction.mem_fixedPoints]
    change (k : G) ∈ Subgroup.centralizer (P : Set G) ↔ _
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro hk p
      apply Subtype.ext
      rw [hsmul, hk p p.property, mul_assoc, mul_inv_cancel, mul_one]
    · intro hk p hp
      have h := congrArg (fun t : K => (t : G)) (hk ⟨p, hp⟩)
      exact mul_inv_eq_iff_eq_mul.mp ((hsmul ⟨p, hp⟩ k).symm.trans h)
  have hSinfo (S : Sylow 2 K) : Nat.card S = 4 ∧ S.index = 27 :=
    sylow_card_index_of_card_eq_prime_pow_mul (a := 2) (k := 27) S hK (by decide)
  let R : Sylow 2 K := Classical.choice inferInstance
  have hnd : ¬ 5 ∣ Nat.card (Sylow 2 K) := by
    intro hd
    have hdiv : Nat.card (Sylow 2 K) ∣ 27 := (hSinfo R).2 ▸ R.card_dvd_index
    exact (by decide : ¬ 5 ∣ 27) (hd.trans hdiv)
  obtain ⟨S, hS⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card (Sylow 2 K) hnd
  have hstable (p : P) (x : K) (hx : x ∈ (S : Subgroup K)) : p • x ∈ (S : Subgroup K) := by
    rw [← MulAction.mem_fixedPoints.mp hS p, Sylow.pointwise_smul_def]
    exact Subgroup.smul_mem_pointwise_smul x p S hx
  have hSF : (S : Subgroup K) ≤ F := by
    intro x hx
    change x ∈ (F : Set K)
    rw [hfixed]
    let f : MulAction.orbit P x → S := fun y =>
      ⟨y.1, by
        obtain ⟨p, hp⟩ := MulAction.mem_orbit_iff.mp y.property
        exact hp ▸ hstable p x hx⟩
    have hf : Function.Injective f := fun _ _ h =>
      Subtype.ext (congrArg (fun y : S => (y : K)) h)
    have hle : Nat.card (MulAction.orbit P x) ≤ 4 :=
      (Nat.card_le_card_of_injective f hf).trans_eq (hSinfo S).1
    obtain ⟨j, hj⟩ := hP.card_orbit x
    have hjzero : j = 0 := by
      by_contra hn
      have hpow : 5 ^ 1 ≤ 5 ^ j :=
        Nat.pow_le_pow_right (by decide) (Nat.one_le_iff_ne_zero.mpr hn)
      rw [hj] at hle
      omega
    let : Fintype (MulAction.orbit P x) := Fintype.ofFinite _
    exact MulAction.mem_fixedPoints_iff_card_orbit_eq_one.mpr
      (by rw [← Nat.card_eq_fintype_card, hj, hjzero, pow_zero])
  have hFfour : 4 ∣ Nat.card F := (hSinfo S).1 ▸ Subgroup.card_dvd_of_le hSF
  have hFdiv : Nat.card F ∣ 108 := hK ▸ F.card_subgroup_dvd_card
  have hFmod : 108 ≡ Nat.card F [MOD 5] := by
    have h := hP.card_modEq_card_fixedPoints K
    rwa [← hfixed, hK] at h
  have hFcert : ∀ d : Fin 109, 4 ∣ (d : ℕ) → (d : ℕ) ∣ 108 →
      108 ≡ (d : ℕ) [MOD 5] → (d : ℕ) = 108 := by
    decide +kernel
  have hFhi := Nat.le_of_dvd (by decide : 0 < 108) hFdiv
  have hFcard : Nat.card F = 108 := hFcert ⟨Nat.card F, Nat.lt_succ_of_le hFhi⟩ hFfour hFdiv hFmod
  have hFtop : F = ⊤ := F.eq_top_of_card_eq (hFcard.trans hK.symm)
  intro k hk
  exact show (⟨k, hk⟩ : K) ∈ F from hFtop ▸ Subgroup.mem_top _

private abbrev Ambient := Perm (Fin 6)

private theorem card_normalizer_order_five_perm_six_dvd (C : Subgroup Ambient)
    (hC : Nat.card C = 5) : Nat.card (Subgroup.normalizer (C : Set Ambient)) ∣ 20 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : IsCyclic C := isCyclic_of_prime_card hC
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 5 (hC.symm ▸ dvd_rfl)
  have hx' : orderOf (x : Ambient) = 5 := (Subgroup.orderOf_coe x).trans hx
  have hcycle := Perm.isCycle_of_prime_order' (σ := (x : Ambient))
    (hx'.symm ▸ Nat.prime_five) (by rw [hx', Fintype.card_fin]; decide)
  have htype : (x : Ambient).cycleType = {5} := by rw [hcycle.cycleType, ← hcycle.orderOf, hx']
  have hcentralizer : Nat.card (Subgroup.centralizer ({(x : Ambient)} : Set Ambient)) = 5 := by
    rw [Perm.nat_card_centralizer, htype, Fintype.card_fin]
    decide
  let f := C.normalizerMonoidHom
  have hker : Nat.card f.ker ∣ 5 := by
    change Nat.card C.normalizerMonoidHom.ker ∣ 5
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set Ambient))).toEquiv]
    exact hcentralizer ▸ Subgroup.card_dvd_of_le
      (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr x.property))
  have haut : Nat.card (MulAut C) = 4 := by rw [IsCyclic.card_mulAut, hC]; decide
  have hrange : Nat.card f.range ∣ 4 := haut ▸ f.range.card_subgroup_dvd_card
  rw [← Subgroup.card_ker_mul_card_range f]
  exact Nat.mul_dvd_mul hker hrange

private theorem exists_normal_nine_of_normal_order_nine_or_eighteen
    {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hK : Nat.card K = 9 ∨ Nat.card K = 18) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 9 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 K := default
  have hP : Nat.card P = 9 ∧ P.index ∣ 2 := by
    rcases hK with hK | hK
    · have h := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 1) hK (by decide)
      exact ⟨h.1, h.2 ▸ one_dvd _⟩
    · have h := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 2) hK (by decide)
      exact ⟨h.1, dvd_of_eq h.2⟩
  have hd := P.card_dvd_index.trans hP.2
  have hm := card_sylow_modEq_one 3 K
  have hs : Nat.card (Sylow 3 K) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact h
    · rw [h] at hm
      exact ((by decide : ¬ (2 : ℕ) ≡ 1 [MOD 3]) hm).elim
  let : Subsingleton (Sylow 3 K) := Finite.card_le_one_iff_subsingleton.mp hs.le
  let : (P : Subgroup K).Characteristic := P.characteristic_of_normal P.normal_of_subsingleton
  exact ⟨(P : Subgroup K).map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hP.1⟩

/-- A group of order 540 has a normal subgroup of order five or nine. -/
theorem order540_normal_five_or_nine {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 540) :
    (∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5) ∨
      ∃ K : Subgroup G, K.Normal ∧ Nat.card K = 9 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have hP (Q : Sylow 5 G) : Nat.card Q = 5 ∧ Q.index = 108 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 108) hG (by decide)
  have hd : Nat.card (Sylow 5 G) ∣ 108 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 109, (d : ℕ) ∣ 108 → (d : ℕ) ≡ 1 [MOD 5] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 36 ∨ (d : ℕ) = 6 := by decide +kernel
  have hc : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 36 ∨ Nat.card (Sylow 5 G) = 6 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 5 G)
  rcases hc with h1 | h36 | h6
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  · let H := Subgroup.normalizer (P : Set G)
    have hH : Nat.card H = 15 := by
      have h := H.card_mul_index
      rw [show H.index = 36 from P.card_eq_index_normalizer.symm.trans h36, hG] at h
      omega
    let f := (P : Subgroup G).normalizerMonoidHom
    let : IsCyclic P := isCyclic_of_prime_card (hP P).1
    have hAut : Nat.card (MulAut P) = 4 := by rw [IsCyclic.card_mulAut, (hP P).1]; decide
    have hA : Nat.card f.range ∣ 4 := hAut ▸ f.range.card_subgroup_dvd_card
    have hD : Nat.card f.range ∣ 15 := hH ▸ Subgroup.card_range_dvd f
    have hR : f.range = ⊥ := f.range.eq_bot_of_card_eq
      (Nat.dvd_one.mp (show Nat.card f.range ∣ 1 from Nat.dvd_gcd hD hA))
    have hcentral : H ≤ Subgroup.centralizer (P : Set G) := by
      intro x hx
      have hr : f ⟨x, hx⟩ ∈ f.range := ⟨⟨x, hx⟩, rfl⟩
      rw [hR, Subgroup.mem_bot] at hr
      have hk : (⟨x, hx⟩ : H) ∈ (P : Subgroup G).normalizerMonoidHom.ker :=
        MonoidHom.mem_ker.mpr hr
      rwa [Subgroup.normalizerMonoidHom_ker] at hk
    let K := (MonoidHom.transferSylow P hcentral).ker
    have hcomp : K.IsComplement' (P : Subgroup G) :=
      MonoidHom.ker_transferSylow_isComplement' P hcentral
    have hK : Nat.card K = 108 := hcomp.index_eq_card.symm.trans (hP P).2
    have hKcentral := order108_centralizes_five (P : Subgroup G) K P.isPGroup' hK
    have htop : H = ⊤ := top_unique (hcomp.sup_eq_top ▸ sup_le
      (hKcentral.trans (Subgroup.centralizer_le_normalizer _)) P.le_normalizer)
    exact Or.inl ⟨P, Subgroup.normalizer_eq_top_iff.mp htop, (hP P).1⟩
  let v := MulAction.toPermHom G (Sylow 5 G)
  let e : Sylow 5 G ≃ Fin 6 := (Finite.equivFin _).trans (finCongr h6)
  let f := e.permCongrHom.toMonoidHom.comp v
  have hker : f.ker = v.ker := by
    ext x
    change e.permCongrHom (v x) = 1 ↔ v x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  let N := Subgroup.normalizer (P : Set G)
  have hle : f.ker ≤ N := by
    rw [hker]
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun x : Perm (Sylow 5 G) => x P) (MonoidHom.mem_ker.mp hg)
  have hN : Nat.card N = 90 := by
    have h := N.card_mul_index
    change Nat.card N * N.index = Nat.card G at h
    rw [show N.index = 6 from P.card_eq_index_normalizer.symm.trans h6, hG] at h
    omega
  have hkprime : ¬ 5 ∣ Nat.card f.ker := by
    rw [hker]
    exact not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [h6]; decide)
  let s := f.comp (P : Subgroup G).subtype
  have hsP : Nat.card s.ker ∣ 5 := by
    have h := s.ker.card_subgroup_dvd_card
    change Nat.card s.ker ∣ Nat.card P at h
    rwa [(hP P).1] at h
  have hsmap : s.ker.map (P : Subgroup G).subtype ≤ f.ker := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hsker : Nat.card s.ker = 1 := by
    rcases (Nat.dvd_prime Nat.prime_five).mp hsP with h | h
    · exact h
    · have hC := (Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective :
          Nat.card (s.ker.map (P : Subgroup G).subtype) = Nat.card s.ker)
      exact (hkprime (hC.trans h ▸ Subgroup.card_dvd_of_le hsmap)).elim
  let C := (P : Subgroup G).map f
  have hC : Nat.card C = 5 := by
    have h := Subgroup.card_ker_mul_card_range s
    rw [hsker, one_mul, (hP P).1] at h
    rwa [show s.range = C by
      change (f.comp (P : Subgroup G).subtype).range = _
      rw [MonoidHom.range_comp, Subgroup.range_subtype]] at h
  let u := f.comp N.subtype
  have hu : u.range ≤ Subgroup.normalizer (C : Set (Perm (Fin 6))) := by
    change (f.comp N.subtype).range ≤ _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact Subgroup.le_normalizer_map f
  have hU : Nat.card u.range ∣ 20 := (Subgroup.card_dvd_of_le hu).trans
    (card_normalizer_order_five_perm_six_dvd C hC)
  have hcard : Nat.card u.ker = Nat.card f.ker :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have huN := Subgroup.card_ker_mul_card_range u
  rw [hcard, hN] at huN
  have hk90 : Nat.card f.ker ∣ 90 := huN ▸ dvd_mul_right _ _
  have hkd : Nat.card f.ker ∣ 18 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hkprime).symm.dvd_of_dvd_mul_left hk90
  have htest : ∀ (k : Fin 19) (c : Fin 21), (k : ℕ) ∣ 18 → (c : ℕ) ∣ 20 →
      (k : ℕ) * (c : ℕ) = 90 → (k : ℕ) = 9 ∨ (k : ℕ) = 18 := by
    decide +kernel
  have hk : Nat.card f.ker = 9 ∨ Nat.card f.ker = 18 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hkd)⟩
      ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hU)⟩ hkd hU huN
  exact Or.inr (exists_normal_nine_of_normal_order_nine_or_eighteen f.ker hk)

end Erdos1160

/-- info: 'Erdos1160.order540_normal_five_or_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order540_normal_five_or_nine
