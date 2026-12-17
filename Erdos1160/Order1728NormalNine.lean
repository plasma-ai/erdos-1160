module

public import Erdos1160.NormalPrime
public import Erdos1160.OrderOneHundredNinetyTwo
public import Erdos1160.SplitActionCount
import all Erdos1160.Order144NormalNine
import all Erdos1160.OrderFourHundredThirtyTwo
import all Erdos1160.OrderFourHundredThirtyTwoNineActions
import all Erdos1160.OrderFourHundredThirtyTwoNormalNine
import Erdos1160.CoprimeCommutatorSplit
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderNineInvariantLine
import Erdos1160.OrderSixtyFourHighRank
import Erdos1160.PrimeOddPartAffine
import Erdos1160.SelfCentralizingOddHall

/-!
# Order 1728 with a normal subgroup of order nine

Without a normal subgroup of order three, the ternary plane splits over
an order-192 complement. We bound its actions by restricting them to a
Sylow two subgroup and a generator of a Sylow three subgroup.
-/

@[expose] public section

open CategoryTheory
open scoped commutatorElement Pointwise

namespace Erdos1160

private theorem order1728_split_of_normal_nine {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 1728) (K : Subgroup G) [K.Normal] (hK : Nat.card K = 9)
    (hno : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 3) :
    (∀ x : K, x ^ 3 = 1) ∧ ∃ Q : Subgroup G, Nat.card Q = 192 ∧
      ∃ φ : Q →* MulAut K, Nonempty (G ≃* K ⋊[φ] Q) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsMulCommutative K := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hK
  have hpow := cube_eq_one_of_normal_order_nine K hK hno
  have hqcard : Nat.card (G ⧸ K) = 192 := by
    have he := K.card_mul_index
    rw [K.index_eq_card, hK, hG] at he
    omega
  let P₀ : Sylow 2 (G ⧸ K) := default
  obtain ⟨b, _, hbcard, hbdiv⟩ := prime_sylow_two_core_quotient (p := 3) (a := 6) P₀
    (by decide) (show Nat.card (G ⧸ K) = 2 ^ 6 * 3 from hqcard)
  have hb : b ≤ 1 := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp
    (show 2 ^ b ∣ 2 ^ 1 from hbdiv)
  let M := P₀.normalCore
  let : M.Normal := inferInstance
  let H := M.comap (QuotientGroup.mk' K)
  let : H.Normal := (inferInstance : M.Normal).comap _
  have hKH : K ≤ H := QuotientGroup.le_comap_mk' K M
  have hHindex : H.index = 6 ∨ H.index = 3 := by
    rw [show H.index = M.index from M.index_comap_of_surjective (QuotientGroup.mk'_surjective K),
      M.index_eq_card, show Nat.card ((G ⧸ K) ⧸ M) = 2 ^ b * 3 from hbcard]
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hH : Nat.card H = 288 ∨ Nat.card H = 576 := by
    have he := H.card_mul_index
    rw [hG] at he
    rcases hHindex with h | h <;> rw [h] at he <;> omega
  let P : Sylow 2 H := Classical.choice inferInstance
  have hP : (Nat.card P = 32 ∨ Nat.card P = 64) ∧ 9 * Nat.card P = Nat.card H := by
    rcases hH with h | h
    · have hp : Nat.card P = 32 :=
        (sylow_card_index_of_card_eq_prime_pow_mul P (a := 5) (k := 9) h (by decide)).1
      exact ⟨Or.inl hp, by rw [hp, h]⟩
    · have hp : Nat.card P = 64 :=
        (sylow_card_index_of_card_eq_prime_pow_mul P (a := 6) (k := 9) h (by decide)).1
      exact ⟨Or.inr hp, by rw [hp, h]⟩
  let R := (P : Subgroup H).map H.subtype
  have hR : Nat.card R = Nat.card P := Subgroup.card_map_of_injective H.subtype_injective
  have hcop : Nat.Coprime (Nat.card K) (Nat.card R) := by
    rw [hK, hR]
    rcases hP.1 with h | h <;> rw [h] <;> decide
  have hKR : K ⊔ R = H := by
    let K' := K.subgroupOf H
    have hK' : Nat.card K' = 9 := (Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe hKH).toEquiv).trans hK
    have hc : K'.IsComplement' (P : Subgroup H) :=
      Subgroup.isComplement'_of_coprime (by rw [hK']; exact hP.2) (by rwa [hK', ← hK, ← hR])
    have he := congrArg (fun S : Subgroup H => S.map H.subtype) hc.sup_eq_top
    rw [Subgroup.map_sup, show K'.map H.subtype = K by
      rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left hKH], Subgroup.map_top, Subgroup.range_subtype] at he
    exact he
  let D := ⁅H, K⁆
  have hDne : D ≠ ⊥ := by
    intro hD
    let a := MulAut.conjNormal (H := K)
    have hkill : H ≤ a.ker := by
      change H ≤ (MulAut.conjNormal (H := K)).ker
      rw [conjNormal_ker_eq_centralizer K]
      exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp hD
    let b := QuotientGroup.lift H a hkill
    have hquot : Nat.card (G ⧸ H) = 3 ∨ Nat.card (G ⧸ H) = 6 := by
      rw [← H.index_eq_card]
      exact hHindex.symm
    obtain ⟨L, hL, hLinv⟩ := exists_invariant_three_of_action_of_card_three_or_six hK hpow hquot b
    let T := L.map K.subtype
    have hTnormal : T.Normal := ⟨fun x hx g => by
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
      exact ⟨a g y, hLinv (QuotientGroup.mk' H g) y hy, MulAut.conjNormal_apply g y⟩⟩
    exact hno ⟨T, hTnormal, (Subgroup.card_map_of_injective K.subtype_injective).trans hL⟩
  have hDcard : Nat.card D = 9 := by
    have hd : Nat.card D ∣ 3 ^ 2 := by
      change Nat.card D ∣ 9
      exact hK ▸ Subgroup.card_dvd_of_le (Subgroup.commutator_le_right H K)
    obtain ⟨i, hi, hc⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact (hDne (D.eq_bot_of_card_eq (hc.trans (pow_zero 3)))).elim
    · exact (hno ⟨D, inferInstance, hc.trans (pow_one 3)⟩).elim
    · exact hc
  have hD : D = K := Subgroup.eq_of_le_of_card_ge (Subgroup.commutator_le_right H K)
    (hK.trans hDcard.symm).le
  let Q := Subgroup.normalizer (R : Set G)
  have hcomp : K.IsComplement' Q :=
    hD ▸ coprime_commutator_complement_normalizer K H R hKR hcop P.normalizer_sup_eq_top
  have hQ : Nat.card Q = 192 := by
    have he := hcomp.card_mul_card
    rw [hK, hG] at he
    omega
  exact ⟨hpow, Q, hQ, _, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm⟩⟩

private abbrev Order1728Plane := FiniteGrp.of (Multiplicative (ZMod 3 × ZMod 3))

private theorem order1728_plane_action_restriction_le {P : Type} [Group P] [Finite P] [Fact (Nat.Prime 2)]
    (hP : Nat.card P = 64) (S : Sylow 2 (MulAut Order1728Plane))
    (hS : Nat.card S = 16) (hs : Nat.card {s : S // s ^ 2 = 1} = 6) :
    Nat.card (P →* S) ≤ 16 ^ 5 := by
  have hr := rank_le_of_card_two_pow P (show Nat.card P = 2 ^ 6 from hP)
  by_cases hl : Group.rank P ≤ 5
  · exact card_monoidHom_le_card_pow_rank.trans (by
      rw [hS]
      exact Nat.pow_le_pow_right (by decide : 0 < 16) hl)
  have hrank : Group.rank P = 6 := by omega
  obtain ⟨e'⟩ := order_sixty_four_rank_six_binary hP hrank
  have hsq (x : P) : x ^ 2 = 1 := by
    apply e'.injective
    rw [map_pow, map_one, pow_two]
    apply Multiplicative.toAdd.injective
    funext i
    change (e' x).toAdd i + (e' x).toAdd i = 0
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide +revert +kernel, zero_mul]
  have hbound : Nat.card {s : S // s ^ 2 = 1} ^ Group.rank P ≤ 16 ^ 5 := by
    rw [hs, hrank]
    decide
  exact (card_square_one_action_hom_le hsq).trans hbound

private theorem order1728_fixed_complement_plane_splits_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 192) : gWith (HasSplitPresentation Order1728Plane Q) 1728 ≤ 16 ^ 5 * 9 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨S, hS, hs⟩ := exists_plane_sylow_two
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  have hP : Nat.card P = 64 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 6) (k := 3) hQ (by decide)).1
  have hR : Nat.card R = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 64)
      (by simpa using hQ) (by decide)).1
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := R) 3 (by rw [hR])
  have horder : orderOf (z : Q) = 3 := (Subgroup.orderOf_coe z).trans hz
  have hzp : Subgroup.zpowers (z : Q) = (R : Subgroup Q) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, horder, hR]
  have hgen : Subgroup.closure ((P : Set Q) ∪ {(z : Q)}) = ⊤ := by
    rw [Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, hzp]
    change Subgroup.closure ((P : Subgroup Q) : Set Q) ⊔ (R : Subgroup Q) = ⊤
    rw [Subgroup.closure_eq]
    apply Subgroup.eq_top_of_card_eq
    apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _)
    rw [hQ]
    exact Nat.lcm_dvd (hP ▸ Subgroup.card_dvd_of_le le_sup_left)
      (hR ▸ Subgroup.card_dvd_of_le le_sup_right)
  let : Finite (MulAut Order1728Plane) :=
    Finite.of_injective (fun f : MulAut Order1728Plane => (f : Order1728Plane → Order1728Plane)) DFunLike.coe_injective
  let : Finite (Q →* MulAut Order1728Plane) :=
    Finite.of_injective (fun f : Q →* MulAut Order1728Plane => (f : Q → MulAut Order1728Plane)) DFunLike.coe_injective
  let : Finite (P →* S) :=
    Finite.of_injective (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  let A := {φ : Q →* MulAut Order1728Plane // ∀ x : P, φ x ∈ (S : Subgroup (MulAut Order1728Plane))}
  have hzpow : (z : Q) ^ 3 = 1 :=
    (congrArg (fun n : ℕ => (z : Q) ^ n) horder.symm).trans (pow_orderOf_eq_one _)
  let encode (φ : A) : (P →* S) × {a : MulAut Order1728Plane // a ^ 3 = 1} :=
    (((φ.val.comp (P : Subgroup Q).subtype).codRestrict _ φ.property),
      ⟨φ.val z, by rw [← map_pow, hzpow, map_one]⟩)
  have hi : Function.Injective encode := by
    intro φ ψ h
    apply Subtype.ext
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro x hx
    rcases hx with hx | hx
    · exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.fst h) (⟨x, hx⟩ : P))
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact congrArg (fun c => (c.2 : MulAut Order1728Plane)) h
  apply gWith_split_le_of_representatives Order1728Plane Q 1728 (16 ^ 5 * 9)
  refine ⟨A, inferInstance, Subtype.val, ?_, ?_⟩
  · calc
      _ ≤ Nat.card ((P →* S) × {a : MulAut Order1728Plane // a ^ 3 = 1}) :=
        Nat.card_le_card_of_injective encode hi
      _ = _ := Nat.card_prod _ _
      _ ≤ 16 ^ 5 * 9 := Nat.mul_le_mul (order1728_plane_action_restriction_le hP S hS hs)
        card_cube_one_plane_le
  · intro φ
    let θ := φ.comp (P : Subgroup Q).subtype
    have hθ : IsPGroup 2 θ.range := P.isPGroup'.of_surjective θ.rangeRestrict θ.rangeRestrict_surjective
    obtain ⟨T, hT⟩ := hθ.exists_le_sylow
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (MulAut Order1728Plane) T S
    have hmap := congrArg (fun U : Sylow 2 (MulAut Order1728Plane) => (U : Subgroup (MulAut Order1728Plane))) ha
    rw [Sylow.coe_subgroup_smul] at hmap
    let χ := (MulAut.conj a).toMonoidHom.comp φ
    have hχ (x : P) : χ x ∈ (S : Subgroup (MulAut Order1728Plane)) := by
      rw [← hmap]
      exact Subgroup.mem_map.mpr ⟨θ x, hT ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨χ, hχ⟩, ⟨SemidirectProduct.congr' (φ₁ := φ) a (MulEquiv.refl Q)⟩⟩

/-- At most 197614632960 classes of order 1728 have a normal subgroup of order nine
and no normal subgroup of order three. -/
theorem order1728_normal_nine_le :
    gWith (fun G => (∃ K : Subgroup G, K.Normal ∧ Nat.card K = 9) ∧ ¬ HasNormalPrime 3 G)
      1728 ≤ 197614632960 := by
  let P (E : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 192 ∧ HasSplitPresentation Order1728Plane Q E
  have hcover : classesWith
      (fun G => (∃ K : Subgroup G, K.Normal ∧ Nat.card K = 9) ∧ ¬ HasNormalPrime 3 G) 1728 ⊆
      classesWith P 1728 := by
    rintro _ ⟨G, ⟨hG, ⟨K, hKn, hK⟩, hno⟩, rfl⟩
    let : K.Normal := hKn
    obtain ⟨hcube, Q, hQ, φ, ⟨e⟩⟩ := order1728_split_of_normal_nine hG K hK hno
    obtain ⟨u⟩ := elementary_of_card_nine_and_cube_one hK hcube
    let v := e.trans (SemidirectProduct.congr' u (MulEquiv.refl Q))
    exact ⟨G, ⟨hG, FiniteGrp.of Q, hQ, _, ⟨v⟩⟩, rfl⟩
  have hsplit : gWith P 1728 ≤ g 192 * (16 ^ 5 * 9) := by
    apply gWith_by_kernel_le (fun Q G => HasSplitPresentation Order1728Plane Q G) 192 1728 (16 ^ 5 * 9) ?_
      order1728_fixed_complement_plane_splits_le
    rintro Q Q' G e ⟨φ, ⟨f⟩⟩
    exact ⟨_, ⟨f.trans (SemidirectProduct.congr' (MulEquiv.refl Order1728Plane) e.symm)⟩⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (hsplit.trans (Nat.mul_le_mul_right (16 ^ 5 * 9) g_one_hundred_ninety_two_le))

/-- info: 'Erdos1160.order1728_normal_nine_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order1728_normal_nine_le

end Erdos1160
