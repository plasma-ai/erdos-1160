module

public import Erdos1160.PrimeSquareSylowSplitCount
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderFourAndSix
import Erdos1160.OrderTwelve
import Erdos1160.OrderTwicePrimeSquare
import Erdos1160.PrimeTimesSmaller

/-!
# Normal prime-square Sylow subgroups with mixed complements

For a complement of order `q ^ a * r`, its two Sylow subgroups generate
the complement. The first action can be conjugated into a fixed Sylow
subgroup of the kernel automorphism group. The second action is trivial
if the automorphism group order is coprime to `r`.
-/

@[expose] public section

open CategoryTheory Finset

open scoped BigOperators Pointwise

namespace Erdos1160

private theorem card_prime_domain_hom_le {R H : Type*} [Group R] [Finite R]
    [Group H] [Finite H] {r A : ℕ} (hr : r.Prime) (hR : Nat.card R = r)
    (hA : 0 < A) (hH : Nat.card H ∣ A) :
    Nat.card (R →* H) ≤ if r ∣ A then A else 1 := by
  by_cases h : r ∣ A
  · rw [ite_eq_left h]
    have hRank : Group.rank R ≤ 1 := rank_le_of_card_prime_pow R hr (a := 1)
      (by simpa only [pow_one] using hR)
    calc
      _ ≤ Nat.card H ^ Group.rank R := card_monoidHom_le_card_pow_rank
      _ ≤ A ^ Group.rank R := Nat.pow_le_pow_left (Nat.le_of_dvd hA hH) _
      _ ≤ A := by simpa only [pow_one] using Nat.pow_le_pow_right hA hRank
  · rw [ite_eq_right h]
    let : Finite (R →* H) := Finite.of_injective
      (fun f : R →* H => (f : R → H)) DFunLike.coe_injective
    apply Finite.card_le_one_iff_subsingleton.mpr
    refine ⟨fun f g => ?_⟩
    have htrivial (φ : R →* H) (x : R) : φ x = 1 := by
      have hd := (orderOf_map_dvd φ x).trans (hR ▸ orderOf_dvd_natCard x)
      rcases (Nat.dvd_prime hr).mp hd with he | he
      · exact orderOf_eq_one_iff.mp he
      · exact (h (he ▸ (orderOf_dvd_natCard (φ x)).trans hH)).elim
    exact MonoidHom.ext fun x => (htrivial f x).trans (htrivial g x).symm

private theorem split_le_of_sylow_restrictions (N Q : FiniteGrp.{0})
    {q r a A B C n : ℕ} [Fact q.Prime] [Fact r.Prime]
    (hqr : q.Coprime r) (hQ : Nat.card Q = q ^ a * r)
    (hA : 0 < A) (hAut : Nat.card (MulAut N) ∣ A)
    (S : Sylow q (MulAut N)) (hS : Nat.card S ≤ B)
    (hC : (if r ∣ A then A else 1) ≤ C) :
    gWith (HasSplitPresentation N Q) n ≤ B ^ a * C := by
  classical
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hq : q.Prime := Fact.out
  have hr : r.Prime := Fact.out
  let P : Sylow q Q := default
  let R : Sylow r Q := default
  have hP : Nat.card P = q ^ a :=
    (sylow_card_index_of_card_eq_prime_pow_mul P hQ (hq.coprime_iff_not_dvd.mp hqr)).1
  have hR : Nat.card R = r := by
    have hQr : Nat.card Q = r ^ 1 * q ^ a := by simpa only [pow_one, mul_comm] using hQ
    simpa only [pow_one] using
      (sylow_card_index_of_card_eq_prime_pow_mul R hQr
        (hr.coprime_iff_not_dvd.mp (hqr.symm.pow_right a))).1
  let K : Subgroup Q := (P : Subgroup Q) ⊔ (R : Subgroup Q)
  have hK : K = ⊤ := by
    have hqd : q ^ a ∣ Nat.card K := hP ▸ Subgroup.card_dvd_of_le le_sup_left
    have hrd : r ∣ Nat.card K := hR ▸ Subgroup.card_dvd_of_le le_sup_right
    exact K.eq_top_of_card_eq (Nat.dvd_antisymm K.card_subgroup_dvd_card
      (hQ ▸ (hqr.pow_left a).mul_dvd_of_dvd_of_dvd hqd hrd))
  have hgen : Subgroup.closure ((P : Set Q) ∪ (R : Set Q)) = ⊤ := by
    rw [Subgroup.closure_union]
    change Subgroup.closure ((P : Subgroup Q) : Set Q) ⊔
      Subgroup.closure ((R : Subgroup Q) : Set Q) = ⊤
    simpa only [Subgroup.closure_eq] using hK
  let : Finite (Q →* MulAut N) := Finite.of_injective
    (fun f : Q →* MulAut N => (f : Q → MulAut N)) DFunLike.coe_injective
  let : Finite (P →* S) := Finite.of_injective
    (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  let : Finite (R →* MulAut N) := Finite.of_injective
    (fun f : R →* MulAut N => (f : R → MulAut N)) DFunLike.coe_injective
  let Actions := {φ : Q →* MulAut N // ∀ x : P, φ x ∈ (S : Subgroup (MulAut N))}
  let encode (φ : Actions) : (P →* S) × (R →* MulAut N) :=
    ( (φ.val.comp (P : Subgroup Q).subtype).codRestrict _ φ.property,
      φ.val.comp (R : Subgroup Q).subtype)
  have hi : Function.Injective encode := by
    intro φ ψ h
    apply Subtype.ext
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro x hx
    rcases hx with hx | hx
    · exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.fst h) (⟨x, hx⟩ : P))
    · exact DFunLike.congr_fun (congrArg Prod.snd h) (⟨x, hx⟩ : R)
  have hB : 0 < B := (Nat.card_pos (α := S)).trans_le hS
  have hFirst : Nat.card (P →* S) ≤ B ^ a :=
    card_monoidHom_le_card_pow_rank.trans ((Nat.pow_le_pow_left hS _).trans
      (Nat.pow_le_pow_right hB (rank_le_of_card_prime_pow P hq hP)))
  have hSecond : Nat.card (R →* MulAut N) ≤ C :=
    (card_prime_domain_hom_le hr hR hA hAut).trans hC
  apply gWith_split_le_of_representatives N Q n (B ^ a * C)
  refine ⟨Actions, inferInstance, Subtype.val, ?_, ?_⟩
  · calc
      _ ≤ Nat.card ((P →* S) × (R →* MulAut N)) :=
        Nat.card_le_card_of_injective encode hi
      _ = _ := Nat.card_prod _ _
      _ ≤ _ := Nat.mul_le_mul hFirst hSecond
  · intro φ
    let θ := φ.comp (P : Subgroup Q).subtype
    have hθ : IsPGroup q θ.range := P.isPGroup'.of_surjective θ.rangeRestrict θ.rangeRestrict_surjective
    obtain ⟨T, hT⟩ := hθ.exists_le_sylow
    obtain ⟨e, he⟩ := MulAction.exists_smul_eq (MulAut N) T S
    have hmap := congrArg (fun U : Sylow q (MulAut N) => (U : Subgroup (MulAut N))) he
    rw [Sylow.coe_subgroup_smul] at hmap
    let χ := (MulAut.conj e).toMonoidHom.comp φ
    have hχ (x : P) : χ x ∈ (S : Subgroup (MulAut N)) := by
      rw [← hmap]
      exact Subgroup.mem_map.mpr ⟨θ x, hT ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨χ, hχ⟩, ⟨SemidirectProduct.congr' (φ₁ := φ) e (MulEquiv.refl Q)⟩⟩

/-- Count groups with a forced normal prime-square Sylow subgroup and a
complement whose order has one additional prime factor of exponent one. -/
theorem g_prime_sq_mul_prime_pow_mul_prime_le_of_unique_sylow_count
    {p q r a B C M : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hqr : q.Coprime r) (hcop : p.Coprime (q ^ a * r))
    (hcount : ∀ d : Fin (q ^ a * r + 1), (d : ℕ) ∣ q ^ a * r → (d : ℕ) ≡ 1 [MOD p] → d.val = 1)
    (hB : q ^ ((p ^ 2 - 1) * (p ^ 2 - p)).factorization q ≤ B)
    (hC : (if r ∣ (p ^ 2 - 1) * (p ^ 2 - p) then (p ^ 2 - 1) * (p ^ 2 - p) else 1) ≤ C)
    (hM : g (q ^ a * r) ≤ M) :
    g (p ^ 2 * (q ^ a * r)) ≤ 2 * (M * (B ^ a * C)) := by
  let m := q ^ a * r
  let n := p ^ 2 * m
  let A := (p ^ 2 - 1) * (p ^ 2 - p)
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hr : r.Prime := Fact.out
  have hm : 0 < m := Nat.mul_pos (pow_pos hq.pos _) hr.pos
  have hpow : p < p ^ 2 := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)
  have hA : 0 < A := Nat.mul_pos (Nat.sub_pos_of_lt (hp.one_lt.trans hpow)) (Nat.sub_pos_of_lt hpow)
  let X := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = p ^ 2 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = m ∧ True ∧ HasSplitPresentation N Q E) n
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = n} ⊆ X := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, Q, hQ, h⟩ := split_of_card_prime_pow_mul_of_unique_sylow_count
      hcop (fun d hd he => hcount ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)⟩ hd he)
      G hG
    exact ⟨G, ⟨hG, N, hN, Q, hQ, trivial, h⟩, rfl⟩
  have hbound (N Q : FiniteGrp.{0}) (hN : Nat.card N = p ^ 2) (hQ : Nat.card Q = m) :
      gWith (HasSplitPresentation N Q) n ≤ B ^ a * C := by
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow q (MulAut N) := default
    have hS : Nat.card S ≤ B :=
      (Nat.le_of_dvd (pow_pos hq.pos _) (card_sylow_mulAut_prime_square_dvd hp hN S)).trans hB
    exact split_le_of_sylow_restrictions N Q hqr hQ hA (card_mulAut_prime_square_dvd hp hN) S hS hC
  have hX := gWith_split_le_of_kernel_and_complement_bounds
    (p ^ 2) m n (B ^ a * C) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun N Q hN hQ _ => hbound N Q hN hQ)
  calc
    _ ≤ X.ncard := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g (p ^ 2) * (g m * (B ^ a * C)) := hX
    _ ≤ _ := Nat.mul_le_mul (g_prime_sq hp).le (Nat.mul_le_mul_right _ hM)

/-- The normal subgroup of order forty-nine gives the bound at order 588. -/
theorem g_five_hundred_eighty_eight_le : g 588 ≤ 28901376 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact g_prime_sq_mul_prime_pow_mul_prime_le_of_unique_sylow_count
    (p := 7) (q := 2) (r := 3) (a := 2) (B := 32) (C := 2016) (M := 7)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) g_twelve_le_seven

/-- The order-seven part of the complement acts trivially at order 700. -/
theorem g_seven_hundred_le : g 700 ≤ 16384 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have h28 : g 28 ≤ 8 := by
    simpa only [g_four] using g_prime_mul_le_of_lt Nat.prime_seven (by decide : 0 < 4) (by decide)
  exact g_prime_sq_mul_prime_pow_mul_prime_le_of_unique_sylow_count
    (p := 5) (q := 2) (r := 7) (a := 2) (B := 32) (C := 1) (M := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) h28

/-- The normal subgroup of order one hundred twenty-one gives the bound at order 726. -/
theorem g_seven_hundred_twenty_six_le : g 726 ≤ 844800 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact g_prime_sq_mul_prime_pow_mul_prime_le_of_unique_sylow_count
    (p := 11) (q := 2) (r := 3) (a := 1) (B := 16) (C := 13200) (M := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) g_six.le

/-- The normal subgroup of order forty-nine gives the bound at order 882. -/
theorem g_eight_hundred_eighty_two_le : g 882 ≤ 1632960 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact g_prime_sq_mul_prime_pow_mul_prime_le_of_unique_sylow_count
    (p := 7) (q := 3) (r := 2) (a := 2) (B := 9) (C := 2016) (M := 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) g_eighteen_le_five

/-- The order-five part of the complement acts trivially at order 980. -/
theorem g_nine_hundred_eighty_le : g 980 ≤ 16384 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h20 : g 20 ≤ 8 := by
    simpa only [g_four] using g_prime_mul_le_of_lt Nat.prime_five (by decide : 0 < 4) (by decide)
  exact g_prime_sq_mul_prime_pow_mul_prime_le_of_unique_sylow_count
    (p := 7) (q := 2) (r := 5) (a := 2) (B := 32) (C := 1) (M := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) h20

/-- The normal subgroup of order one hundred sixty-nine gives the bound at order 1014. -/
theorem g_one_thousand_fourteen_le : g 1014 ≤ 3354624 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact g_prime_sq_mul_prime_pow_mul_prime_le_of_unique_sylow_count
    (p := 13) (q := 2) (r := 3) (a := 1) (B := 32) (C := 26208) (M := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) g_six.le

/-- The six mixed order bounds contribute at most 34766528 to the cumulative count. -/
theorem cumulative_ten_mixed_prime_square_sum_le :
    (∑ n ∈ ({588, 700, 726, 882, 980, 1014} : Finset ℕ), g n) ≤ 34766528 := by
  have hsum : (∑ n ∈ ({588, 700, 726, 882, 980, 1014} : Finset ℕ), g n) =
      g 588 + (g 700 + (g 726 + (g 882 + (g 980 + g 1014)))) := by
    norm_num [Finset.sum_insert]
  rw [hsum]
  exact Nat.add_le_add g_five_hundred_eighty_eight_le
    (Nat.add_le_add g_seven_hundred_le
      (Nat.add_le_add g_seven_hundred_twenty_six_le
        (Nat.add_le_add g_eight_hundred_eighty_two_le
          (Nat.add_le_add g_nine_hundred_eighty_le g_one_thousand_fourteen_le))))

/--
info: 'Erdos1160.g_prime_sq_mul_prime_pow_mul_prime_le_of_unique_sylow_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_prime_sq_mul_prime_pow_mul_prime_le_of_unique_sylow_count

/--
info: 'Erdos1160.cumulative_ten_mixed_prime_square_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cumulative_ten_mixed_prime_square_sum_le

end Erdos1160
