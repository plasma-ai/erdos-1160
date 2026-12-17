module

public import Erdos1160.BinaryAlternatingBasis
public import Erdos1160.CentralPrimeSubgroup
public import Erdos1160.FrattiniCoordinates
public import Erdos1160.HigmanClassTwoCount
public import Erdos1160.HigmanQuadraticAction

/-!
# High generator ranks at order 128

A rank-six group has a central Frattini subgroup of order two, and
an alternating basis for the polar form leaves four polar types and
six binary square coordinates. A rank-seven group is elementary abelian.
-/

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

private theorem binary_sq_eq_one {d : ℕ} (x : Multiplicative (Fin d → ZMod 2)) :
    x ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd x) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

/-- A binary group whose Frattini subgroup has order two has a one-dimensional central coordinate. -/
private theorem nearly_full_rank_binary_higman {r : ℕ} {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 2 ^ (r + 1)) (hrank : Group.rank G = r) :
    ∃ b : Higman.Idx r → Fin 1 → ZMod 2, Higman.Spans b ∧ Nonempty (Higman.HG b ≃* G) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 G := IsPGroup.of_card (show Nat.card G = 2 ^ (r + 1) from hcard)
  let F := frattini G
  have hF : Nat.card F = 2 := by
    have h := F.card_mul_index
    rw [F.index_eq_card, card_frattini_quotient_two_pow_rank hP, hrank, hcard] at h
    rw [pow_succ, mul_comm (2 ^ r) 2] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos r) h
  obtain ⟨Z, hZ, hzcenter, hzF⟩ := exists_central_prime_le_normal hP F (by rw [hF])
  have heq : Z = F := Subgroup.eq_of_le_of_card_ge hzF (hF.trans hZ.symm).le
  have hFcenter : F ≤ center G := heq ▸ hzcenter
  obtain ⟨eF⟩ := frattini_binary_coordinates hP
  let S := closure (Set.range fun x : G => x ^ 2)
  have hSF : S ≤ F := by
    change closure (Set.range fun x : G => x ^ 2) ≤ F
    rw [Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    apply (QuotientGroup.eq_one_iff (N := F) _).mp
    apply eF.injective
    change eF (QuotientGroup.mk' F (x ^ 2)) = eF 1
    rw [map_one, map_pow, map_pow]
    exact binary_sq_eq_one _
  have hS : Nat.card S = 2 := by
    have hle := (Subgroup.card_le_of_le hSF).trans_eq hF
    have hpos : 0 < Nat.card S := Nat.card_pos
    by_contra hne
    have hone : Nat.card S = 1 := by omega
    have hbot : S = ⊥ := S.eq_bot_of_card_eq hone
    have hsq (x : G) : x ^ 2 = 1 := by
      have hx : x ^ 2 ∈ S := subset_closure ⟨x, rfl⟩
      rwa [hbot, mem_bot] at hx
    obtain ⟨d, ⟨e⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hsq
    have hd : d = r := (rank_binary_coordinates d).symm.trans ((Group.rank_congr e).symm.trans hrank)
    have hc : Nat.card (Multiplicative (Fin d → ZMod 2)) = 2 ^ (r + 1) :=
      (Nat.card_congr e.toEquiv).symm.trans hcard
    change Nat.card (Fin d → ZMod 2) = 2 ^ (r + 1) at hc
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod, hd] at hc
    rw [pow_succ] at hc
    have hpos := Nat.two_pow_pos r
    omega
  have hsquare (x : S) : x ^ 2 = 1 := by
    rw [← hS]
    exact pow_card_eq_one'
  obtain ⟨d, k, b, hb, ⟨e⟩⟩ :=
    Higman.exists_spanning_higman_of_central_squares (hSF.trans hFcenter) hsquare
  have hsc : Nat.card (closure (Set.range fun x : Higman.HG b => x ^ 2)) = Nat.card S := by
    change _ = Nat.card (closure (Set.range fun x : G => x ^ 2))
    rw [← Higman.map_square_closure_eq e]
    exact Nat.card_congr
      ((closure (Set.range fun x : Higman.HG b => x ^ 2)).equivMapOfInjective
        e.toMonoidHom e.injective).toEquiv
  have hk' : 2 ^ k = 2 := (Higman.card_square_closure_HG hb).symm.trans (hsc.trans hS)
  have hk : k = 1 := Nat.pow_right_injective (by decide : 1 < 2) hk'
  have hd' : 2 ^ (d + k) = 2 ^ (r + 1) :=
    (Higman.card_HG b).symm.trans ((Nat.card_congr e.toEquiv).trans hcard)
  have hdk : d + k = r + 1 := Nat.pow_right_injective (by decide : 1 < 2) hd'
  have hd : d = r := by omega
  subst k
  subst d
  exact ⟨b, hb, ⟨e⟩⟩


namespace Higman

private def standardBinaryScalarFamily {d : ℕ} (r : ℕ) (s : Fin d → ZMod 2)
    (p : Idx d) : Fin 1 → ZMod 2 := fun _ =>
  if p.1.1 = p.1.2 then s p.1.1 else binaryAlternatingEntry r p.1.1.val p.1.2.val

private theorem exists_standard_binary_scalar_family {d : ℕ} (b : Idx d → (Fin 1 → ZMod 2)) :
    ∃ (r : Fin (d / 2 + 1)) (s : Fin d → ZMod 2) (A : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)),
      ∀ v, quad (standardBinaryScalarFamily r.val s) v = quad b (A v) := by
  let V := Fin d → ZMod 2
  let Q := (betaBilin b).toQuadraticMap
  let P : QuadraticForm (ZMod 2) V := (LinearMap.proj (0 : Fin 1)).compQuadraticMap Q
  have hAlt : P.polarBilin.IsAlt := by
    intro x
    change QuadraticMap.polar P x x = 0
    rw [QuadraticMap.polar_self, two_nsmul, CharTwo.add_self_eq_zero]
  obtain ⟨r, hr, e, he⟩ := exists_binaryAlternatingBasis d (by simp [V]) P.polarBilin hAlt
  let A := (Pi.basisFun (ZMod 2) (Fin d)).equiv e (Equiv.refl _)
  have hA (i : Fin d) : A (Pi.single i 1) = e i := by
    simpa only [A, Pi.basisFun_apply, Equiv.refl_apply] using
      (Pi.basisFun (ZMod 2) (Fin d)).equiv_apply e (Equiv.refl _) (i := i)
  let s : V := fun i => P (e i)
  have hs : decode (Q.comp A.toLinearMap) = standardBinaryScalarFamily r s := by
    funext ⟨⟨i, j⟩, hij⟩ k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    by_cases h : i = j
    · subst j
      simp only [decode, standardBinaryScalarFamily, ↓reduceIte, QuadraticMap.comp_apply,
        LinearEquiv.coe_coe, hA, s]
      rfl
    · simp only [decode, standardBinaryScalarFamily, h, ↓reduceIte, Pi.sub_apply, QuadraticMap.comp_apply,
        LinearEquiv.coe_coe, map_add, hA]
      exact he i j
  refine ⟨⟨r, by omega⟩, s, A, fun v => ?_⟩
  change quad (standardBinaryScalarFamily r s) v = _
  rw [← hs, quad_decode_quadratic]
  rfl

end Higman

/-- At most 256 order-128 group classes have generator rank six. -/
theorem g_one_hundred_twenty_eight_rank_six_le :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 6) 128 ≤ 256 := by
  let I := Fin 4 × (Fin 6 → ZMod 2)
  let code (i : I) := cls (FiniteGrp.of (Higman.HG (Higman.standardBinaryScalarFamily i.1.val i.2)))
  have hcover : classesWith (fun G : FiniteGrp.{0} => Group.rank G = 6) 128 ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hrank⟩, rfl⟩
    obtain ⟨b, _, ⟨e⟩⟩ := nearly_full_rank_binary_higman (r := 6) hG hrank
    obtain ⟨r, s, A, hA⟩ := Higman.exists_standard_binary_scalar_family b
    obtain ⟨u⟩ := Higman.nonempty_mulEquiv_of_quad_equiv A.toAddEquiv (AddEquiv.refl _) hA
    exact ⟨(r, s), (cls_eq_iff _ _).2 ⟨u.trans e⟩⟩
  have hcount : Nat.card I = 256 := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_zmod]
    decide
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = _ := hcount

/-- An order-128 group of rank seven is elementary abelian. -/
theorem order_one_hundred_twenty_eight_rank_seven_binary {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 128) (hrank : Group.rank G = 7) :
    Nonempty (G ≃* Multiplicative (Fin 7 → ZMod 2)) := by
  have hP : IsPGroup 2 G := IsPGroup.of_card (show Nat.card G = 2 ^ 7 from hcard)
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  have hsize : Nat.card G = Nat.card (G ⧸ frattini G) := by
    rw [card_frattini_quotient_two_pow_rank hP, hrank, hcard]
    rfl
  let q := QuotientGroup.mk' (frattini G)
  have hbij : Function.Bijective q :=
    (Nat.bijective_iff_surjective_and_card q).mpr ⟨QuotientGroup.mk'_surjective _, hsize⟩
  rw [hrank] at e
  exact ⟨(MulEquiv.ofBijective q hbij).trans e⟩

/-- At most one order-128 class has generator rank seven. -/
theorem g_one_hundred_twenty_eight_rank_seven_le_one :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 7) 128 ≤ 1 := by
  let C := cls (FiniteGrp.of (Multiplicative (Fin 7 → ZMod 2)))
  have hsub : classesWith (fun G : FiniteGrp.{0} => Group.rank G = 7) 128 ⊆ {C} := by
    rintro _ ⟨G, ⟨hcard, hrank⟩, rfl⟩
    exact Set.mem_singleton_iff.mpr ((cls_eq_iff _ _).2 (order_one_hundred_twenty_eight_rank_seven_binary hcard hrank))
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_twenty_eight_rank_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_twenty_eight_rank_six_le

/-- info: 'Erdos1160.g_one_hundred_twenty_eight_rank_seven_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_twenty_eight_rank_seven_le_one
