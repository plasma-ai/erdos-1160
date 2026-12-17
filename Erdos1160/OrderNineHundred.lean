module

public import Erdos1160.NormalPrime
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderFourHundredFiftyActions
import Erdos1160.OrderNineHundredSylow
import Erdos1160.OrderOneHundredEighty
import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.OrderThirtySix
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import Erdos1160.PrimeSquareAutRankReduction
import Erdos1160.QuinaryGLTwoCubeOne
import Erdos1160.QuinarySylowTwoWreath
import all Erdos1160.OrderTwicePrimeSquare

/-!
# Groups of order nine hundred

The normal order-five extensions are counted by restriction to a Sylow five
subgroup of the quotient. For the normal order-twenty-five family, count
actions on a split complement by their binary and ternary restrictions.
-/

@[expose] public section

open scoped Matrix MatrixGroups

namespace Erdos1160

private theorem card_cubic_mulAut_twenty_five_le (N : FiniteGrp.{0}) (hN : Nat.card N = 25) :
    Nat.card {α : MulAut N // α ^ 3 = 1} ≤ 21 := by
  rcases order_prime_square_models Nat.prime_five N hN with h | h
  · obtain ⟨e⟩ := h
    let : IsCyclic N := e.isCyclic.mpr inferInstance
    let : Finite (MulAut N) := Finite.of_injective
      (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
    have haut : Nat.card (MulAut N) = 20 := by rw [IsCyclic.card_mulAut, hN]; decide
    have hfix (a : {α : MulAut N // α ^ 3 = 1}) : (a : MulAut N) = 1 := by
      have h3 := orderOf_dvd_iff_pow_eq_one.mpr a.property
      have h20 := haut ▸ orderOf_dvd_natCard (a : MulAut N)
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide) h3 h20)
    let : Subsingleton {α : MulAut N // α ^ 3 = 1} := ⟨fun a b =>
      Subtype.ext ((hfix a).trans (hfix b).symm)⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr inferInstance).trans (by decide)
  · obtain ⟨e⟩ := h
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let c := (LinearEquiv.finTwoArrow (ZMod 5) (ZMod 5)).symm.toAddEquiv.toMultiplicative
    let f : MulAut N ≃* GL (Fin 2) (ZMod 5) :=
      ((MulAut.congr e).trans (MulAut.congr c)).trans (primeCoordinateMulAutEquivGL 5 2)
    refine (Nat.card_congr (f.toEquiv.subtypeEquiv fun x => ?_)).le.trans card_cube_one_quinary_gl_two_le
    change x ^ 3 = 1 ↔ f x ^ 3 = 1
    rw [← map_pow, ← map_one (f := f), f.injective.eq_iff]

private theorem card_sylow_two_twenty_five_sq_eq_one_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 25) [Fact (Nat.Prime 2)] (S : Sylow 2 (MulAut N)) :
    Nat.card {x : S // x ^ 2 = 1} ≤ 8 := by
  classical
  rcases order_prime_square_models Nat.prime_five N hN with h | h
  · obtain ⟨e⟩ := h
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let : IsCyclic N := e.isCyclic.mpr inferInstance
    let : IsCyclic (MulAut N) := isCyclic_mulAut_of_cyclic_prime_square (p := 5) (by decide) hN
    let : IsCyclic S := isCyclic_of_injective S.toSubgroup.subtype S.toSubgroup.subtype_injective
    let : Finite (MulAut N) := Finite.of_injective
      (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
    let : Fintype S := Fintype.ofFinite S
    have hSq : Nat.card {x : S // x ^ 2 = 1} ≤ 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact IsCyclic.card_pow_eq_one_le (by decide)
    exact hSq.trans (by decide)
  · obtain ⟨e⟩ := h
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let c := (LinearEquiv.finTwoArrow (ZMod 5) (ZMod 5)).symm.toAddEquiv.toMultiplicative
    let f : MulAut N ≃* GL (Fin 2) (ZMod 5) :=
      ((MulAut.congr e).trans (MulAut.congr c)).trans (primeCoordinateMulAutEquivGL 5 2)
    let T : Sylow 2 (GL (Fin 2) (ZMod 5)) := S.mapSurjective (f := f.toMonoidHom) f.surjective
    let eST : S ≃* T := S.toSubgroup.equivMapOfInjective f.toMonoidHom f.injective
    exact (card_square_eq_one_congr eST).le.trans (card_sylow_two_quinary_plane_sq_eq_one_le T)

private theorem card_hom_from_order_four_le
    {P S : Type} [Group P] [Finite P] [Group S] [Finite S]
    (hP : Nat.card P = 4) (hS : Nat.card S ≤ 32)
    (hSq : Nat.card {x : S // x ^ 2 = 1} ≤ 8) :
    Nat.card (P →* S) ≤ 64 := by
  let : Finite (P →* S) := Finite.of_injective
    (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  rcases order_prime_square_models Nat.prime_two (FiniteGrp.of P) hP with h | h
  · obtain ⟨e⟩ := h
    let : IsCyclic P := e.isCyclic.mpr inferInstance
    obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := P)
    have hcode : Function.Injective (fun f : P →* S => f z) := by
      intro f g he
      apply MonoidHom.ext
      intro x
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hz x)
      change f z = g z at he
      rw [map_zpow, map_zpow, he]
    exact ((Nat.card_le_card_of_injective _ hcode).trans hS).trans (by decide)
  · obtain ⟨e⟩ := h
    let e' : P ≃* Multiplicative (ZMod 2 × ZMod 2) := e
    have hpow (x : P) : x ^ 2 = 1 := by
      apply e'.injective
      rw [map_pow, map_one]
      let y : Multiplicative (ZMod 2 × ZMod 2) := e' x
      change y ^ 2 = 1
      have h : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y ^ 2 = 1 := by decide +kernel
      exact h _
    obtain ⟨V, hV, hgen⟩ := Group.rank_spec P
    let code (φ : P →* S) (v : V) : {x : S // x ^ 2 = 1} :=
      ⟨φ v, by rw [← map_pow, hpow, map_one]⟩
    have hcode : Function.Injective code := by
      intro f g he
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro x hx
      exact congrArg Subtype.val (congrFun he ⟨x, hx⟩)
    have hVcard : Nat.card V = Group.rank P := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hV]
    calc
      _ ≤ Nat.card (V → {x : S // x ^ 2 = 1}) := Nat.card_le_card_of_injective code hcode
      _ = Nat.card {x : S // x ^ 2 = 1} ^ Group.rank P := by rw [Nat.card_fun, hVcard]
      _ ≤ 8 ^ Group.rank P := Nat.pow_le_pow_left hSq _
      _ ≤ 64 := Nat.pow_le_pow_right (by decide) (rank_le_two_of_card_prime_sq Nat.prime_two hP)

private theorem card_actions_of_order_nine_on_twenty_five_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 25)
    (R : Type) [Group R] [Finite R] (hR : Nat.card R = 9) :
    Nat.card (R →* MulAut N) ≤ 21 ^ 2 := by
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (R →* MulAut N) := Finite.of_injective
    (fun f : R →* MulAut N => (f : R → MulAut N)) DFunLike.coe_injective
  obtain ⟨V, hV, hgen⟩ := Group.rank_spec R
  have hAut : Nat.card (MulAut N) ∣ 480 := card_mulAut_prime_square_dvd Nat.prime_five hN
  have hcube (φ : R →* MulAut N) (x : R) : φ x ^ 3 = 1 := by
    have h9 : orderOf (φ x) ∣ 9 := (orderOf_map_dvd φ x).trans (hR ▸ orderOf_dvd_natCard x)
    have h480 : orderOf (φ x) ∣ 480 := (orderOf_dvd_natCard (φ x)).trans hAut
    exact orderOf_dvd_iff_pow_eq_one.mp (show orderOf (φ x) ∣ 3 from Nat.dvd_gcd h9 h480)
  let code (φ : R →* MulAut N) (v : V) : {a : MulAut N // a ^ 3 = 1} :=
    ⟨φ v, hcube φ v⟩
  have hcode : Function.Injective code := by
    intro φ ψ h
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro x hx
    exact congrArg Subtype.val (congrFun h ⟨x, hx⟩)
  have hVcard : Nat.card V = Group.rank R := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hV]
  calc
    _ ≤ Nat.card (V → {a : MulAut N // a ^ 3 = 1}) := Nat.card_le_card_of_injective code hcode
    _ = Nat.card {a : MulAut N // a ^ 3 = 1} ^ Group.rank R := by rw [Nat.card_fun, hVcard]
    _ ≤ 21 ^ Group.rank R := Nat.pow_le_pow_left (card_cubic_mulAut_twenty_five_le N hN) _
    _ ≤ 21 ^ 2 := Nat.pow_le_pow_right (by decide) (rank_le_two_of_card_prime_sq Nat.prime_three hR)

private theorem order900_split_action_le (N Q : FiniteGrp.{0})
    (hN : Nat.card N = 25) (hQ : Nat.card Q = 36) :
    gWith (HasSplitPresentation N Q) 900 ≤ 28224 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  have hP : Nat.card P = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 9) hQ (by decide)).1
  have hR : Nat.card R = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 2) (k := 4) hQ (by decide)).1
  let K := Subgroup.closure ((P : Set Q) ∪ (R : Set Q))
  have hPK : (P : Subgroup Q) ≤ K := fun _ hx => Subgroup.subset_closure (Or.inl hx)
  have hRK : (R : Subgroup Q) ≤ K := fun _ hx => Subgroup.subset_closure (Or.inr hx)
  have h4 : 4 ∣ Nat.card K := hP ▸ Subgroup.card_dvd_of_le hPK
  have h9 : 9 ∣ Nat.card K := hR ▸ Subgroup.card_dvd_of_le hRK
  have h36 : 36 ∣ Nat.card K := Nat.lcm_dvd h4 h9
  have hgen : K = ⊤ := K.eq_top_of_card_eq
    (Nat.dvd_antisymm K.card_subgroup_dvd_card (hQ ▸ h36))
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N) := default
  have hS := card_sylow_two_mulAut_twenty_five_le hN S
  have hPS : Nat.card (P →* S) ≤ 64 :=
    card_hom_from_order_four_le hP hS (card_sylow_two_twenty_five_sq_eq_one_le N hN S)
  calc
    _ ≤ Nat.card (P →* S) * Nat.card (R →* MulAut N) :=
      gWith_split_le_of_sylow_restricted_action_hom_count N Q 900 P R hgen P.isPGroup' S
    _ ≤ 64 * 21 ^ 2 := Nat.mul_le_mul hPS (card_actions_of_order_nine_on_twenty_five_le N hN R hR)
    _ = 28224 := by decide

/-- At most 2,842,500 isomorphism classes have order 900. -/
theorem g_nine_hundred_le : g 900 ≤ 2842500 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A := classesWith (HasNormalPrime 5) 900
  let B := classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) 900
  let C (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 25 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 36 ∧ True ∧ HasSplitPresentation N Q G
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 900} ⊆ A ∪ B := by
    rintro x ⟨G, hG, rfl⟩
    rcases order900_normal_five_or_twenty_five hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 100 * g 180 := by
    apply normal_prime_le_of_fixed_quotient_bound 5 180 100
    intro Q hQ
    let P : Sylow 3 Q := default
    have hP : Nat.card P = 9 ∧ P.index = 20 :=
      sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 20) hQ (by decide)
    have hAction : Nat.card (Q →* MulAut (CyclicPrime 5)) ≤ 20 :=
      (card_actions_on_prime_le_index_of_coprime 5 (P : Subgroup Q)
        (by rw [hP.1]; decide)).trans_eq hP.2
    have h := prime_kernel_extensions_le_of_sylow_restriction 5 36 1 20 Q hQ (by decide) hAction
    rw [hQ] at h
    exact h
  have hBC : B ⊆ classesWith C 900 := by
    rintro _ ⟨G, ⟨hG, N, hnormal, hN⟩, rfl⟩
    let : N.Normal := hnormal
    have hindex : N.index = 36 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hindex]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    exact ⟨G, ⟨hG, FiniteGrp.of N, hN, FiniteGrp.of Q,
      hQ.symm.index_eq_card.symm.trans hindex, trivial,
      ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩⟩, rfl⟩
  have hB : B.ncard ≤ 2 * (g 36 * 28224) := by
    have h := gWith_split_le_of_kernel_and_complement_bounds 25 36 900 28224
      (fun _ => True) (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => order900_split_action_le N Q hN hQ)
    rw [show g 25 = 2 from g_prime_sq Nat.prime_five] at h
    exact (Set.ncard_le_ncard hBC (classesWith_finite _ _)).trans h
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 100 * g 180 + 2 * (g 36 * 28224) := Nat.add_le_add hA hB
    _ ≤ 2842500 := Nat.add_le_add (Nat.mul_le_mul_left 100 g_one_hundred_eighty_le)
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right 28224 g_thirty_six_le_fifty))

end Erdos1160

/-- info: 'Erdos1160.g_nine_hundred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_nine_hundred_le
