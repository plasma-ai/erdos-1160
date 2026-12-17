module

public import Erdos1160.RankFivePivotProfiles
public import Erdos1160.Order3072RankFiveElementaryPivotResidual
import Erdos1160.BinaryActionFour
import Erdos1160.BinaryCoordinates
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.RankSevenFrattiniAction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Elementary rank-five extensions whose action contains a double transposition
-/

@[expose] public section

open GroupExtension Finset Subgroup

namespace Erdos1160

private abbrev Binary (d : ℕ) := Multiplicative (Fin d → ZMod 2)
private abbrev N := RankFivePivotKernel
private abbrev G := MulAut N

private instance : Finite G := Finite.of_injective (fun f : G => (f : N → N)) DFunLike.coe_injective
private instance (k : ℕ) : Finite (RankFivePivotProfile k) := inferInstanceAs (Finite (Subtype _))

private def vec {d : ℕ} (i : Fin d) : Binary d := Multiplicative.ofAdd (Pi.single i 1)
private def pad (r : ℕ) (i : Fin 5) : Binary r :=
  if h : i.val < r then vec ⟨i.val,h⟩ else 1

private theorem card_binary (d : ℕ) : Nat.card (Binary d) = 2 ^ d := by
  change Nat.card (Fin d → ZMod 2) = _
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]

private theorem nonzero_move {d : ℕ} (x y : Fin d → ZMod 2) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2), e x = y := by
  let u := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ x hx
  let v := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ y hy
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq (u.symm.trans v)
  refine ⟨e, ?_⟩
  have h := he (u 1)
  change (v (u.symm (u 1))).val = e (u 1).val at h
  rw [u.symm_apply_apply] at h
  simpa [u,v] using h.symm

private theorem basis (k : ℕ) (H : RankFivePivotProfile k) :
    ∃ e : H.val ≃* Binary (k+1), e ⟨rankFivePivotAut,H.property.1⟩ = vec 0 := by
  have hsq (x : H.val) : x ^ 2 = 1 := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro u
    exact (H.property.2.2 x).2 u
  obtain ⟨d,⟨e⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hsq
  have hd : d = k+1 := by
    apply (Nat.pow_right_injective (by decide : 2 ≤ 2))
    exact (card_binary d).symm.trans ((Nat.card_congr e.toEquiv).symm.trans H.property.2.1)
  subst d
  let p : H.val := ⟨rankFivePivotAut,H.property.1⟩
  have hx : (e p).toAdd ≠ 0 := by
    intro h
    have hp : p = 1 := e.injective (show e p = e 1 by rw [map_one]; exact h)
    have he := congrArg (fun f : H.val => f.val (Multiplicative.ofAdd ((1,0),(0,0),0))) hp
    change rankFivePivot (Multiplicative.ofAdd ((1,0),(0,0),0)) = Multiplicative.ofAdd ((1,0),(0,0),0) at he
    exact absurd he (by decide +kernel)
  have hy : (Pi.single 0 (1 : ZMod 2) : Fin (k+1) → ZMod 2) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  obtain ⟨L,hL⟩ := nonzero_move (e p).toAdd _ hx hy
  exact ⟨e.trans L.toAddEquiv.toMultiplicative, hL⟩

private abbrev Profiles := (j : Fin 5) × RankFivePivotProfile j.val
private noncomputable def markings (i : Profiles) (j : Fin 5) : G :=
  (((basis i.1.val i.2).choose.symm (pad (i.1.val+1) j)) : G)

private theorem markings_zero (i : Profiles) (x : N) : markings i 0 x = rankFivePivot x := by
  have h : pad (i.1.val + 1) 0 = vec 0 := by simp [pad]
  have he := (basis i.1.val i.2).choose_spec
  have hp := (basis i.1.val i.2).choose.symm_apply_apply ⟨rankFivePivotAut,i.2.property.1⟩
  have hh := (congrArg (basis i.1.val i.2).choose.symm (h.trans he.symm)).trans hp
  exact congrArg (fun f : i.2.val => f.val x) hh

/-- The extension admits kernel coordinates in which some quotient element acts as the pivot. -/
def RankFiveElementaryPivotExtension (P : FiniteGrp.{0}) : Prop :=
  ∃ S : GroupExtension RankFivePivotKernel P (Multiplicative (Fin 5 → ZMod 2)),
    rankFivePivotAut ∈ S.quotientActionOfCommKernel.range

private theorem pivot_cover {P : FiniteGrp.{0}} (h : RankFiveElementaryPivotExtension P) :
    ∃ i : Profiles, RankFiveElementaryPivotChart (markings i) P := by
  obtain ⟨S,hp⟩ := h
  let φ := S.quotientActionOfCommKernel
  have hsq (a : φ.range) : a ^ 2 = 1 := by
    obtain ⟨x,rfl⟩ := φ.rangeRestrict_surjective a
    rw [← map_pow, rankFiveMixedBinaryQuotient_square, map_one]
  obtain ⟨r,⟨u⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hsq
  have hr := (exists_binary_action_coordinates φ u).choose
  have hc : Nat.card φ.range = 2 ^ r := (Nat.card_congr u.toEquiv).trans (card_binary r)
  have hcomm (f : φ.range) : (∀ x, f.val (rankFivePivot x) = rankFivePivot (f.val x)) ∧
      ∀ x, f.val (f.val x) = x := by
    obtain ⟨q,hq⟩ := f.property
    obtain ⟨p,hp'⟩ := hp
    have he : f.val * rankFivePivotAut = rankFivePivotAut * f.val := by
      change φ p = rankFivePivotAut at hp'
      rw [← hp', ← hq, ← map_mul, mul_comm, map_mul]
    exact ⟨fun x => congrArg (fun a : G => a x) he,
      fun x => congrArg (fun a : φ.range => a.val x) (hsq f)⟩
  cases r with
  | zero =>
    have hu : Subsingleton φ.range := (Nat.card_eq_one_iff_unique.mp (by simpa using hc)).1
    have he := congrArg (fun a : φ.range => a.val (Multiplicative.ofAdd ((1,0),(0,0),0)))
      (hu.elim (⟨rankFivePivotAut,hp⟩ : φ.range) 1)
    change rankFivePivot (Multiplicative.ofAdd ((1,0),(0,0),0)) = Multiplicative.ofAdd ((1,0),(0,0),0) at he
    exact absurd he (by decide +kernel)
  | succ k =>
    let i : Profiles := ⟨⟨k,by omega⟩,φ.range,hp,hc,hcomm⟩
    let v := (basis k i.2).choose
    obtain ⟨hkr,e,he⟩ := exists_binary_action_coordinates φ v
    have hpad (j : Fin 5) : v (φ.rangeRestrict (e (vec j))) = pad (k+1) j := by
      apply Multiplicative.toAdd.injective
      funext a
      unfold vec
      rw [he]
      unfold pad
      split
      · simp [vec, Pi.single_apply, Fin.ext_iff]
      · change (Pi.single j (1 : ZMod 2) : Fin 5 → ZMod 2) (Fin.castLE hkr a) = 0
        apply Pi.single_eq_of_ne
        intro ha
        have hval := congrArg Fin.val ha
        change a.val = j.val at hval
        omega
    choose x hx using fun j : Fin 5 => S.rightHom_surjective (e (vec j))
    let T := remarkExtensionQuotient S e.symm
    refine ⟨i,T,x,elementaryExtensionWord_bijective_of_binary_lifts T x (fun j => ?_), fun j => ?_⟩
    · change e.symm (S.rightHom (x j)) = _
      rw [hx, e.symm_apply_apply]
      rfl
    · have hact : T.conjAct (x j) = S.conjAct (x j) := by
        apply MulEquiv.ext
        intro z
        apply S.inl_injective
        exact (T.inl_conjAct_comm (e := x j) (n := z)).trans
          (S.inl_conjAct_comm (e := x j) (n := z)).symm
      rw [hact, S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx]
      exact congrArg Subtype.val ((v.symm_apply_apply _).symm.trans (congrArg v.symm (hpad j)))

/-- The full pivot branch costs at most 19,681 actual 35-bit action charts. -/
theorem gWith_rankFiveElementaryPivotExtension_le (n : ℕ) :
    gWith RankFiveElementaryPivotExtension n ≤ 676234010820608 := by
  let _ := Fintype.ofFinite Profiles
  have hc := Higman.gWith_le_sum_of_order_cover (fun i : Profiles => RankFiveElementaryPivotChart (markings i))
    (P := RankFiveElementaryPivotExtension) (n := n) (fun _ _ h => pivot_cover h)
  calc
    _ ≤ _ := hc
    _ ≤ ∑ _i : Profiles, 2 ^ 35 := sum_le_sum fun i _ => gWith_rankFiveElementaryPivotChart_le _ (markings_zero i) n
    _ = Nat.card Profiles * 2 ^ 35 := by simp [Nat.card_eq_fintype_card]
    _ ≤ 19681 * 2 ^ 35 := Nat.mul_le_mul_right _ card_rankFivePivotProfiles_le
    _ ≤ _ := by decide

/-- The abelian residual after removing all extensions with a double-transposition action. -/
def Order1024AfterRankFivePivot (P : FiniteGrp.{0}) : Prop :=
  Order1024AbelianRankFiveResidual P ∧ ¬ RankFiveElementaryPivotExtension P

theorem order1024_rankFive_abelian_le_after_pivot :
    gWith Order1024AbelianRankFiveResidual 1024 ≤
      gWith Order1024AfterRankFivePivot 1024 + 676234010820608 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![Order1024AfterRankFivePivot, RankFiveElementaryPivotExtension]
  have hc := Higman.gWith_le_sum_of_order_cover F (P := Order1024AbelianRankFiveResidual) (n := 1024) (by
    intro P _ hp
    by_cases h : RankFiveElementaryPivotExtension P
    · exact ⟨1,h⟩
    · exact ⟨0,hp,h⟩)
  simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  exact hc.trans (Nat.add_le_add_left (gWith_rankFiveElementaryPivotExtension_le 1024) _)

theorem order3072_le_two_pow67_of_after_rankFive_pivot
    (h : 20 * gWith (Order1024UncountedRank 4) 1024 +
      36 * gWith Order1024AfterRankFivePivot 1024 ≤ 6020330991803125448) : g 3072 ≤ 2 ^ 67 := by
  apply order3072_le_two_pow67_of_rankFive_abelian_residual
  have hc := order1024_rankFive_abelian_le_after_pivot
  omega

end Erdos1160

/-- info: 'Erdos1160.gWith_rankFiveElementaryPivotExtension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rankFiveElementaryPivotExtension_le
/-- info: 'Erdos1160.order3072_le_two_pow67_of_after_rankFive_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order3072_le_two_pow67_of_after_rankFive_pivot
