module

public import Erdos1160.RankFiveInvolutionCoordinates
public import Erdos1160.Order1024RankFiveCommonLineCount
import Erdos1160.ElementaryFrattiniActionObstruction
import Erdos1160.GroupExtensionKernelCount

/-!
# Nontrivial elementary Frattini actions in dimension five
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

private abbrev V := Fin 5 → ZMod 2
private abbrev K := RankFiveThirtyTwoLineKernel
private abbrev Q := RankFiveThirtyTwoLineQuotient
private abbrev Op := V →ₗ[ZMod 2] V
private abbrev D (φ : Q →* MulAut K) (q : Q) := rankFiveThirtyTwoDeviation (φ q)

private theorem sq (q : Q) : q ^ 2 = 1 := rankFiveMixedBinaryQuotient_square q

private theorem invol (φ : Q →* MulAut K) (q : Q) (x : K) : φ q (φ q x) = x :=
  congrArg (fun a : MulAut K => a x) (show φ q * φ q = 1 by rw [← map_mul, ← pow_two, sq, map_one])

private theorem d_twice (φ : Q →* MulAut K) (q : Q) (x : V) : D φ q (D φ q x) = 0 := by
  let T := rankFiveThirtyTwoLinearAction (φ q)
  change T (T x - x) - (T x - x) = 0
  rw [map_sub, show T (T x) = x from invol φ q (Multiplicative.ofAdd x)]
  ext i
  change (x i-T x i)-(T x i-x i)=0
  rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_comm (T x i) (x i),CharTwo.add_self_eq_zero]

private theorem d_mul (φ : Q →* MulAut K) (p q : Q) (x : V) :
    D φ (p*q) x = D φ p (D φ q x) + D φ p x + D φ q x := by
  let T (a : Q) := rankFiveThirtyTwoLinearAction (φ a)
  have ht (a : Q) (z : V) : T a z = D φ a z + z := by change _ = T a z - z + z; rw [sub_add_cancel]
  have hm : T (p*q) x = T p (T q x) := by
    change ((φ (p*q)) (Multiplicative.ofAdd x)).toAdd = _
    rw [map_mul]
    rfl
  change T (p*q) x - x = _
  rw [hm,ht q x,map_add,ht p (D φ q x),ht p x]
  abel

private theorem neg_binary (x : V) : -x = x := by ext i; exact CharTwo.neg_eq _

private theorem sub_two_values (v a b : V) (ha : a = 0 ∨ a = v) (hb : b = 0 ∨ b = v) :
    a-b = 0 ∨ a-b = v := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [neg_binary]

private theorem same_kernel (φ : Q →* MulAut K)
    (small : ∀ q x y, D φ q x ≠ 0 → D φ q y ≠ 0 → D φ q x = D φ q y)
    (p q : Q) (x y : V) (hx : D φ p x ≠ 0) (hy : D φ q y ≠ 0) (hxy : D φ p x ≠ D φ q y) :
    ∀ t, D φ p t = 0 → D φ q t = 0 := by
  have hd (a : Q) (v w : V) (hw : D φ a w ≠ 0) : D φ a v = 0 ∨ D φ a v = D φ a w := by
    by_cases h : D φ a v = 0
    · exact Or.inl h
    · exact Or.inr (small a v w h hw)
  have hm (z : V) : D φ p (D φ q z) = 0 := by
    have hc : D φ p (D φ q z) = D φ q (D φ p z) := by
      have h := (d_mul φ p q z).symm.trans ((congrArg (fun a => D φ a z) (mul_comm p q)).trans (d_mul φ q p z))
      apply add_right_cancel (b := D φ p z + D φ q z)
      calc
        _ = _ := (add_assoc _ _ _).symm
        _ = _ := h
        _ = _ := by ac_rfl
    by_contra h
    exact hxy ((small p x _ hx h).trans (hc.trans (small q _ y (hc ▸ h) hy)))
  intro t ht
  by_contra h
  have hqt := small q t y h hy
  have hprod (z : V) : D φ (p*q) z = D φ p z + D φ q z := by rw [d_mul,hm,zero_add]
  have hpt : D φ (p*q) t = D φ q y := by rw [hprod,ht,zero_add,hqt]
  have ha := hd (p*q) x t (hpt ▸ hy)
  rw [hpt] at ha
  have hz := sub_two_values (D φ q y) _ _ ha (hd q x y hy)
  rw [hprod,add_sub_cancel_right] at hz
  exact hz.elim hx hxy

private theorem normalized_pivot {P : FiniteGrp.{0}} (S : GroupExtension K P Q) (q : Q) (u v : V)
    (hu : D S.quotientActionOfCommKernel q u ≠ 0) (hv : D S.quotientActionOfCommKernel q v ≠ 0)
    (huv : D S.quotientActionOfCommKernel q u ≠ D S.quotientActionOfCommKernel q v) :
    RankFiveElementaryPivotExtension P := by
  let φ := S.quotientActionOfCommKernel
  obtain ⟨e,he⟩ := exists_rankFivePivot_coordinates (φ q) (invol φ q) u v hu hv huv
  let T := changeKernel e S
  refine ⟨T,q,?_⟩
  obtain ⟨x,hx⟩ := S.rightHom_surjective q
  have hT (z) : e (T.conjAct x z) = S.conjAct x (e z) := by
    apply S.inl_injective
    exact (T.inl_conjAct_comm (e := x) (n := z)).trans (S.inl_conjAct_comm (e := x) (n := e z)).symm
  apply MulEquiv.ext
  intro z
  apply e.injective
  have h₁ : T.conjAct x = T.quotientActionOfCommKernel q := by
    rw [T.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, show T.rightHom x = q from hx]
  have h₂ : S.conjAct x = φ q := by rw [S.conjAct_eq_quotientActionOfCommKernel_comp,MonoidHom.comp_apply,hx]
  rw [← h₁,hT,h₂]
  exact he z

/-- A nontrivial binary Frattini action in dimension five has a double transposition or a common image line. -/
theorem rankFiveElementary_pivot_or_commonLine {P : FiniteGrp.{0}} (hp : IsPGroup 2 P)
    (S : GroupExtension RankFiveThirtyTwoLineKernel P RankFiveThirtyTwoLineQuotient)
    (hΦ : S.inl.range = frattini P) (hn : S.quotientActionOfCommKernel ≠ 1) :
    RankFiveElementaryPivotExtension P ∨ RankFiveElementaryCommonLineExtension P := by
  classical
  let φ := S.quotientActionOfCommKernel
  by_cases small : ∀ q x y, D φ q x ≠ 0 → D φ q y ≠ 0 → D φ q x = D φ q y
  swap
  · push Not at small
    obtain ⟨q,x,y,hx,hy,hxy⟩ := small
    exact Or.inl (normalized_pivot S q x y hx hy hxy)
  have hex : ∃ p x, D φ p x ≠ 0 := by
    by_contra! hall
    apply hn
    apply MonoidHom.ext
    intro q
    apply MulEquiv.ext
    intro z
    apply Multiplicative.toAdd.injective
    exact sub_eq_zero.mp (hall q z.toAdd)
  obtain ⟨p,x,hx⟩ := hex
  by_cases line : ∀ q z, D φ q z = 0 ∨ D φ q z = D φ p x
  · right
    refine ⟨hp,S,hΦ,hn,D φ p x,hx,fun q => ⟨?_,?_⟩⟩
    · rintro _ ⟨z,rfl⟩
      rcases line q z with hh | hh
      · rw [hh]; exact Submodule.zero_mem _
      · rw [hh]; exact Submodule.subset_span (Set.mem_singleton _)
    · by_cases h : ∃ z, D φ q z = D φ p x
      · obtain ⟨z,hz⟩ := h
        rw [← hz]; exact d_twice φ q z
      · exact (line q (D φ p x)).resolve_right (fun hh => h ⟨_,hh⟩)
  · push Not at line
    obtain ⟨q,y,hy,hyx⟩ := line
    let W := (φ p).toMonoidHom.eqLocus (MonoidHom.id K)
    have hf (a : Q) (z : K) : φ a z = z ↔ D φ a z.toAdd = 0 := by
      change _ ↔ (φ a z).toAdd - z.toAdd = 0
      rw [sub_eq_zero,Multiplicative.toAdd.injective.eq_iff]
    have hW (z : K) : z ∈ W ↔ D φ p z.toAdd = 0 := hf p z
    have eqf (g : P) : S.conjAct g = φ (S.rightHom g) := by
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp]; rfl
    have hfixed (g : P) : S.conjAct g = 1 ∨ ∀ z : K, z ∈ W ↔ S.conjAct g z = z := by
      by_cases hg : S.conjAct g = 1
      · exact Or.inl hg
      right
      let t := S.rightHom g
      have hmv : ∃ v, D φ t v ≠ 0 := by
        by_contra! hall
        apply hg
        rw [eqf]
        apply MulEquiv.ext
        intro z
        apply Multiplicative.toAdd.injective
        exact sub_eq_zero.mp (hall z.toAdd)
      obtain ⟨v,hv⟩ := hmv
      intro z
      rw [hW,eqf]
      rw [hf]
      show D φ p z.toAdd = 0 ↔ D φ t z.toAdd = 0
      by_cases h : D φ p x = D φ t v
      · exact (Iff.intro (same_kernel φ small p q x y hx hy hyx.symm _)
            (same_kernel φ small q p y x hy hx hyx _)).trans
            ⟨same_kernel φ small q t y v hy hv (h ▸ hyx) _,
             same_kernel φ small t q v y hv hy (h ▸ hyx.symm) _⟩
      · exact ⟨same_kernel φ small p t x v hx hv h _,same_kernel φ small t p v x hv hx (Ne.symm h) _⟩
    obtain ⟨g,hg⟩ := S.rightHom_surjective p
    have hne : S.conjAct g ≠ 1 := by
      intro h
      apply hx
      change ((φ p) (Multiplicative.ofAdd x)).toAdd - x = 0
      rw [← hg,← eqf,h,MulAut.one_apply]
      exact sub_self _
    have hm := common_fixed_subgroup_eq_top_of_frattini_extension S W hp hΦ sq sq hfixed ⟨g,hne⟩
    have hv := (hW (Multiplicative.ofAdd x)).mp (hm ▸ Subgroup.mem_top _)
    exact (hx hv).elim

end Erdos1160

/-- info: 'Erdos1160.rankFiveElementary_pivot_or_commonLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rankFiveElementary_pivot_or_commonLine
