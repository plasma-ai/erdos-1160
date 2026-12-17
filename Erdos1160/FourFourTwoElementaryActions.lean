module

public import Erdos1160.FrattiniElementaryFourQuotientAction
public import Erdos1160.RankFiveAbelianNormPairCount
import Erdos1160.RankFiveMixedSixteenInversionCount

/-!
# The two elementary coordinate actions on a C4 by C4 by C2 Frattini kernel
-/

@[expose] public section

open Subgroup GroupExtension

namespace Erdos1160

abbrev FourFourTwoKernel := Multiplicative (ZMod 4 × ZMod 4 × ZMod 2)
abbrev FourFourTwoActionParameters := Multiplicative (Fin 6 → ZMod 2)

private abbrev F := ZMod 2
private abbrev A := ZMod 4 × ZMod 4 × F
local notation "K" => FourFourTwoKernel
local notation "W" => FourFourTwoActionParameters
private instance : Fintype K := inferInstanceAs (Fintype A)
private instance : DecidableEq K := inferInstanceAs (DecidableEq A)
private instance : Fintype W := inferInstanceAs (Fintype (Fin 6 → F))
private instance : DecidableEq W := inferInstanceAs (DecidableEq (Fin 6 → F))

def fourFourTwoLow := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
def fourFourTwoHigh : ZMod 2 →+ ZMod 4 where
  toFun c := 2 * (c.val : ZMod 4)
  map_zero' := rfl
  map_add' := by decide +kernel
private theorem lo_hi : ∀ a : F, fourFourTwoLow (fourFourTwoHigh a) = 0 := by decide +kernel

/-- The last two parameter bits move the order-two generator in the first mode
and read the order-four generators in the second mode. -/
def fourFourTwoMap (b : Bool) (s : FourFourTwoActionParameters) (z : FourFourTwoKernel) : FourFourTwoKernel :=
  let w := s.toAdd
  let x := z.toAdd
  let u := fourFourTwoLow x.1
  let v := fourFourTwoLow x.2.1
  let t := x.2.2
  Multiplicative.ofAdd (x.1 + fourFourTwoHigh (w 0 * u + w 2 * v + if b then w 4 * t else 0),
    x.2.1 + fourFourTwoHigh (w 1 * u + w 3 * v + if b then w 5 * t else 0),
    t + if b then 0 else w 4 * u + w 5 * v)

theorem fourFourTwoMap_mul (b : Bool) (s : W) (x y : K) :
    fourFourTwoMap b s (x*y) = fourFourTwoMap b s x * fourFourTwoMap b s y := by
  cases b <;> apply Multiplicative.toAdd.injective <;> apply Prod.ext
  all_goals try apply Prod.ext
  all_goals simp [fourFourTwoMap,toAdd_mul,mul_add]
  all_goals abel

theorem fourFourTwoMap_comp (b : Bool) (s t : W) (z : K) :
    fourFourTwoMap b (s*t) z = fourFourTwoMap b s (fourFourTwoMap b t z) := by
  cases b <;> apply Multiplicative.toAdd.injective <;> apply Prod.ext
  all_goals try apply Prod.ext
  all_goals simp [fourFourTwoMap,toAdd_mul,lo_hi,add_mul]
  all_goals abel

theorem fourFourTwoMap_one (b : Bool) (z : K) : fourFourTwoMap b 1 z = z := by
  obtain ⟨x,y,w⟩ := z
  cases b <;> simp [fourFourTwoMap] <;> rfl

theorem fourFourTwoParameter_square (s : W) : s*s = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  exact CharTwo.add_self_eq_zero _

/-- Each parameter space embeds as an elementary abelian group of kernel automorphisms. -/
def fourFourTwoAction (b : Bool) : FourFourTwoActionParameters →* MulAut FourFourTwoKernel where
  toFun s :=
    { toFun := fourFourTwoMap b s
      invFun := fourFourTwoMap b s
      left_inv x := by rw [← fourFourTwoMap_comp,fourFourTwoParameter_square,fourFourTwoMap_one]
      right_inv x := by rw [← fourFourTwoMap_comp,fourFourTwoParameter_square,fourFourTwoMap_one]
      map_mul' := fourFourTwoMap_mul b s }
  map_one' := MulEquiv.ext (fourFourTwoMap_one b)
  map_mul' _ _ := MulEquiv.ext (fourFourTwoMap_comp b _ _)

private def e₁ : K := Multiplicative.ofAdd (1,0,0)
private def e₂ : K := Multiplicative.ofAdd (0,1,0)
private def e₃ : K := Multiplicative.ofAdd (0,0,1)
private def parity : K →* Multiplicative (F × F) :=
  ((fourFourTwoLow.comp (AddMonoidHom.fst _ _)).prod
    (fourFourTwoLow.comp ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)))).toMultiplicative

private def eval (a b c z : K) : K := a ^ z.toAdd.1.val * b ^ z.toAdd.2.1.val * c ^ z.toAdd.2.2.val
private theorem expand : ∀ z : K, eval e₁ e₂ e₃ z = z := by decide +kernel
private theorem read_aut (f : MulAut K) (z : K) : eval (f e₁) (f e₂) (f e₃) z = f z := by
  conv_rhs => rw [← expand z]
  simp [eval]

private theorem aut_ext (f g : MulAut K) (a : f e₁ = g e₁) (b : f e₂ = g e₂) (c : f e₃ = g e₃) : f = g := by
  apply MulEquiv.ext
  intro z
  rw [← read_aut f z,← read_aut g z,a,b,c]

private theorem read_injective : ∀ (mode : Bool) (s t : W),
    fourFourTwoMap mode s e₁ = fourFourTwoMap mode t e₁ →
    fourFourTwoMap mode s e₂ = fourFourTwoMap mode t e₂ →
    fourFourTwoMap mode s e₃ = fourFourTwoMap mode t e₃ → s = t := by decide +kernel

theorem fourFourTwoAction_injective (b : Bool) : Function.Injective (fourFourTwoAction b) :=
  fun x y h => read_injective b x y
    (congrArg (fun f : MulAut K => f e₁) h)
    (congrArg (fun f : MulAut K => f e₂) h)
    (congrArg (fun f : MulAut K => f e₃) h)

private theorem coordinate_cover : ∀ a b c : K,
    parity a = parity e₁ → parity b = parity e₂ → parity c = 1 →
    eval a b c a = e₁ → eval a b c b = e₂ → eval a b c c = e₃ →
    ∃ m : Bool, ∃ w : W, fourFourTwoMap m w e₁ = a ∧ fourFourTwoMap m w e₂ = b ∧ fourFourTwoMap m w e₃ = c := by
  decide +kernel

private theorem distinct_modes : ∀ s t : W,
    (s.toAdd 4 ≠ 0 ∨ s.toAdd 5 ≠ 0) → (t.toAdd 4 ≠ 0 ∨ t.toAdd 5 ≠ 0) →
    ¬ ((∀ z : K, fourFourTwoMap true s (fourFourTwoMap false t z) = fourFourTwoMap false t (fourFourTwoMap true s z))) := by
  decide +kernel

private theorem same_mode_if_zero (m : Bool) (s : W) (h : s.toAdd 4 = 0 ∧ s.toAdd 5 = 0) :
    fourFourTwoAction m s = fourFourTwoAction (!m) s := by
  apply MulEquiv.ext
  intro x
  cases m <;> simp [fourFourTwoAction,fourFourTwoMap,h.1,h.2]

/-- The entire action of a binary quotient is contained in one of the two six-dimensional groups. -/
theorem exists_fourFourTwoAction_range {P : Type} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension FourFourTwoKernel P (Multiplicative (Fin 5 → ZMod 2)))
    (hΦ : S.inl.range = frattini P) :
    ∃ b : Bool, S.quotientActionOfCommKernel.range ≤ (fourFourTwoAction b).range := by
  classical
  let φ := S.quotientActionOfCommKernel
  have hstable (g : P) (z : K) (hz : parity z = 1) : parity (S.conjAct g z) = 1 := by
    have h : ∀ z : K, parity z = 1 ↔ z ^ 2 = 1 := by decide +kernel
    exact (h _).mpr (by rw [← map_pow,(h z).mp hz,map_one])
  have hfix (q) (z : K) : parity (φ q z) = parity z := by
    obtain ⟨g,rfl⟩ := S.rightHom_surjective q
    have h := frattini_extension_fixes_elementary_four_quotient S hp hΦ parity
      (by decide +kernel) (show Nat.card (Multiplicative (F × F)) = 4 by change Nat.card (F × F) = 4; simp [F]) (by decide +kernel) hstable g z
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp] at h
    exact h
  have hc (q) : ∃ b, φ q ∈ (fourFourTwoAction b).range := by
    have fourFourTwoHigh (z : K) : φ q (φ q z) = z := congrArg (fun a : MulAut K => a z)
      (show φ q * φ q = 1 by rw [← map_mul, ← pow_two, rankFiveInversionBinaryQuotient_square, map_one])
    have h3 : parity (φ q e₃) = 1 := hfix q e₃
    obtain ⟨m,w,h₁,h₂,h₃⟩ := coordinate_cover _ _ _ (hfix q e₁) (hfix q e₂) h3
      ((read_aut _ _).trans (fourFourTwoHigh e₁)) ((read_aut _ _).trans (fourFourTwoHigh e₂)) ((read_aut _ _).trans (fourFourTwoHigh e₃))
    exact ⟨m,w,aut_ext _ _ h₁ h₂ h₃⟩
  by_cases h : φ.range ≤ (fourFourTwoAction false).range
  · exact ⟨false,h⟩
  · refine ⟨true,?_⟩
    obtain ⟨u,⟨p,rfl⟩,hu⟩ := IsConcreteLE.not_le_iff_exists.mp h
    obtain ⟨m,s,hs⟩ := hc p
    cases m
    · exact (hu ⟨s,hs⟩).elim
    have hs' : s.toAdd 4 ≠ 0 ∨ s.toAdd 5 ≠ 0 := by
      by_contra! hn
      exact hu ⟨s,(same_mode_if_zero true s hn).symm.trans hs⟩
    rintro _ ⟨q,rfl⟩
    obtain ⟨m,t,ht⟩ := hc q
    cases m
    · by_cases hn : t.toAdd 4 = 0 ∧ t.toAdd 5 = 0
      · exact ⟨t,(same_mode_if_zero false t hn).symm.trans ht⟩
      · push Not at hn
        exfalso
        apply distinct_modes s t hs' (by by_cases h : t.toAdd 4 = 0; exact Or.inr (hn h); exact Or.inl h)
        intro z
        have he : (fourFourTwoAction true s) * (fourFourTwoAction false t) =
            (fourFourTwoAction false t) * (fourFourTwoAction true s) := by
          rw [hs,ht,← map_mul,mul_comm,map_mul]
        exact congrArg (fun a : MulAut K => a z) he
    · exact ⟨t,ht⟩

end Erdos1160

/-- info: 'Erdos1160.exists_fourFourTwoAction_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_fourFourTwoAction_range
