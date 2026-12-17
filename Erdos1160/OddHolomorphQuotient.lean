module

public import Erdos1160.Definitions
public import Mathlib.GroupTheory.SemidirectProduct
import Erdos1160.OddParts
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Canonical quotients admitting a faithful action in an odd holomorph -/

@[expose] public section

namespace Erdos1160

/-- The holomorph of a finite group contains all faithful split extensions with that translation subgroup. -/
abbrev groupHolomorph (V : Type*) [Group V] := V ⋊[MonoidHom.id (MulAut V)] MulAut V

def EmbedsInGroupHolomorph (V D : FiniteGrp.{0}) : Prop :=
  ∃ f : D →* groupHolomorph V, Function.Injective f

/-- The translation group can be any odd group up to the odd order of the actual quotient. -/
def HasOddHolomorphModel (q : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ V : FiniteGrp.{0}, Odd (Nat.card V) ∧ Nat.card V ≤ q ∧ EmbedsInGroupHolomorph V D

theorem embedsInGroupHolomorph_transport {V W D : FiniteGrp.{0}} (e : W ≃* V) (h : EmbedsInGroupHolomorph V D) :
    EmbedsInGroupHolomorph W D := by
  obtain ⟨f,hf⟩ := h
  let E : groupHolomorph W ≃* groupHolomorph V :=
    SemidirectProduct.congr e (MulAut.congr e) (fun g => by ext x; simp)
  exact ⟨E.symm.toMonoidHom.comp f, E.symm.injective.comp hf⟩

/-- A faithful complement action embeds the whole split extension in the holomorph of its kernel. -/
theorem hasOddHolomorphModel_of_split {D : FiniteGrp.{0}} {V H : Type} [Group V] [Finite V] [Group H]
    (φ : H →* MulAut V) (hφ : Function.Injective φ) (e : D ≃* V ⋊[φ] H) (hV : Odd (Nat.card V)) :
    HasOddHolomorphModel (oddPart (Nat.card D)) D := by
  let f : V ⋊[φ] H →* groupHolomorph V :=
    SemidirectProduct.map (MonoidHom.id V) φ (fun _ => rfl)
  have hf : Function.Injective f := by
    intro x y he
    apply SemidirectProduct.ext
    · exact congrArg (fun z : groupHolomorph V => z.left) he
    · exact hφ (congrArg (fun z : groupHolomorph V => z.right) he)
  have hd : Nat.card V ∣ Nat.card D := by
    have hi := Subgroup.card_dvd_of_injective (e.symm.toMonoidHom.comp (SemidirectProduct.inl : V →* V ⋊[φ] H))
      (e.symm.injective.comp SemidirectProduct.inl_injective)
    exact hi
  have ho := (Nat.coprime_two_right.mpr hV).pow_right ((Nat.card D).factorization 2)
  have hv := ho.dvd_of_dvd_mul_left ((two_pow_mul_oddPart (Nat.card D)).symm ▸ hd)
  exact ⟨FiniteGrp.of V, hV, Nat.le_of_dvd (odd_oddPart Nat.card_pos.ne').pos hv, f.comp e.toMonoidHom, hf.comp e.injective⟩

/-- A normal odd subgroup with a complement and self-centralizing conjugation supplies the translation model. -/
theorem hasOddHolomorphModel_of_normal_selfCentralizing_complement (D : FiniteGrp.{0})
    (V H : Subgroup D) [V.Normal] (hVH : V.IsComplement' H) (hV : Odd (Nat.card V))
    (hC : Subgroup.centralizer (V : Set D) ≤ V) : HasOddHolomorphModel (oddPart (Nat.card D)) D := by
  let φ := V.normalizerMonoidHom.comp (Subgroup.inclusion (V.normalizer_eq_top ▸ (le_top : H ≤ ⊤)))
  have hinj : Function.Injective φ := by
    apply (MonoidHom.ker_eq_bot_iff φ).mp
    apply le_bot_iff.mp
    intro g hg
    have hg' := MonoidHom.mem_ker.mp hg
    have hfix (v : V) := DFunLike.congr_fun hg' v
    have hc : (g : D) ∈ Subgroup.centralizer (V : Set D) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro v hv
      have he := congrArg Subtype.val (hfix ⟨v,hv⟩)
      change (g : D) * v * (g : D)⁻¹ = v at he
      exact (mul_inv_eq_iff_eq_mul.mp he).symm
    have hh : (g : D) ∈ V ⊓ H := ⟨hC hc, g.2⟩
    rw [hVH.disjoint.eq_bot, Subgroup.mem_bot] at hh
    exact Subgroup.mem_bot.mpr (Subtype.ext hh)
  exact hasOddHolomorphModel_of_split φ hinj (SemidirectProduct.mulEquivSubgroup hVH).symm hV

end Erdos1160
