module

public import Erdos1160.FrattiniCoprimeSylow
public import Erdos1160.GeneralLinearGroupBlockDiagonal

/-!
# Linear embeddings for coprime Sylow subgroups of automorphisms
-/

@[expose] public section

namespace Erdos1160

/-- A coprime Sylow subgroup of the automorphism group of a group of order
`p ^ a` embeds in a Sylow subgroup of the linear group in dimension `a`. -/
theorem frattini_sylow_gl_embedding_of_card_prime_pow {p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    {H : Type*} [Group H] [Finite H] (hpq : p ≠ q) (hH : Nat.card H = p ^ a)
    (S : Sylow q (MulAut H)) :
    ∃ T : Sylow q (Matrix.GeneralLinearGroup (Fin a) (ZMod p)),
      ∃ f : S →* T, Function.Injective f := by
  have hP : IsPGroup p H := IsPGroup.of_card hH
  obtain ⟨d, ⟨e⟩⟩ := frattini_prime_coordinates hP
  have hdiv := prime_frattini_dimension_dvd_card e
  rw [hH] at hdiv
  have hd : d ≤ a := (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp hdiv
  obtain ⟨R, f, hf⟩ := frattini_sylow_gl_embedding hpq hP S e
  let j := (generalLinearGroupEmbed (ZMod p) hd).comp (R.toSubgroup.subtype.comp f)
  have hj : Function.Injective j := (generalLinearGroupEmbed_injective (ZMod p) hd).comp
    (R.toSubgroup.subtype_injective.comp hf)
  have hJ : IsPGroup q j.range := S.isPGroup'.of_surjective j.rangeRestrict
    j.rangeRestrict_surjective
  obtain ⟨T, hT⟩ := hJ.exists_le_sylow
  let g : S →* T := j.codRestrict T.toSubgroup fun x => hT ⟨x, rfl⟩
  exact ⟨T, g, fun _ _ h => hj (congrArg Subtype.val h)⟩

end Erdos1160

/-- info: 'Erdos1160.frattini_sylow_gl_embedding_of_card_prime_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_sylow_gl_embedding_of_card_prime_pow
