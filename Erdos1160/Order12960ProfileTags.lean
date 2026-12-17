module

public import Erdos1160.Order12960OddStabilizerTags
public import Erdos1160.Order12960EvenStabilizerTags
public import Erdos1160.Order12960OrbitProfileBudget
import Mathlib.Tactic.FinCases

/-! # Orbit labels for the cosets of a maximal order-324 stabilizer -/

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.Order12960

local notation "A" => alternatingGroup (Fin 4)
variable {E : Type} [CommGroup E] [Finite E] (ρ : A →* MulAut E)
local notation "B" => E ⋊[ρ] A
local notation "ι" => (SemidirectProduct.inl : E →* B)

local instance profileTagFiniteSplit : Finite B := Finite.of_equiv (E × A) SemidirectProduct.equivProd.symm

def ProfileTag : Fin 6 → Type :=
  ![Unit, WidthNineTag ρ, WidthTwelveTag (ι).range, WidthEighteenTag ρ, WidthTwentySevenTag B, {L : Subgroup B // L.index = 36}]

noncomputable instance profileTagFinite (i : Fin 6) : Finite (ProfileTag ρ i) := by
  let := planeAction ρ
  let : Finite (PlaneOrbit ρ) := inferInstanceAs (Finite (orbitRel.Quotient A (KernelPlane E)))
  fin_cases i
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite {o : PlaneOrbit ρ // _})
  · exact inferInstanceAs (Finite (WidthTwelveTag (ι).range))
  · exact inferInstanceAs (Finite {w : KernelPlane E // _})
  · exact inferInstanceAs (Finite (WidthTwentySevenTag B))
  · exact inferInstanceAs (Finite {L : Subgroup B // L.index = 36})

noncomputable def profileRep (u : Σ i, ProfileTag ρ i) : Subgroup B := by
  let f : ∀ i : Fin 6, ProfileTag ρ i → Subgroup B :=
    Fin.cons (fun _ => (oddTagSylow 3 B).toSubgroup)
      (Fin.cons (widthNineRep ρ)
        (Fin.cons (widthTwelveRep (ι).range)
          (Fin.cons (widthEighteenRep ρ)
            (Fin.cons widthTwentySevenRep (Fin.cons (fun u => u.val) (fun i => i.elim0))))))
  exact f u.1 u.2

noncomputable def profileWords : Finset (List (Σ i, ProfileTag ρ i)) := by
  classical
  let (i : Fin 6) : Fintype (ProfileTag ρ i) := Fintype.ofFinite _
  exact orbitProfileWords (fun u : Σ i, ProfileTag ρ i => profileWidth u.1) 39 39

theorem card_profileWords_le (hn : Nat.card E = 27) (hcube : ∀ x : E, x^3 = 1)
    (hb : Nat.card B = 324) (hf : kleinFourFixedSubgroup ρ = ⊥) : (profileWords ρ).card ≤ 85316 := by
  classical
  let (i : Fin 6) : Fintype (ProfileTag ρ i) := Fintype.ofFinite _
  let : (ι).range.Normal := by rw [SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
  apply orbit_profile_budget
  · change Nat.card Unit ≤ 1
    simp
  · exact card_widthNineTag_le ρ hn hcube hf
  · exact card_widthTwelveTag_le hb (ι).range ((Nat.card_congr (MonoidHom.ofInjective (f := ι) SemidirectProduct.inl_injective).toEquiv).symm.trans hn)
  · exact card_widthEighteenTag_le ρ hn hcube
  · exact (card_widthTwentySevenTag_le hb).trans (by decide)

theorem profile_cover_of_cases (hb : Nat.card B = 324) (K : Subgroup B)
    (hcases : (K.index = 4 ∧ Nat.card K = 81) ∨
      (K.index = 9 ∧ Nat.card K = 36 ∧ Nat.card (K.comap ι) = 9) ∨
      (K.index = 12 ∧ Nat.card K = 27 ∧ Nat.card (K.comap ι) = 9) ∨
      (K.index = 18 ∧ Nat.card K = 18 ∧ Nat.card (K.comap ι) = 9) ∨
      (K.index = 27 ∧ Nat.card K = 12) ∨ (K.index = 36 ∧ Nat.card K = 9)) (hn : Nat.card E = 27) :
    ∃ (u : Σ i, ProfileTag ρ i) (g : B), K.map (MulAut.conj g).toMonoidHom = profileRep ρ u ∧
      K.index = profileWidth u.1 := by
  classical
  let : (ι).range.Normal := by rw [SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
  rcases hcases with ⟨hi,hk⟩ | ⟨hi,hk,hw⟩ | ⟨hi,hk,hw⟩ | ⟨hi,hk,hw⟩ | ⟨hi,hk⟩ | ⟨hi,_⟩
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let P := (IsPGroup.of_card (p := 3) (n := 4) hk).toSylow (show ¬ 3 ∣ K.index by rw [hi]; decide)
    obtain ⟨g,hg⟩ := exists_smul_eq B P (oddTagSylow 3 B)
    exact ⟨⟨0,()⟩,g,congrArg Sylow.toSubgroup hg,hi⟩
  · obtain ⟨u,g,he⟩ := exists_widthNineRep ρ hb K hk hw
    exact ⟨⟨1,u⟩,g,he,hi⟩
  · obtain ⟨u,g,he⟩ := exists_widthTwelveRep_of_comap hb ι hn K hk hw
    exact ⟨⟨2,u⟩,g,he,hi⟩
  · obtain ⟨u,g,he⟩ := exists_widthEighteenRep ρ hb K hk hw
    exact ⟨⟨3,u⟩,g,he,hi⟩
  · obtain ⟨u,g,he⟩ := exists_widthTwentySevenRep hb K hk
    exact ⟨⟨4,u⟩,g,he,hi⟩
  · refine ⟨⟨5,⟨K,hi⟩⟩,1,?_,hi⟩
    change K.map (MulAut.conj 1).toMonoidHom = K
    rw [map_one]
    exact Subgroup.map_id K

end Erdos1160.Order12960
