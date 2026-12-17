module

public import Erdos1160.Order12960CosetWidths
public import Erdos1160.Order12960ProfileTags
public import Erdos1160.MarkedOrbitMoverCount
import all Erdos1160.Order11520OrbitActions
import all Erdos1160.Order2520MoverGeneration

/-! # The marked maximal subgroup and an involution recover the group -/

@[expose] public section

open Subgroup MulAction Equiv

namespace Erdos1160.Order12960

local notation "A" => alternatingGroup (Fin 4)

theorem exists_marked_orbit_partner {G : FiniteGrp.{0}} [IsSimpleGroup G]
    (hg : Nat.card G = 12960) (H : Subgroup G) (hm : IsCoatom H) (hh : Nat.card H = 324)
    (hc : Nat.card (Sylow 3 H) = 4) {E : Type} [CommGroup E] [Finite E] (hn : Nat.card E = 27)
    (ρ : A →* MulAut E) (e : (E ⋊[ρ] A) ≃* H) :
    ∃ l ∈ profileWords ρ, ∃ v : OrbitMoverPartner (OrbitMoverSpace (profileRep ρ) l 1) 40,
      Nonempty (G ≃* ↥((orbitMoverAction (profileRep ρ) l 1).range ⊔ zpowers v.val)) := by
  classical
  let B := E ⋊[ρ] A
  let : Finite B := Finite.of_injective e e.injective
  have hb : Nat.card B = 324 := (Nat.card_congr e.toEquiv).trans hh
  let X := G ⧸ H
  let o : X := (1 : G)
  let j := H.subtype.comp e.toMonoidHom
  let f := toPermHom G X
  let : MulAction B X := MulAction.compHom X j
  have ho (a : B) : a • o = o :=
    (show j a ∈ stabilizer G o from (stabilizer_quotient H).symm ▸ (e a).property)
  let Y := {x : X // x ≠ o}
  let : MulAction B Y := {
    smul a x := ⟨a • x.val, fun h => x.property ((MulAction.injective a) (h.trans (ho a).symm))⟩
    one_smul x := Subtype.ext (one_smul B x.val)
    mul_smul a b x := Subtype.ext (mul_smul a b x.val) }
  have hx : Nat.card X = 40 := by
    change Nat.card (G ⧸ H) = 40
    rw [← H.index_eq_card,index_eq_card_div,hg,hh]
  have hy : Nat.card Y = 39 := by
    have h := Set.ncard_compl ({o} : Set X)
    rw [Set.ncard_singleton,hx] at h
    exact h
  let (i : Fin 6) : Fintype (ProfileTag ρ i) := Fintype.ofFinite _
  let w (u : Σ i, ProfileTag ρ i) := profileWidth u.1
  have hcov (x : Y) : ∃ y ∈ orbit B x, ∃ u, profileRep ρ u = stabilizer B y ∧ (profileRep ρ u).index = 1*w u := by
    have hstab : stabilizer B x = (stabilizer G x.val).comap j := by
      ext a
      constructor
      · intro ha
        exact congrArg Subtype.val (show a • x = x from ha)
      · intro ha
        exact Subtype.ext (show j a • x.val = x.val from ha)
    have hcases := coset_stabilizer_width_cases hg H hm hh hc hn ρ e x.val x.property
    obtain ⟨u,g,hmapped,hw⟩ := profile_cover_of_cases ρ hb (stabilizer B x) (by rw [hstab]; exact hcases) hn
    have hs : stabilizer B (g • x) = profileRep ρ u := (stabilizer_smul_eq_stabilizer_map_conj g x).trans hmapped
    refine ⟨g • x,mem_orbit_iff.mpr ⟨g,rfl⟩,u,hs.symm,?_⟩
    rw [← hmapped,one_mul]
    exact (Subgroup.index_map_of_bijective (MulAut.conj g).bijective _).trans hw
  have hw (u : Σ i, ProfileTag ρ i) : 0 < w u :=
    (show ∀ i : Fin 6, 0 < profileWidth i by decide) u.1
  obtain ⟨l,hl,η,hη⟩ := exists_orbitProfileModel (profileRep ρ) w (b := 1) (n := 39) (by decide) hw hy hcov
  let z := (SeedFourteen.oneSumOption _).trans (((Equiv.optionSubtype o).symm η).val)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t₀,ht₀⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hg]; decide)
  obtain ⟨t,ht,htout⟩ := Order2520.exists_involution_outside H hm.1 t₀ ht₀
  have hgen : H ⊔ zpowers t = ⊤ := hm.2 _ (lt_of_le_of_ne le_sup_left fun he => htout (by
    rw [he]; exact (show zpowers t ≤ H ⊔ zpowers t from le_sup_right) (mem_zpowers t)))
  refine ⟨l,hl,exists_orbitMoverPartner e f (SeedFourteen.faith_coset_of_simple H hm.1) t ht hgen
    (profileRep ρ) l 1 40 hx z ?_⟩
  rintro a (i | ⟨i,q⟩)
  · exact (ho a).symm
  · exact congrArg Subtype.val (hη a i q)

end Erdos1160.Order12960

/-- info: 'Erdos1160.Order12960.exists_marked_orbit_partner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order12960.exists_marked_orbit_partner
