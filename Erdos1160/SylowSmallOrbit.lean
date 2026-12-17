module

public import Erdos1160.SylowIncidenceCosets
public import Mathlib.GroupTheory.IndexNormal

/-! # A three-point Sylow orbit produces an intersection of order 27 -/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.Order25920

variable {G : Type*} [Group G] [Finite G]

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The unique one-point orbit leaves 159 points, so another orbit has size three. -/
theorem exists_three_orbit (hE : Nat.card (Sylow 3 G) = 160) (P : Sylow 3 G) :
    ∃ Q : Sylow 3 G, Nat.card (orbit P Q) = 3 := by
  classical
  let X := Sylow 3 G
  let C := orbitRel.Quotient P X
  let := Fintype.ofFinite C
  let c : C := Quotient.mk'' P
  let f (d : C) := Nat.card d.orbit
  have size (Q : Sylow 3 G) : f (Quotient.mk'' Q) = Nat.card (orbit P Q) := rfl
  have fixed (Q : Sylow 3 G) : Q ∈ fixedPoints P X ↔ Q = P := by
    exact P.isPGroup'.sylow_mem_fixedPoints_iff.trans
      ⟨fun h => Sylow.ext (P.is_maximal' Q.isPGroup' h),fun h => h ▸ le_rfl⟩
  have one (Q : Sylow 3 G) : Nat.card (orbit P Q) = 1 ↔ Q = P := by
    let := Fintype.ofFinite (orbit P Q)
    rw [Nat.card_eq_fintype_card,← mem_fixedPoints_iff_card_orbit_eq_one]
    exact fixed Q
  have hc : f c = 1 := (one P).mpr rfl
  have total := Nat.card_congr (selfEquivSigmaOrbits' P X)
  rw [Nat.card_sigma] at total
  change Nat.card (Sylow 3 G) = ∑ d : C, f d at total
  have rest := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ c)
  rw [hc,← total,hE] at rest
  by_contra! none
  have dvd : 9 ∣ ∑ d ∈ Finset.univ.erase c, f d := by
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨ne,_⟩ := Finset.mem_erase.mp hd
    revert ne
    refine Quotient.inductionOn' d (fun Q hne => ?_)
    obtain ⟨k,hk⟩ := P.isPGroup'.card_orbit Q
    rw [size,hk]
    rcases k with _ | _ | k
    · exact (hne (congrArg Quotient.mk'' ((one Q).mp hk))).elim
    · exact (none Q hk).elim
    · exact ⟨3^k,by simp only [pow_succ]; omega⟩
  omega

omit [Finite G] in
/-- The stabilizer of Q inside P is the restriction of the intersection P ∩ Q. -/
theorem card_sylow_intersection (P Q : Sylow 3 G) :
    Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = Nat.card (stabilizer P Q) := by
  let R := P.toSubgroup ⊓ Q.toSubgroup
  have h : (stabilizer P Q).map P.toSubgroup.subtype = R := by
    dsimp [R]
    rw [← P.isPGroup'.inf_normalizer_sylow Q]
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,Sylow.smul_eq_iff_mem_normalizer.mp ha⟩
    · rintro ⟨ha,hb⟩
      exact ⟨⟨x,ha⟩,Sylow.smul_eq_iff_mem_normalizer.mpr hb,rfl⟩
  change Nat.card R = _
  rw [← h]
  exact card_map_of_injective P.toSubgroup.subtype_injective

theorem exists_sylow_intersection_27 (hG : Nat.card G = 25920) (hE : Nat.card (Sylow 3 G) = 160)
    (P : Sylow 3 G) : ∃ Q : Sylow 3 G, Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 27 := by
  obtain ⟨Q,hQ⟩ := exists_three_orbit hE P
  have hp : Nat.card P = 81 := by rw [P.card_eq_multiplicity,hG]; decide +kernel
  have h := Nat.card_congr (orbitProdStabilizerEquivGroup P Q)
  rw [Nat.card_prod,hQ,hp] at h
  exact ⟨Q, (card_sylow_intersection P Q).trans (by omega)⟩

end Erdos1160.Order25920
