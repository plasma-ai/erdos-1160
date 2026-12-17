module

public import Erdos1160.SixValentLocalOrbits
public import Erdos1160.FiveLineFlags
import all Erdos1160.PrimeSquareLineMultiplicity
import all Erdos1160.Order7200LineFlags

@[expose] public section

open MulAction Subgroup Finset
open scoped Pointwise
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.PrimeSquareLineGraph

attribute [local instance] subgroupConj
local instance fiveLineNeighborPrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem six_dvd_two_line_degree {G : Type} [Group G] [Finite G] {L : Subgroup G}
    (hG : ∀ P : Sylow 5 G, Nat.card P = 5 ^ 2) (hL : Nat.card L = 5)
    (P : Sylow 5 G) (hLP : L ≤ P.toSubgroup) {d : ℕ}
    (hd : Nat.card (Lines L) = d) (hr : Nat.card (Sylow 5 (normalizer (L : Set G))) = 6)
    (hflags : d * 6 = Nat.card (Sylow 5 G) * 2) (hsmall : d < 36) : 6 ∣ d := by
  classical
  let := Fintype.ofFinite (Lines L)
  let := Fintype.ofFinite (Sylow 5 G)
  let col (Q : Sylow 5 G) := Finset.univ.filter fun x : Lines L => lineMem L x Q
  let row (x : Lines L) := Finset.univ.filter fun Q : Sylow 5 G => lineMem L x Q
  have hrow (x : Lines L) : (row x).card = 6 := by
    simpa [row,Nat.card_eq_fintype_card,Fintype.card_subtype] using row_card P hLP hG hr x
  have hcol (Q : Sylow 5 G) : (col Q).card = 2 := by
    have he := five_line_flag_count hG P hLP hd hr
    have hP : Nat.card {x : Lines L // x.val ≤ P.toSubgroup} = 2 :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos (he.symm.trans hflags)
    obtain ⟨g,hg⟩ := exists_smul_eq G Q P
    let e := (MulAction.toPerm g : Equiv.Perm (Lines L)).subtypeEquiv
      (p := fun x => lineMem L x Q) (q := fun x => lineMem L x P)
      (fun x => hg ▸ (lineMem_smul g x Q).symm)
    rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.subtypeEquivRight (fun x => ⟨fun hx => (Finset.mem_filter.mp hx).2,fun hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩) :
      ↥(col Q) ≃ {x : Lines L // lineMem L x Q})).trans ((Nat.card_congr e).trans hP)
  let N (x : Lines L) := Finset.univ.filter fun y : Lines L => y ≠ x ∧ ∃ Q : Sylow 5 G, lineMem L x Q ∧ lineMem L y Q
  have hm {x y : Lines L} : y ∈ N x ↔ y ≠ x ∧ ∃ Q : Sylow 5 G, lineMem L x Q ∧ lineMem L y Q := by simp [N]
  have hs (x y : Lines L) : x ∈ N y ↔ y ∈ N x := by
    simp only [hm]
    constructor <;> rintro ⟨he,Q,h₁,h₂⟩ <;> exact ⟨he.symm,Q,h₂,h₁⟩
  have hN (x : Lines L) : (N x).card = 6 := by
    let s (Q : Sylow 5 G) := (col Q).erase x
    have he : N x = (row x).biUnion s := by
      ext y
      simp [hm,row,col,s]
      tauto
    have hdis : (row x : Set _).PairwiseDisjoint s := by
      intro Q hQ R hR hne
      apply Finset.disjoint_left.mpr
      intro y hy hz
      obtain ⟨hne',hyQ⟩ := Finset.mem_erase.mp hy
      obtain ⟨_,hyR⟩ := Finset.mem_erase.mp hz
      apply hne
      apply Sylow.ext
      exact (span_line_pair hG hL y x hne' Q (Finset.mem_filter.mp hyQ).2 (Finset.mem_filter.mp hQ).2).symm.trans
        (span_line_pair hG hL y x hne' R (Finset.mem_filter.mp hyR).2 (Finset.mem_filter.mp hR).2)
    have hsc (Q : Sylow 5 G) (hQ : Q ∈ row x) : (s Q).card = 1 := by
      have hx : x ∈ col Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hQ).2⟩
      change ((col Q).erase x).card = 1
      rw [Finset.card_erase_of_mem hx,hcol]
    rw [he,Finset.card_biUnion hdis,Finset.sum_congr rfl hsc,Finset.sum_const,smul_eq_mul,hrow]
  have hn (x y : Lines L) : x.val ≤ normalizer (y.val : Set G) ↔ y = x ∨ y ∈ N x := by
    constructor
    · intro h
      by_cases he : y = x
      · exact Or.inl he
      exact Or.inr (hm.mpr ⟨he,(five_line_le_normalizer_iff hG hL x y).mp h⟩)
    · rintro (rfl | h)
      · exact le_normalizer
      obtain ⟨_,Q,hx,hy⟩ := hm.mp h
      exact hx.trans ((lineMem_iff_normalizes hG hL y Q).mp hy)
  have htri (x y : Lines L) (hy : y ∈ N x) : Disjoint (N x) (N y) := by
    obtain ⟨hne,Q,hx,hy'⟩ := hm.mp hy
    apply Finset.disjoint_left.mpr
    intro z hxz hyz
    have hQz : Q.toSubgroup ≤ normalizer (z.val : Set G) := by
      rw [← span_line_pair hG hL y x hne Q hy' hx]
      exact sup_le ((hn y z).mpr (Or.inr hyz)) ((hn x z).mpr (Or.inr hxz))
    have hc (w : Lines L) (hw : lineMem L w Q) : w ∈ col Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩
    have hsub : ({x,y,z} : Finset (Lines L)) ⊆ col Q := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨hc x hx,hc y hy',hc z ((lineMem_iff_normalizes hG hL z Q).mpr hQz)⟩
    have hh := Finset.card_le_card hsub
    have hzx := (hm.mp hxz).1
    have hzy := (hm.mp hyz).1
    simp [hne.symm,hzx.symm,hzy.symm,hcol] at hh
  have equiv (g : G) (u v : Lines L) : u ∈ N v ↔ g • u ∈ N (g • v) := by
    have step (g : G) (u v : Lines L) (h : u ∈ N v) : g • u ∈ N (g • v) := by
      obtain ⟨hu,Q,hv,hq⟩ := hm.mp h
      exact hm.mpr ⟨fun he => hu (MulAction.injective g he),g • Q,(lineMem_smul g v Q).mpr hv,(lineMem_smul g u Q).mpr hq⟩
    exact ⟨step g u v,fun h => by simpa using step g⁻¹ _ _ h⟩
  have fixOf (x z : Lines L) (hnorm : x.val ≤ normalizer (z.val : Set G)) (g : x.val) : (g : G) • z = z :=
    Subtype.ext (mem_normalizer_iff_map_conj_eq.mp (hnorm g.property))
  rw [← hd,Nat.card_eq_fintype_card]
  apply six_dvd_card_of_small_local_orbits N hN hs htri _ (by rwa [← Nat.card_eq_fintype_card,hd])
  intro x y hy a ha b hb
  let O := orbit x.val a
  let := Fintype.ofFinite O
  have hx0 (g : x.val) : (g : G) • x = x := fixOf x x le_normalizer g
  have hxN (g : x.val) (z : Lines L) (hz : z ∈ N x) : (g : G) • z = z := fixOf x z ((hn x z).mpr (Or.inr hz)) g
  have hO : Nat.card O = 5 := by
    have hidx : Nat.card O = (stabilizer x.val a).index := Nat.card_congr (orbitEquivQuotientStabilizer x.val a)
    have hdiv := (stabilizer x.val a).index_dvd_card
    rw [← hidx,card_line hL x] at hdiv
    apply ((Nat.dvd_prime Nat.prime_five).mp hdiv).resolve_left
    intro he
    have hcard : Fintype.card (orbit x.val a) = 1 := Nat.card_eq_fintype_card.symm.trans he
    have hfix := mem_fixedPoints_iff_card_orbit_eq_one.mpr hcard
    have haN : x.val ≤ normalizer (a.val : Set G) := fun g hg =>
      mem_normalizer_iff_map_conj_eq.mpr (congrArg Subtype.val (hfix ⟨g,hg⟩))
    rcases (hn x a).mp haN with he | he
    · exact (Finset.mem_erase.mp ha).1 he
    · exact Finset.disjoint_left.mp (htri x y hy) he (Finset.mem_erase.mp ha).2
  have htail : ((N y).erase x).card = 5 := by rw [Finset.card_erase_of_mem ((hs x y).mpr hy),hN]
  have hsub : O.toFinite.toFinset ⊆ (N y).erase x := by
    intro z hz
    obtain ⟨g,hg⟩ := O.toFinite.mem_toFinset.mp hz
    change (g.val : G) • a = z at hg
    rw [← hg]
    apply Finset.mem_erase.mpr
    refine ⟨fun hh => (Finset.mem_erase.mp ha).1 (MulAction.injective g.val (hh.trans (hx0 g).symm)),?_⟩
    exact (hxN g y hy) ▸ (equiv g.val a y).mp (Finset.mem_erase.mp ha).2
  have he := Finset.eq_of_subset_of_card_le hsub (by rw [htail,← Set.ncard_eq_toFinset_card]; exact hO.ge)
  have hbo : b ∈ O.toFinite.toFinset := he ▸ hb
  obtain ⟨g,hg⟩ := O.toFinite.mem_toFinset.mp hbo
  exact ⟨MulAction.toPerm (g.val : G),hg,hx0 g,hxN g,equiv g.val⟩

end Erdos1160.PrimeSquareLineGraph
