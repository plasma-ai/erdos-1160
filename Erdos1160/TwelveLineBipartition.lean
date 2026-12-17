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
local instance twelveLinePrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem false_of_twelve_two_line_degree {G : Type} [Group G] [Finite G] [IsSimpleGroup G] {L : Subgroup G}
    (hG : ∀ P : Sylow 5 G, Nat.card P = 5 ^ 2) (hL : Nat.card L = 5)
    (P : Sylow 5 G) (hLP : L ≤ P.toSubgroup) (hd : Nat.card (Lines L) = 12)
    (hr : Nat.card (Sylow 5 (normalizer (L : Set G))) = 6)
    (hcount : Nat.card (Sylow 5 G) = 36) (horder : 2 < Nat.card G) : False := by
  have hflags : 12 * 6 = Nat.card (Sylow 5 G) * 2 := by rw [hcount]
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
  have hcov (x y : Lines L) (hy : y ∈ N x) : N y = (N x)ᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun z hz => Finset.mem_compl.mpr (fun hx => Finset.disjoint_left.mp (htri x y hy) hx hz)
    · rw [Finset.card_compl,hN,hN,← Nat.card_eq_fintype_card,hd]
  let x : Lines L := ⟨L,mem_orbit_self L⟩
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by rw [hN]; decide : 0 < (N x).card)
  have htwo (z : Lines L) : N z = N x ∨ N z = (N x)ᶜ := by
    by_cases hz : z ∈ N x
    · exact Or.inr (hcov x z hz)
    · have hz' : z ∈ N y := (hcov x y hy).symm ▸ Finset.mem_compl.mpr hz
      exact Or.inl ((hcov y z hz').trans (by rw [hcov x y hy,compl_compl]))
  have hmap (g : G) : g • N x = N (g • x) := by
    ext z
    obtain ⟨u,rfl⟩ := (MulAction.toPerm g : Equiv.Perm (Lines L)).surjective z
    change g • u ∈ g • N x ↔ g • u ∈ N (g • x)
    rw [Finset.smul_mem_smul_finset_iff]
    exact equiv g u x
  let K := stabilizer G (N x)
  have hK : K ≠ ⊤ := by
    intro he
    obtain ⟨g,hg⟩ := exists_smul_eq G x y
    have hh : g • N x = N x := mem_stabilizer_iff.mp (he ▸ mem_top g : g ∈ K)
    rw [hmap,hg] at hh
    exact Finset.disjoint_left.mp (htri x y hy) hy (hh.symm ▸ hy)
  have hi : K.index ≤ 2 := by
    have he : Nat.card (orbit G (N x)) = K.index := Nat.card_congr (orbitEquivQuotientStabilizer G (N x))
    rw [← he,Nat.card_coe_set_eq]
    have hsub : orbit G (N x) ⊆ ({N x,(N x)ᶜ} : Set (Finset (Lines L))) := by
      rintro _ ⟨g,rfl⟩
      change g • N x ∈ ({N x,(N x)ᶜ} : Set (Finset (Lines L)))
      rw [hmap]
      exact htwo (g • x)
    exact (Set.ncard_le_ncard hsub).trans (by simpa only [Set.ncard_singleton] using Set.ncard_insert_le (N x) ({(N x)ᶜ} : Set (Finset (Lines L))))
  have hi2 : K.index = 2 := by have := K.one_lt_index_of_ne_top hK; omega
  obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index K hK hi2
  have hdiv := Subgroup.card_dvd_of_injective f hf
  rw [Nat.card_perm,Nat.card_fin] at hdiv
  exact (Nat.not_le_of_gt horder) (Nat.le_of_dvd (by decide) hdiv)

end Erdos1160.PrimeSquareLineGraph
