module

public import Erdos1160.Order7200LineFlags
import all Erdos1160.Order7200LineFlags

@[expose] public section

open MulAction Subgroup Finset
open scoped Pointwise
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.PrimeSquareLineGraph

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

attribute [local instance] subgroupConj

private def lineMem (L : Subgroup G) (x : Lines L) (S : Sylow p G) : Prop := x.val ≤ S.toSubgroup

omit [Finite G] [Fact p.Prime] in
private theorem lineMem_smul {L : Subgroup G} (g : G) (x : Lines L) (P : Sylow p G) :
    lineMem L (g • x) (g • P) ↔ lineMem L x P := by
  change x.val.map (MulAut.conj g).toMonoidHom ≤ P.toSubgroup.map (MulAut.conj g).toMonoidHom ↔ _
  exact map_le_map_iff_of_injective (MulAut.conj g).injective

omit [Finite G] [Fact p.Prime] in
private theorem card_line {L : Subgroup G} (hL : Nat.card L = p) (x : Lines L) :
    Nat.card x.val = p := by
  obtain ⟨g,hg⟩ := x.property
  change L.map (MulAut.conj g).toMonoidHom = x.val at hg
  rw [← hg,card_map_of_injective (MulAut.conj g).injective,hL]

private theorem overgroups_card {L : Subgroup G} (P : Sylow p G) (hLP : L ≤ P.toSubgroup)
    (hG : ∀ Q : Sylow p G, Nat.card Q = (p ^ 2)) :
    Nat.card {Q : Sylow p G // L ≤ Q.toSubgroup} = Nat.card (Sylow p (normalizer (L : Set G))) := by
  let N := normalizer (L : Set G)
  have hle (Q : Sylow p G) (h : L ≤ Q.toSubgroup) : Q.toSubgroup ≤ N := by
    let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (hG Q)
    exact (le_centralizer_iff.mp (h.trans Q.le_centralizer)).trans (centralizer_le_normalizer _)
  let x₀ : Lines L := ⟨L, mem_orbit_self L⟩
  let f (Q : {Q : Sylow p G // lineMem L x₀ Q}) : Sylow p N :=
    Q.val.subtype (hle Q.val Q.property)
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (Sylow.subtype_injective h)
  have hs : Function.Surjective f := by
    intro S
    obtain ⟨g, hg⟩ := exists_smul_eq N (P.subtype (hle P hLP)) S
    have hfix : (g : G) • L = L := mem_normalizer_iff_map_conj_eq.mp g.property
    have hx : (g : G) • x₀ = x₀ := Subtype.ext hfix
    have hP' := (lineMem_smul (g : G) x₀ P).2 hLP
    rw [hx] at hP'
    refine ⟨⟨(g : G) • P, hP'⟩, ?_⟩
    rw [Sylow.smul_subtype] at hg
    exact hg
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

private theorem row_card {r : ℕ} {L : Subgroup G} (P : Sylow p G) (hLP : L ≤ P.toSubgroup)
    (hG : ∀ Q : Sylow p G, Nat.card Q = (p ^ 2)) (h4 : Nat.card (Sylow p (normalizer (L : Set G))) = r)
    (x : Lines L) : Nat.card {Q : Sylow p G // lineMem L x Q} = r := by
  let x₀ : Lines L := ⟨L, mem_orbit_self L⟩
  obtain ⟨g, hg⟩ := exists_smul_eq G x₀ x
  let e := (MulAction.toPerm g : Equiv.Perm (Sylow p G)).subtypeEquiv
    (p := lineMem L x₀) (q := lineMem L x) (fun Q => hg ▸ (lineMem_smul g x₀ Q).symm)
  exact (Nat.card_congr e).symm.trans ((overgroups_card P hLP hG).trans h4)

private theorem span_line_pair {L : Subgroup G} (hG : ∀ Q : Sylow p G, Nat.card Q = (p ^ 2))
    (hL : Nat.card L = p) (x y : Lines L) (hne : x ≠ y)
    (P : Sylow p G) (hx : lineMem L x P) (hy : lineMem L y P) :
    x.val ⊔ y.val = P.toSubgroup := by
  let J : Subgroup G := x.val ⊔ y.val
  have hJP : J ≤ P.toSubgroup := sup_le hx hy
  have hlt : x.val < J := lt_of_le_of_ne le_sup_left fun h => by
    have hle : y.val ≤ x.val := h ▸ (show y.val ≤ J from le_sup_right)
    have he := eq_of_le_of_card_ge hle ((card_line hL x).trans (card_line hL y).symm).le
    exact hne (Subtype.ext he.symm)
  have hlu := card_lt_of_lt hlt
  have hd : Nat.card J ∣ (p ^ 2) := (hG P) ▸ card_dvd_of_le hJP
  rw [card_line hL x] at hlu
  obtain ⟨i,hile,he⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  have h9 : Nat.card J = p ^ 2 := by
    interval_cases i <;> simp_all
  exact eq_of_le_of_card_ge hJP ((hG P).trans h9.symm).le

omit [Finite G] in
private theorem lineMem_iff_normalizes {L : Subgroup G} (hG : ∀ Q : Sylow p G, Nat.card Q = (p ^ 2)) (hL : Nat.card L = p)
    (x : Lines L) (P : Sylow p G) : lineMem L x P ↔ P.toSubgroup ≤ normalizer (x.val : Set G) := by
  constructor
  · intro h
    let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (hG P)
    exact (le_centralizer_iff.mp (h.trans P.le_centralizer)).trans (centralizer_le_normalizer _)
  · intro h
    let N := normalizer (x.val : Set G)
    let U := x.val.subgroupOf N
    have hU : Nat.card U = p := (Nat.card_congr (subgroupOfEquivOfLe x.val.le_normalizer).toEquiv).trans (card_line hL x)
    have hle := (IsPGroup.of_card (show Nat.card U = p ^ 1 by simpa using hU)).le_sylow_of_normal (P.subtype h)
    exact fun g hg => hle (show (⟨g, x.val.le_normalizer hg⟩ : N) ∈ U from hg)

omit [Finite G] in
private theorem fixed_iff_lineMem {L : Subgroup G} (hG : ∀ Q : Sylow p G, Nat.card Q = (p ^ 2)) (hL : Nat.card L = p)
    (x : Lines L) (P : Sylow p G) : x ∈ fixedPoints P (Lines L) ↔ lineMem L x P := by
  rw [lineMem_iff_normalizes hG hL, mem_fixedPoints]
  constructor
  · intro h g hg
    exact mem_normalizer_iff_map_conj_eq.mpr (congrArg Subtype.val (h ⟨g, hg⟩))
  · intro h g
    exact Subtype.ext (mem_normalizer_iff_map_conj_eq.mp (h g.property))

/-- Incidences between conjugate lines and Sylow subgroups of order p squared
give disjoint sets outside the lines lying in one Sylow subgroup. -/
theorem exists_line_multiplicity_bound {L : Subgroup G} (hG : ∀ Q : Sylow p G, Nat.card Q = (p ^ 2)) (hL : Nat.card L = p)
    (P : Sylow p G) (hLP : L ≤ P.toSubgroup) {d r : ℕ}
    (hd : Nat.card (Lines L) = d) (hr : Nat.card (Sylow p (normalizer (L : Set G))) = r) :
    ∃ k ≤ d, d % p ≤ k ∧ k * (r * (k - 1) + 1 - k) ≤ d ∧ d * r = Nat.card (Sylow p G) * k := by
  classical
  let := Fintype.ofFinite (Lines L)
  let := Fintype.ofFinite (Sylow p G)
  let col (Q : Sylow p G) := Finset.univ.filter fun x : Lines L => lineMem L x Q
  let row (x : Lines L) := Finset.univ.filter fun Q : Sylow p G => lineMem L x Q
  let fix (x : Lines L) := Finset.univ.filter fun y : Lines L => x.val ≤ normalizer (y.val : Set G)
  let k := (col P).card
  have hcol (Q : Sylow p G) : (col Q).card = k := by
    obtain ⟨g, hg⟩ := exists_smul_eq G Q P
    let e := (MulAction.toPerm g : Equiv.Perm (Lines L)).subtypeEquiv
      (p := fun x => lineMem L x Q) (q := fun x => lineMem L x P)
      (fun x => hg ▸ (lineMem_smul g x Q).symm)
    simpa [col, k, Fintype.card_subtype] using Fintype.card_congr e
  have hmod := P.isPGroup'.card_modEq_card_fixedPoints (Lines L)
  have he : fixedPoints P (Lines L) = {x | lineMem L x P} := Set.ext fun x => fixed_iff_lineMem hG hL x P
  rw [he, hd, Nat.card_eq_fintype_card, Fintype.card_subtype] at hmod
  change d % p = k % p at hmod
  have hrow (x : Lines L) : (row x).card = r := by
    simpa [row, Nat.card_eq_fintype_card, Fintype.card_subtype] using row_card P hLP hG hr x
  have hfix (x : Lines L) : r * (k - 1) + 1 ≤ (fix x).card := by
    let s (Q : Sylow p G) := (col Q).erase x
    have hdis : (row x : Set _).PairwiseDisjoint s := by
      intro Q hQ R hR hne
      apply Finset.disjoint_left.mpr
      intro y hy hz
      obtain ⟨hne', hyQ⟩ := Finset.mem_erase.mp hy
      obtain ⟨_, hyR⟩ := Finset.mem_erase.mp hz
      apply hne
      apply Sylow.ext
      exact (span_line_pair hG hL y x hne' Q (Finset.mem_filter.mp hyQ).2
        (Finset.mem_filter.mp hQ).2).symm.trans
        (span_line_pair hG hL y x hne' R (Finset.mem_filter.mp hyR).2 (Finset.mem_filter.mp hR).2)
    have hsub : (row x).biUnion s ⊆ (fix x).erase x := by
      intro y hy
      obtain ⟨Q,hQ,hy⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨hne, hyQ⟩ := Finset.mem_erase.mp hy
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hQ).2.trans ((lineMem_iff_normalizes hG hL y Q).mp (Finset.mem_filter.mp hyQ).2)⟩⟩
    have hs : ∀ Q ∈ row x, (s Q).card = k - 1 := by
      intro Q hQ
      have hx : x ∈ col Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hQ).2⟩
      exact (Finset.card_erase_of_mem hx).trans (congrArg (· - 1) (hcol Q))
    have hx : x ∈ fix x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.val.le_normalizer⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdis, Finset.sum_congr rfl hs, Finset.sum_const, smul_eq_mul, hrow,
      Finset.card_erase_of_mem hx] at h
    have := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  let s (x : Lines L) := fix x \ col P
  have hdis : (col P : Set _).PairwiseDisjoint s := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hxz,hout⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hyz,_⟩ := Finset.mem_sdiff.mp hz'
    have he := span_line_pair hG hL x y hne P (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have hle : P.toSubgroup ≤ normalizer (z.val : Set G) := by
      rw [← he]
      exact sup_le (Finset.mem_filter.mp hxz).2 (Finset.mem_filter.mp hyz).2
    exact hout (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(lineMem_iff_normalizes hG hL z P).mpr hle⟩)
  have hlow (x : Lines L) (_ : x ∈ col P) : r * (k - 1) + 1 - k ≤ (s x).card := by
    have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := fix x) (s₂ := col P))
    have hsplit := Finset.card_sdiff_add_card_inter (fix x) (col P)
    change r * (k - 1) + 1 - k ≤ (fix x \ col P).card
    have hfx := hfix x
    change (fix x ∩ col P).card ≤ k at hi
    omega
  have hall := Finset.sum_le_sum hlow
  rw [← Finset.card_biUnion hdis,Finset.sum_const,smul_eq_mul] at hall
  have hmax : ∀ t : Finset (Lines L), t.card ≤ d := fun t =>
    (Finset.card_le_univ t).trans_eq (Nat.card_eq_fintype_card.symm.trans hd)
  have hflags : d * r = Nat.card (Sylow p G) * k := calc
    _ = ∑ x : Lines L, (row x).card := by
      simp only [hrow,Finset.sum_const,Finset.card_univ,smul_eq_mul]
      rw [← Nat.card_eq_fintype_card,hd]
    _ = ∑ Q : Sylow p G, (col Q).card := by
      simp only [row,col,Finset.card_filter]
      exact Finset.sum_comm
    _ = _ := by simp [hcol,Nat.card_eq_fintype_card]
  exact ⟨k,hmax _,hmod ▸ Nat.mod_le _ _,hall.trans (hmax _),hflags⟩

end Erdos1160.PrimeSquareLineGraph
