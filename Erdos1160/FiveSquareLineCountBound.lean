module

public import Erdos1160.Order7200LineFlags
import all Erdos1160.Order7200LineFlags

public section

open MulAction Subgroup Finset
open scoped Pointwise
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.SeedFourteen

variable {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 5)]

attribute [local instance] subgroupConj

private theorem overgroups_card {L : Subgroup G} (P : Sylow 5 G) (hLP : L ≤ P.toSubgroup)
    (hG : ∀ Q : Sylow 5 G, Nat.card Q = 25) :
    Nat.card {Q : Sylow 5 G // L ≤ Q.toSubgroup} = Nat.card (Sylow 5 (normalizer (L : Set G))) := by
  let N := normalizer (L : Set G)
  have hle (Q : Sylow 5 G) (h : L ≤ Q.toSubgroup) : Q.toSubgroup ≤ N := by
    let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hG Q)
    exact (le_centralizer_iff.mp (h.trans Q.le_centralizer)).trans (centralizer_le_normalizer _)
  let x₀ : Lines L := ⟨L, mem_orbit_self L⟩
  let f (Q : {Q : Sylow 5 G // incident L x₀ Q}) : Sylow 5 N :=
    Q.val.subtype (hle Q.val Q.property)
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (Sylow.subtype_injective h)
  have hs : Function.Surjective f := by
    intro S
    obtain ⟨g, hg⟩ := exists_smul_eq N (P.subtype (hle P hLP)) S
    have hfix : (g : G) • L = L := mem_normalizer_iff_map_conj_eq.mp g.property
    have hx : (g : G) • x₀ = x₀ := Subtype.ext hfix
    have hP' := (incident_smul (g : G) x₀ P).2 hLP
    rw [hx] at hP'
    refine ⟨⟨(g : G) • P, hP'⟩, ?_⟩
    rw [Sylow.smul_subtype] at hg
    exact hg
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

private theorem row_card {r : ℕ} {L : Subgroup G} (P : Sylow 5 G) (hLP : L ≤ P.toSubgroup)
    (hG : ∀ Q : Sylow 5 G, Nat.card Q = 25) (h4 : Nat.card (Sylow 5 (normalizer (L : Set G))) = r)
    (x : Lines L) : Nat.card {Q : Sylow 5 G // incident L x Q} = r := by
  let x₀ : Lines L := ⟨L, mem_orbit_self L⟩
  obtain ⟨g, hg⟩ := exists_smul_eq G x₀ x
  let e := (MulAction.toPerm g : Equiv.Perm (Sylow 5 G)).subtypeEquiv
    (p := incident L x₀) (q := incident L x) (fun Q => hg ▸ (incident_smul g x₀ Q).symm)
  exact (Nat.card_congr e).symm.trans ((overgroups_card P hLP hG).trans h4)

omit [Fact (Nat.Prime 5)] in
private theorem span_line_pair {L : Subgroup G} (hG : ∀ Q : Sylow 5 G, Nat.card Q = 25)
    (hL : Nat.card L = 5) (x y : Lines L) (hne : x ≠ y)
    (P : Sylow 5 G) (hx : incident L x P) (hy : incident L y P) :
    x.val ⊔ y.val = P.toSubgroup := by
  let J : Subgroup G := x.val ⊔ y.val
  have hJP : J ≤ P.toSubgroup := sup_le hx hy
  have hlt : x.val < J := lt_of_le_of_ne le_sup_left fun h => by
    have hle : y.val ≤ x.val := h ▸ (show y.val ≤ J from le_sup_right)
    have he := eq_of_le_of_card_ge hle ((card_five hL x).trans (card_five hL y).symm).le
    exact hne (Subtype.ext he.symm)
  have hlu := card_lt_of_lt hlt
  have hd : Nat.card J ∣ 25 := (hG P) ▸ card_dvd_of_le hJP
  rw [card_five hL x] at hlu
  have htest : ∀ n ∈ (25 : ℕ).divisors, 5 < n → n = 25 := by decide +kernel
  have h9 := htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hlu
  exact eq_of_le_of_card_ge hJP ((hG P).trans h9.symm).le

omit [Finite G] in
private theorem incident_iff_normalizes {L : Subgroup G} (hG : ∀ Q : Sylow 5 G, Nat.card Q = 25) (hL : Nat.card L = 5)
    (x : Lines L) (P : Sylow 5 G) : incident L x P ↔ P.toSubgroup ≤ normalizer (x.val : Set G) := by
  constructor
  · intro h
    let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hG P)
    exact (le_centralizer_iff.mp (h.trans P.le_centralizer)).trans (centralizer_le_normalizer _)
  · intro h
    let N := normalizer (x.val : Set G)
    let U := x.val.subgroupOf N
    have hU : Nat.card U = 5 := (Nat.card_congr (subgroupOfEquivOfLe x.val.le_normalizer).toEquiv).trans (card_five hL x)
    have hle := (IsPGroup.of_card (show Nat.card U = 5 ^ 1 by simpa using hU)).le_sylow_of_normal (P.subtype h)
    exact fun g hg => hle (show (⟨g, x.val.le_normalizer hg⟩ : N) ∈ U from hg)

omit [Finite G] in
private theorem fixed_iff_incident {L : Subgroup G} (hG : ∀ Q : Sylow 5 G, Nat.card Q = 25) (hL : Nat.card L = 5)
    (x : Lines L) (P : Sylow 5 G) : x ∈ fixedPoints P (Lines L) ↔ incident L x P := by
  rw [incident_iff_normalizes hG hL, mem_fixedPoints]
  constructor
  · intro h g hg
    exact mem_normalizer_iff_map_conj_eq.mpr (congrArg Subtype.val (h ⟨g, hg⟩))
  · intro h g
    exact Subtype.ext (mem_normalizer_iff_map_conj_eq.mp (h g.property))

theorem line_count_bound {L : Subgroup G} (hG : ∀ Q : Sylow 5 G, Nat.card Q = 25) (hL : Nat.card L = 5)
    (P : Sylow 5 G) (hLP : L ≤ P.toSubgroup) {d r : ℕ}
    (hd : Nat.card (Lines L) = d) (hr : Nat.card (Sylow 5 (normalizer (L : Set G))) = r) :
    r * (d % 5 - 1) + 1 ≤ d := by
  classical
  let := Fintype.ofFinite (Lines L)
  let := Fintype.ofFinite (Sylow 5 G)
  let col (Q : Sylow 5 G) := Finset.univ.filter fun x : Lines L => incident L x Q
  let row (x : Lines L) := Finset.univ.filter fun Q : Sylow 5 G => incident L x Q
  let fix (x : Lines L) := Finset.univ.filter fun y : Lines L => x.val ≤ normalizer (y.val : Set G)
  let k := (col P).card
  have hcol (Q : Sylow 5 G) : (col Q).card = k := by
    obtain ⟨g, hg⟩ := exists_smul_eq G Q P
    let e := (MulAction.toPerm g : Equiv.Perm (Lines L)).subtypeEquiv
      (p := fun x => incident L x Q) (q := fun x => incident L x P)
      (fun x => hg ▸ (incident_smul g x Q).symm)
    simpa [col, k, Fintype.card_subtype] using Fintype.card_congr e
  have hmod := P.isPGroup'.card_modEq_card_fixedPoints (Lines L)
  have he : fixedPoints P (Lines L) = {x | incident L x P} := Set.ext fun x => fixed_iff_incident hG hL x P
  rw [he, hd, Nat.card_eq_fintype_card, Fintype.card_subtype] at hmod
  change d % 5 = k % 5 at hmod
  have hrow (x : Lines L) : (row x).card = r := by
    simpa [row, Nat.card_eq_fintype_card, Fintype.card_subtype] using row_card P hLP hG hr x
  have hfix (x : Lines L) : r * (k - 1) + 1 ≤ (fix x).card := by
    let s (Q : Sylow 5 G) := (col Q).erase x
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
        (Finset.mem_filter.mp hQ).2.trans ((incident_iff_normalizes hG hL y Q).mp (Finset.mem_filter.mp hyQ).2)⟩⟩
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
  let x : Lines L := ⟨L, mem_orbit_self L⟩
  have hsmall : d % 5 ≤ k := hmod ▸ Nat.mod_le _ _
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left r (Nat.sub_le_sub_right hsmall 1)) 1).trans
    ((hfix x).trans ((Finset.card_le_univ (fix x)).trans_eq (Nat.card_eq_fintype_card.symm.trans hd)))

end Erdos1160.SeedFourteen
