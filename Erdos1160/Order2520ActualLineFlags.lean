module

public import Erdos1160.Order2520SharedLine
public import Erdos1160.Order2520LineGraph
public import Erdos1160.Order2520OrbitCost
import Erdos1160.Order1440SharedThreeFiber
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.IndexNormal

/-!
# The actual Sylow-three flags and the quartic action
-/

@[expose] public section

open MulAction Subgroup Finset
open scoped Pointwise

namespace Erdos1160.Order2520

variable {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 3)]

variable (G) in
local instance subgroupConj : MulAction G (Subgroup G) := MulAction.compHom _ MulAut.conj

abbrev Lines (L : Subgroup G) := orbit G L

def incident (L : Subgroup G) (x : Lines L) (S : Sylow 3 G) : Prop := x.val ≤ S.toSubgroup

abbrev lineGraph (L : Subgroup G) := order2520LineGraph (incident L)

omit [Finite G] [Fact (Nat.Prime 3)] in
private theorem incident_smul {L : Subgroup G} (g : G) (x : Lines L) (P : Sylow 3 G) :
    incident L (g • x) (g • P) ↔ incident L x P := by
  change x.val.map (MulAut.conj g).toMonoidHom ≤ P.toSubgroup.map (MulAut.conj g).toMonoidHom ↔ _
  exact map_le_map_iff_of_injective (MulAut.conj g).injective

omit [Finite G] [Fact (Nat.Prime 3)] in
private theorem card_three {L : Subgroup G} (hL : Nat.card L = 3) (x : Lines L) :
    Nat.card x.val = 3 := by
  obtain ⟨g, hg⟩ := x.property
  change L.map (MulAut.conj g).toMonoidHom = x.val at hg
  rw [← hg, card_map_of_injective (MulAut.conj g).injective, hL]

private theorem card_nine (hG : Nat.card G = 2520) (Q : Sylow 3 G) : Nat.card Q = 9 :=
  (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 280) hG (by decide)).1

omit [Finite G] [Fact (Nat.Prime 3)] in
private theorem card_lines_mul_normalizer (L : Subgroup G) :
    Nat.card (Lines L) * Nat.card (normalizer (L : Set G)) = Nat.card G := by
  have hstab : stabilizer G L = normalizer (L : Set G) := by
    ext a
    exact mem_normalizer_iff_map_conj_eq.symm
  have h := Nat.card_congr (orbitProdStabilizerEquivGroup G L)
  rwa [Nat.card_prod, hstab] at h

private theorem overgroups_card {L : Subgroup G} (P : Sylow 3 G) (hLP : L ≤ P.toSubgroup)
    (hG : Nat.card G = 2520) :
    Nat.card {Q : Sylow 3 G // L ≤ Q.toSubgroup} = Nat.card (Sylow 3 (normalizer (L : Set G))) := by
  let N := normalizer (L : Set G)
  have hle (Q : Sylow 3 G) (h : L ≤ Q.toSubgroup) : Q.toSubgroup ≤ N := by
    let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (card_nine hG Q)
    exact (le_centralizer_iff.mp (h.trans Q.le_centralizer)).trans (centralizer_le_normalizer _)
  let x₀ : Lines L := ⟨L, mem_orbit_self L⟩
  let f (Q : {Q : Sylow 3 G // incident L x₀ Q}) : Sylow 3 N :=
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

private theorem row_card {L : Subgroup G} (P : Sylow 3 G) (hLP : L ≤ P.toSubgroup)
    (hG : Nat.card G = 2520) (h4 : Nat.card (Sylow 3 (normalizer (L : Set G))) = 4)
    (x : Lines L) : Nat.card {Q : Sylow 3 G // incident L x Q} = 4 := by
  let x₀ : Lines L := ⟨L, mem_orbit_self L⟩
  obtain ⟨g, hg⟩ := exists_smul_eq G x₀ x
  let e := (MulAction.toPerm g : Equiv.Perm (Sylow 3 G)).subtypeEquiv
    (p := incident L x₀) (q := incident L x) (fun Q => hg ▸ (incident_smul g x₀ Q).symm)
  exact (Nat.card_congr e).symm.trans ((overgroups_card P hLP hG).trans h4)

private theorem flag_card {L : Subgroup G} (h3 : Nat.card (Sylow 3 G) = 70)
    (hrow : ∀ x : Lines L, Nat.card {Q : Sylow 3 G // incident L x Q} = 4) (P : Sylow 3 G) :
    Nat.card (Lines L) * 4 = 70 * Nat.card {x : Lines L // incident L x P} := by
  classical
  let _ : Fintype (Sylow 3 G) := Fintype.ofFinite _
  let _ : Fintype (Lines L) := Fintype.ofFinite _
  let swap : (Σ x : Lines L, {Q : Sylow 3 G // incident L x Q}) ≃
      (Σ Q : Sylow 3 G, {x : Lines L // incident L x Q}) :=
    ⟨fun s => ⟨s.2.val, s.1, s.2.property⟩, fun s => ⟨s.2.val, s.1, s.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hcol (Q : Sylow 3 G) : Nat.card {x : Lines L // incident L x Q} =
      Nat.card {x : Lines L // incident L x P} := by
    obtain ⟨g, hg⟩ := exists_smul_eq G Q P
    exact Nat.card_congr ((MulAction.toPerm g : Equiv.Perm (Lines L)).subtypeEquiv
      (p := fun x => incident L x Q) (q := fun x => incident L x P)
      fun x => hg ▸ (incident_smul g x Q).symm)
  have h := Nat.card_congr swap
  rw [Nat.card_sigma, Nat.card_sigma] at h
  simpa only [hrow, hcol, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id,
    ← Nat.card_eq_fintype_card, h3] using h

private theorem unique_block {L : Subgroup G} (hG : Nat.card G = 2520)
    (hL : Nat.card L = 3) (x y : Lines L) (hne : x ≠ y)
    (P Q : Sylow 3 G) (hx : incident L x P) (hy : incident L y P)
    (hx' : incident L x Q) (hy' : incident L y Q) : P = Q := by
  let J := x.val ⊔ y.val
  have hJP : J ≤ P.toSubgroup := sup_le hx hy
  have hJQ : J ≤ Q.toSubgroup := sup_le hx' hy'
  have hlt : x.val < J := lt_of_le_of_ne le_sup_left fun h => by
    have hle : y.val ≤ x.val := h ▸ (show y.val ≤ J from le_sup_right)
    have he := eq_of_le_of_card_ge hle ((card_three hL x).trans (card_three hL y).symm).le
    exact hne (Subtype.ext he.symm)
  have hlu := card_lt_of_lt hlt
  have hd : Nat.card J ∣ 9 := (card_nine hG P) ▸ card_dvd_of_le hJP
  rw [card_three hL x] at hlu
  have htest : ∀ n ∈ (9 : ℕ).divisors, 3 < n → n = 9 := by decide +kernel
  have h9 := htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hlu
  exact Sylow.ext ((eq_of_le_of_card_ge hJP ((card_nine hG P).trans h9.symm).le).symm.trans
    (eq_of_le_of_card_ge hJQ ((card_nine hG Q).trans h9.symm).le))

omit [Finite G] [Fact (Nat.Prime 3)] in
private theorem normalizer_card_conj {L : Subgroup G} (x : Lines L) :
    Nat.card (normalizer (x.val : Set G)) = Nat.card (normalizer (L : Set G)) := by
  obtain ⟨g, hg⟩ := x.property
  change L.map (MulAut.conj g).toMonoidHom = x.val at hg
  rw [← hg, ← Subgroup.map_equiv_normalizer_eq L (MulAut.conj g), card_map_of_injective (MulAut.conj g).injective]

private theorem exclude_normalizer36 {L : Subgroup G} (hG : Nat.card G = 2520)
    (h3 : Nat.card (Sylow 3 G) = 70) (hL : Nat.card L = 3) (P : Sylow 3 G) (hLP : L ≤ P.toSubgroup)
    (hrows : Nat.card (Sylow 3 (normalizer (L : Set G))) = 4)
    (h36 : Nat.card (normalizer (L : Set G)) = 36) : False := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Finite (Subgroup P) := Finite.of_injective (fun H : Subgroup P => (H : Set P)) SetLike.coe_injective
  have hX := card_lines_mul_normalizer L
  rw [h36, hG] at hX
  have hcol := flag_card h3 (row_card P hLP hG hrows) P
  have hX70 : Nat.card (Lines L) = 70 := by omega
  rw [hX70] at hcol
  let F := {x : Lines L // incident L x P}
  let T := {K : Subgroup P // Nat.card K = 3}
  have hf4 : Nat.card F = 4 := by
    change 70 * 4 = 70 * Nat.card F at hcol
    exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 70) hcol).symm
  let f (x : F) : T := ⟨x.val.val.subgroupOf P.toSubgroup,
    (Nat.card_congr (subgroupOfEquivOfLe x.property).toEquiv).trans (card_three hL x.val)⟩
  have hfi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    have hh := congrArg (fun t : T => t.val.map P.toSubgroup.subtype) h
    change (x.val.val.subgroupOf P.toSubgroup).map P.toSubgroup.subtype =
      (y.val.val.subgroupOf P.toSubgroup).map P.toSubgroup.subtype at hh
    rwa [map_subgroupOf_eq_of_le x.property, map_subgroupOf_eq_of_le y.property] at hh
  have ht4 : Nat.card T ≤ 4 := card_order_three_family_le_four (card_nine hG P)
    (fun k : T => k.val) (fun k => k.property) Subtype.val_injective
  have hfs := ((Nat.bijective_iff_injective_and_card f).2 ⟨hfi,
    (Nat.card_le_card_of_injective f hfi).antisymm (ht4.trans_eq hf4.symm)⟩).2
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 36 := by
    have h := N.card_mul_index
    rw [← P.card_eq_index_normalizer, h3, hG] at h
    omega
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (by rw [hN]; decide)
  let u := P.toSubgroup.normalizerMonoidHom a
  have hau : Function.Involutive u := fun z => by
    have hsq : a*a = 1 := by rw [← pow_two, ← ha, pow_orderOf_eq_one]
    exact congrArg (fun e : MulAut P => e z) (show u * u = 1 from
      (map_mul P.toSubgroup.normalizerMonoidHom a a).symm.trans
        ((congrArg P.toSubgroup.normalizerMonoidHom hsq).trans (map_one _)))
  obtain ⟨K, hK, hu⟩ := involutive_preserves_three_line (card_nine hG P) u hau
  obtain ⟨x, hx⟩ := hfs ⟨K, hK⟩
  have hxK : x.val.val.subgroupOf P.toSubgroup = K := congrArg (fun j : T => j.val) hx
  have hsub : K.map P.toSubgroup.subtype = x.val.val := hxK ▸ map_subgroupOf_eq_of_le x.property
  let N' := normalizer (x.val.val : Set G)
  have haN' : (a : G) ∈ N' := by
    apply mem_normalizer_iff_map_conj_eq.mpr
    rw [← hsub, Subgroup.map_map]
    change K.map ((MulAut.conj (a : G)).toMonoidHom.comp P.toSubgroup.subtype) = _
    rw [← show P.toSubgroup.subtype.comp u.toMonoidHom =
      (MulAut.conj (a : G)).toMonoidHom.comp P.toSubgroup.subtype from rfl, ← Subgroup.map_map, hu]
  have hPN' : P.toSubgroup ≤ N' := by
    let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (card_nine hG P)
    exact (le_centralizer_iff.mp (x.property.trans P.le_centralizer)).trans (centralizer_le_normalizer _)
  let S := P.subtype hPN'
  have hN' : Nat.card N' = 36 := (normalizer_card_conj x.val).trans h36
  have hs4 : Nat.card (Sylow 3 N') = 4 :=
    (overgroups_card P x.property hG).symm.trans (row_card P hLP hG hrows x.val)
  have hodd : Nat.card (normalizer (S : Set N')) = 9 := by
    have h := (normalizer (S : Set N')).card_mul_index
    rw [← S.card_eq_index_normalizer, hs4, hN'] at h
    omega
  let a' : N' := ⟨a.val, haN'⟩
  have haS : a' ∈ normalizer (S : Set N') := by
    change a' ∈ normalizer ((P.toSubgroup.subgroupOf N' : Subgroup N') : Set N')
    rw [← subgroupOf_normalizer_eq hPN']
    exact a.property
  have hd := (normalizer (S : Set N')).orderOf_dvd_natCard haS
  have he : orderOf a' = 2 := (Subgroup.orderOf_coe a').symm.trans ((Subgroup.orderOf_coe a).trans ha)
  rw [he, hodd] at hd
  exact (by decide : ¬ 2 ∣ 9) hd

/-- The conjugates of an actual shared line give the connected quartic action
on 35 vertices, with adjacency defined by containment in a common Sylow three. -/
theorem actual_quartic_graph [IsSimpleGroup G] (hG : Nat.card G = 2520)
    (h3 : Nat.card (Sylow 3 G) = 70) (hidx : ∀ H : Subgroup G, H.index ≠ 7)
    (hp : ∀ L : Subgroup G, Nat.card L = 3 →
      ¬ 5 ∣ Nat.card (normalizer (L : Set G)) ∧ ¬ 7 ∣ Nat.card (normalizer (L : Set G))) :
    ∃ L : Subgroup G, Nat.card L = 3 ∧ Nat.card (normalizer (L : Set G)) = 72 ∧
      Nat.card (Lines L) = 35 ∧ (lineGraph L).Connected ∧
      (∀ x : Lines L, ((lineGraph L).neighborSet x).ncard = 4) ∧
      (∀ (g : G) x y, (lineGraph L).Adj (g • x) (g • y) ↔ (lineGraph L).Adj x y) ∧
      Function.Injective (MulAction.toPermHom G (Lines L)) := by
  classical
  obtain ⟨P,Q,L,hPQ,hL,hLP,hLQ⟩ := order2520_exists_shared_line hG h3
  obtain ⟨hcase, h4⟩ := order2520_shared_line_normalizer hG hPQ L hLP hLQ (hp L hL).1 (hp L hL).2
  have h72 := hcase.resolve_left (exclude_normalizer36 hG h3 hL P hLP h4)
  have hX := card_lines_mul_normalizer L
  rw [h72,hG] at hX
  have h35 : Nat.card (Lines L) = 35 := by omega
  have hrow := row_card P hLP hG h4
  have hcol (S : Sylow 3 G) : Nat.card {x : Lines L // incident L x S} = 2 := by
    have hh := flag_card h3 hrow S
    rw [h35] at hh
    omega
  have htwo (S : Sylow 3 G) (x : Lines L) (hx : incident L x S) :
      ∃! y, y ≠ x ∧ incident L y S := by
    obtain ⟨y, hy, uniq⟩ := (Nat.card_eq_two_iff' (⟨x,hx⟩ : {z : Lines L // incident L z S})).1 (hcol S)
    refine ⟨y.val, ⟨fun h => hy (Subtype.ext h), y.property⟩, fun z hz => ?_⟩
    exact congrArg Subtype.val (uniq ⟨z,hz.2⟩ (fun he => hz.1 (congrArg Subtype.val he)))
  have hd (x : Lines L) : ((lineGraph L).neighborSet x).ncard = 4 := by
    obtain ⟨e⟩ := order2520_incident_blocks_equiv (incident L) htwo (unique_block hG hL) x
    exact (Nat.card_congr e).symm.trans (hrow x)
  have hinv (g : G) (x y : Lines L) : (lineGraph L).Adj (g • x) (g • y) ↔ (lineGraph L).Adj x y := by
    change (_ ≠ _ ∧ ∃ S, _ ∧ _) ↔ (_ ≠ _ ∧ ∃ S, _ ∧ _)
    refine and_congr ((MulAction.toPerm g).injective.ne_iff) ⟨?_, ?_⟩
    · rintro ⟨S, hx, hy⟩
      obtain ⟨T, rfl⟩ := (MulAction.toPerm g : Equiv.Perm (Sylow 3 G)).surjective S
      exact ⟨T, (incident_smul g x T).1 hx, (incident_smul g y T).1 hy⟩
    · rintro ⟨S, hx, hy⟩
      exact ⟨g • S, (incident_smul g x S).2 hx, (incident_smul g y S).2 hy⟩
  let x : Lines L := ⟨L, mem_orbit_self L⟩
  obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (show 0 < ((lineGraph L).neighborSet x).ncard by rw [hd]; decide)
  have hsubidx (H : Subgroup G) : H.index ≠ 5 ∧ H.index ≠ 7 := by
    refine ⟨fun h => ?_, hidx H⟩
    have hproper : H ≠ ⊤ := fun he => by simp [he] at h
    have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
      fun ht => hproper (top_le_iff.mp (ht ▸ H.normalCore_le))
    have hdiv := H.index_normalCore_dvd_factorial_index
    rw [hcore, index_bot, hG, h] at hdiv
    exact (by decide : ¬ 2520 ∣ (5 : ℕ).factorial) hdiv
  have hconn := connected_of_transitive_order35 (lineGraph L) h35 (fun g x y => (hinv g x y).2)
    x y hy hsubidx
  let f := MulAction.toPermHom G (Lines L)
  have hfaith := (MonoidHom.ker_eq_bot_iff f).mp ((IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker).resolve_right
    (fun ht => by
      obtain ⟨g,hg⟩ := exists_smul_eq G x y
      have hk : g ∈ f.ker := ht ▸ mem_top g
      have he := congrArg (fun p : Equiv.Perm (Lines L) => p x) (MonoidHom.mem_ker.mp hk)
      exact (show (lineGraph L).Adj x y from hy).ne (he.symm.trans hg)))
  exact ⟨L,hL,h72,h35,hconn,hd,hinv,hfaith⟩

end Erdos1160.Order2520
