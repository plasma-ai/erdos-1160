module

public import Erdos1160.Order7560IndexThirtyFive
public import Erdos1160.Order2520LineGraph
import Erdos1160.Order2520OrbitCost
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.IndexNormal

@[expose] public section

open MulAction Subgroup Finset
open scoped Pointwise

namespace Erdos1160.Order7560

variable {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 3)]

variable (G) in
local instance subgroupConj : MulAction G (Subgroup G) := MulAction.compHom _ MulAut.conj

abbrev Lines (L : Subgroup G) := orbit G L

def incident (L : Subgroup G) (x : Lines L) (S : Sylow 3 G) : Prop := S.toSubgroup ≤ x.val

abbrev lineGraph (L : Subgroup G) := order2520LineGraph (incident L)

omit [Finite G] [Fact (Nat.Prime 3)] in
private theorem incident_smul {L : Subgroup G} (g : G) (x : Lines L) (P : Sylow 3 G) :
    incident L (g • x) (g • P) ↔ incident L x P := by
  change P.toSubgroup.map (MulAut.conj g).toMonoidHom ≤ x.val.map (MulAut.conj g).toMonoidHom ↔ _
  exact map_le_map_iff_of_injective (MulAut.conj g).injective

omit [Finite G] [Fact (Nat.Prime 3)] in
private theorem card_vertex {L : Subgroup G} (hL : Nat.card L = 216) (x : Lines L) :
    Nat.card x.val = 216 := by
  obtain ⟨g, hg⟩ := x.property
  change L.map (MulAut.conj g).toMonoidHom = x.val at hg
  rw [← hg, card_map_of_injective (MulAut.conj g).injective, hL]

omit [Finite G] [Fact (Nat.Prime 3)] in
private theorem card_lines_mul_normalizer (L : Subgroup G) :
    Nat.card (Lines L) * Nat.card (normalizer (L : Set G)) = Nat.card G := by
  have hstab : stabilizer G L = normalizer (L : Set G) := by
    ext a
    exact mem_normalizer_iff_map_conj_eq.symm
  have h := Nat.card_congr (orbitProdStabilizerEquivGroup G L)
  rwa [Nat.card_prod, hstab] at h

omit [Fact (Nat.Prime 3)] in
private theorem not_small [IsSimpleGroup G] (hG : Nat.card G = 7560) (H : Subgroup G) (ht : H ≠ ⊤) :
    7560 ∣ H.index.factorial := by
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    fun hh => ht (top_le_iff.mp (hh ▸ H.normalCore_le))
  have hd := H.index_normalCore_dvd_factorial_index
  rwa [hcore,index_bot,hG] at hd

omit [Fact (Nat.Prime 3)] in
private theorem maximal_vertex [IsSimpleGroup G] (hG : Nat.card G = 7560) {H J : Subgroup G}
    (hH : Nat.card H = 216) (hle : H ≤ J) (hJ : J ≠ ⊤) : H = J := by
  have hi : H.index = 35 := by rw [index_eq_card_div,hG,hH]
  have hd : J.index ∣ 35 := hi ▸ index_dvd_of_le hle
  have hj := (by decide +kernel : ∀ a ∈ (35 : ℕ).divisors, 7560 ∣ a.factorial → a = 35) _
    (Nat.mem_divisors.mpr ⟨hd,by decide⟩) (not_small hG J hJ)
  apply eq_of_le_of_card_ge hle
  have hh := J.card_mul_index.trans hG
  rw [hj] at hh
  omega

omit [Fact (Nat.Prime 3)] in
private theorem normalizer_vertex [IsSimpleGroup G] (hG : Nat.card G = 7560) {H : Subgroup G}
    (hH : Nat.card H = 216) : normalizer (H : Set G) = H := by
  apply Eq.symm
  apply maximal_vertex hG hH le_normalizer
  intro ht
  let : H.Normal := normalizer_eq_top_iff.mp ht
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with hb | hb
  · rw [hb,card_bot] at hH; contradiction
  · rw [hb,card_top,hG] at hH; contradiction

private theorem rows {L : Subgroup G} (hG : Nat.card G = 7560) (hL : Nat.card L = 216) (x : Lines L) :
    Nat.card {Q : Sylow 3 G // incident L x Q} = Nat.card (Sylow 3 x.val) := by
  let H := x.val
  have hH := card_vertex hL x
  let f (Q : {Q : Sylow 3 G // incident L x Q}) : Sylow 3 H := Q.val.subtype Q.property
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (Sylow.subtype_injective h)
  have hs : Function.Surjective f := by
    intro S
    let J := S.toSubgroup.map H.subtype
    have hJ : Nat.card J = 27 := (Nat.card_congr (equivMapOfInjective _ _ H.subtype_injective).toEquiv).symm.trans
      (sylow_card_index_of_card_eq_prime_pow_mul S (a := 3) (k := 8) hH (by decide)).1
    obtain ⟨Q,hJQ⟩ := (IsPGroup.of_card (p := 3) (n := 3) hJ).exists_le_sylow
    have he := eq_of_le_of_card_ge hJQ (((sylow_card_index_of_card_eq_prime_pow_mul Q
      (a := 3) (k := 280) hG (by decide)).1).trans hJ.symm).le
    have hle : Q.toSubgroup ≤ H := he ▸ fun a ⟨z,_,hz⟩ => hz ▸ z.property
    refine ⟨⟨Q,hle⟩,Sylow.ext ?_⟩
    change Q.toSubgroup.comap H.subtype = S.toSubgroup
    rw [← he, show J = S.toSubgroup.map H.subtype from rfl, comap_map_eq_self_of_injective H.subtype_injective]
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

private theorem flag_card {L : Subgroup G} (h3 : Nat.card (Sylow 3 G) = 70)
    {r : ℕ} (hrow : ∀ x : Lines L, Nat.card {Q : Sylow 3 G // incident L x Q} = r) (P : Sylow 3 G) :
    Nat.card (Lines L) * r = 70 * Nat.card {x : Lines L // incident L x P} := by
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


private theorem unique_block [IsSimpleGroup G] {H : Subgroup G} (hG : Nat.card G = 7560)
    (hH : Nat.card H = 216) (x y : Lines H) (hne : x ≠ y)
    (P Q : Sylow 3 G) (hx : incident H x P) (hy : incident H y P)
    (hx' : incident H x Q) (hy' : incident H y Q) : P = Q := by
  by_contra hpq
  let J := x.val ⊓ y.val
  have hPJ : P.toSubgroup ≤ J := le_inf hx hy
  have hQJ : Q.toSubgroup ≤ J := le_inf hx' hy'
  let S := P.subtype hPJ
  let : Nontrivial (Sylow 3 J) := ⟨⟨S,Q.subtype hQJ,fun h => hpq (Sylow.subtype_injective h)⟩⟩
  have hlo : 1 < Nat.card (Sylow 3 J) := Finite.one_lt_card
  have hm := card_sylow_modEq_one 3 J
  have hh := S.card_mul_index
  have hcS : Nat.card S = 27 := (Nat.card_congr (subgroupOfEquivOfLe hPJ).toEquiv).trans
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 280) hG (by decide)).1
  rw [hcS] at hh
  have hlow := Nat.le_of_dvd (Nat.pos_of_ne_zero S.toSubgroup.index_ne_zero_of_finite) S.card_dvd_index
  have hcx := card_vertex hH x
  have hcy := card_vertex hH y
  have hlt : Nat.card J < 216 := by
    apply (card_lt_of_lt (show J < x.val from lt_of_le_of_ne inf_le_left (fun he => ?_))).trans_eq hcx
    have hxy : x.val ≤ y.val := he ▸ (show J ≤ y.val from inf_le_right)
    exact hne (Subtype.ext (eq_of_le_of_card_ge hxy (hcy.trans hcx.symm).le))
  have hJ : Nat.card J = 108 := (by decide +kernel : ∀ a ∈ (216 : ℕ).divisors,
    108 ≤ a → a < 216 → a = 108) _ (Nat.mem_divisors.mpr ⟨hcx ▸
      card_dvd_of_le (show J ≤ x.val from inf_le_left),by decide⟩) (by unfold Nat.ModEq at hm; omega) hlt
  let M := normalizer (J : Set G)
  have hle (T : Subgroup G) (hc : Nat.card T = 216) (hj : J ≤ T) : T ≤ M := by
    apply (normal_subgroupOf_iff_le_normalizer hj).mp
    apply normal_of_index_eq_two
    rw [index_eq_card_div,Nat.card_congr (subgroupOfEquivOfLe hj).toEquiv,hJ,hc]
  have ht : M ≠ ⊤ := by
    intro he
    let : J.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal J with hb | hb
    · rw [hb,card_bot] at hJ; contradiction
    · rw [hb,card_top,hG] at hJ; contradiction
  exact hne (Subtype.ext ((maximal_vertex hG hcx (hle _ hcx inf_le_left) ht).trans
    (maximal_vertex hG hcy (hle _ hcy inf_le_right) ht).symm))

theorem actual_quartic_graph (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 7560) :
    ∃ H : Subgroup G, Nat.card H = 216 ∧ Nat.card (Lines H) = 35 ∧ (lineGraph H).Connected ∧
      (∀ x : Lines H, ((lineGraph H).neighborSet x).ncard = 4) ∧
      (∀ (g : G) x y, (lineGraph H).Adj (g • x) (g • y) ↔ (lineGraph H).Adj x y) ∧
      Function.Injective (MulAction.toPermHom G (Lines H)) := by
  classical
  obtain ⟨L,hL⟩ := SeedThirteen.order7560_exists_index_thirty_five G hG
  have h3 := SeedThirteen.order7560_card_sylow_three G hG
  have h35 : Nat.card (Lines L) = 35 := by
    have hh := card_lines_mul_normalizer L
    rw [normalizer_vertex hG hL,hL,hG] at hh
    omega
  let v : Lines L := ⟨L,mem_orbit_self L⟩
  let r := Nat.card {Q : Sylow 3 G // incident L v Q}
  have hrow' (x : Lines L) : Nat.card {Q : Sylow 3 G // incident L x Q} = r := by
    obtain ⟨g,hg⟩ := exists_smul_eq G v x
    exact (Nat.card_congr ((MulAction.toPerm g : Equiv.Perm (Sylow 3 G)).subtypeEquiv
      (p := incident L v) (q := incident L x) (fun Q => hg ▸ (incident_smul g v Q).symm))).symm
  have hr : r = Nat.card (Sylow 3 L) := rows hG hL v
  let S : Sylow 3 L := default
  have hS := sylow_card_index_of_card_eq_prime_pow_mul S (a := 3) (k := 8) hL (by decide)
  have h4 : r = 4 := by
    have hw := flag_card h3 hrow' (default : Sylow 3 G)
    rw [h35] at hw
    have hd : r ∣ 8 := hr ▸ hS.2 ▸ S.card_dvd_index
    have hm := card_sylow_modEq_one 3 L
    rw [← hr] at hm
    rcases (by decide +kernel : ∀ a ∈ (8 : ℕ).divisors, a ≡ 1 [MOD 3] → a = 1 ∨ a = 4) _
      (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hm with he | he <;> omega
  have hrow (x : Lines L) := (hrow' x).trans h4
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
    constructor <;> intro he <;>
      have ht : H ≠ ⊤ := fun htt => by simp [htt] at he
    · have hh := not_small hG H ht
      rw [he] at hh
      exact (by decide : ¬ 7560 ∣ (5 : ℕ).factorial) hh
    · have hh := not_small hG H ht
      rw [he] at hh
      exact (by decide : ¬ 7560 ∣ (7 : ℕ).factorial) hh
  have hconn := connected_of_transitive_order35 (lineGraph L) h35 (fun g x y => (hinv g x y).2)
    x y hy hsubidx
  let f := MulAction.toPermHom G (Lines L)
  have hfaith := (MonoidHom.ker_eq_bot_iff f).mp ((IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker).resolve_right
    (fun ht => by
      obtain ⟨g,hg⟩ := exists_smul_eq G x y
      have hk : g ∈ f.ker := ht ▸ mem_top g
      have he := congrArg (fun p : Equiv.Perm (Lines L) => p x) (MonoidHom.mem_ker.mp hk)
      exact (show (lineGraph L).Adj x y from hy).ne (he.symm.trans hg)))
  exact ⟨L,hL,h35,hconn,hd,hinv,hfaith⟩

end Erdos1160.Order7560
