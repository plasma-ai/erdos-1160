module

public import Erdos1160.FiveLineFlags
public import Erdos1160.SharedFiveSmallNormalizer
import all Erdos1160.Order7200LineFlags
import Mathlib.GroupTheory.Perm.Centralizer

@[expose] public section

open Subgroup MulAction Equiv
open scoped Pointwise
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.SeedFourteen

attribute [local instance] subgroupConj
local instance order14400SixteenPrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem false_of_order14400_sixteen_lines {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 14400) (P Q : Sylow 5 G) (hne : P ≠ Q)
    (hL : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 5)
    (hd : Nat.card (Lines (P.toSubgroup ⊓ Q.toSubgroup)) = 16)
    (hr : Nat.card (Sylow 5 (normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) : Set G))) = 6)
    (hc : Nat.card (Sylow 5 G) = 96) : False := by
  classical
  let L := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (L : Set G)
  let C := centralizer (L : Set G)
  let := Fintype.ofFinite (Lines L)
  have hP (S : Sylow 5 G) : Nat.card S = 25 := (sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 576) hG (by decide)).1
  have hH := card_lines_mul_normalizer L
  rw [hd,hG] at hH
  change 16 * Nat.card H = 14400 at hH
  change Nat.card L = 5 at hL
  have hHC : Nat.card H = 900 := by omega
  let f := MulAction.toPermHom G (Lines L)
  have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker).resolve_right (by
      intro ht
      have hsub : Subsingleton (Lines L) := ⟨fun x y => by
        obtain ⟨g,hg⟩ := exists_smul_eq G x y
        have he : f g = 1 := MonoidHom.mem_ker.mp (ht ▸ mem_top _)
        exact (congrArg (fun σ : Perm (Lines L) => σ x) he).symm.trans hg⟩
      have hh := Finite.card_le_one_iff_subsingleton.mpr hsub
      change Nat.card (Lines L) = 16 at hd
      omega))
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := L) 5 (by rw [hL])
  let u : G := v.val
  have hu : orderOf u = 5 := (Subgroup.orderOf_coe v).trans hv
  have hpow : zpowers u = L := eq_of_le_of_card_ge (zpowers_le.mpr v.property) (by rw [Nat.card_zpowers,hu,hL])
  let x : Lines L := ⟨L,mem_orbit_self L⟩
  have hux : f u x = x := Subtype.ext (mem_normalizer_iff_map_conj_eq.mp (L.le_normalizer v.property))
  have huniq (y : Lines L) (hy : f u y = y) : y = x := by
    have hmem : u ∈ normalizer (y.val : Set G) := mem_normalizer_iff_map_conj_eq.mpr (congrArg Subtype.val hy)
    have hle : L ≤ normalizer (y.val : Set G) := hpow.ge.trans (zpowers_le.mpr hmem)
    obtain ⟨S,hxs,hys⟩ := (PrimeSquareLineGraph.five_line_le_normalizer_iff hP hL x y).mp hle
    have hh := PrimeSquareLineGraph.five_line_flag_count hP S hxs hd hr
    rw [hc] at hh
    let Z := {w : Lines L // w.val ≤ S.toSubgroup}
    change 16 * 6 = 96 * Nat.card Z at hh
    have hZ : Nat.card Z = 1 := by omega
    let : Subsingleton Z := Finite.card_le_one_iff_subsingleton.mp hZ.le
    exact congrArg Subtype.val (Subsingleton.elim (⟨y,hys⟩ : Z) ⟨x,hxs⟩)
  let : Unique (Function.fixedPoints (f u)) := ⟨⟨⟨x,hux⟩⟩,fun z => Subtype.ext (huniq z.val z.property)⟩
  have hfixed := (f u).card_fixedPoints
  have ht := Perm.cycleType_of_pow_prime_eq_one (show (f u)^5=1 by rw [← map_pow,← hu,pow_orderOf_eq_one,map_one])
  rw [Fintype.card_unique,ht,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card,hd] at hfixed
  have hnum : (f u).cycleType.card = 3 := by omega
  have hce : Nat.card (centralizer ({f u} : Set (Perm (Lines L)))) = 750 := by
    rw [Perm.nat_card_centralizer,← Nat.card_eq_fintype_card,hd,ht,hnum]
    decide +kernel
  have hmap : C.map f ≤ centralizer ({f u} : Set (Perm (Lines L))) := by
    rintro _ ⟨g,hg,rfl⟩
    apply mem_centralizer_singleton_iff.mpr
    exact ((map_mul f _ _).symm.trans ((congrArg f (mem_centralizer_iff.mp hg u v.property).symm).trans (map_mul f _ _)))
  have h750 := card_dvd_of_le hmap
  rw [card_map_of_injective hf,hce] at h750
  have h900 : Nat.card C ∣ 900 := hHC ▸ card_dvd_of_le (show C ≤ H from centralizer_le_normalizer _)
  have h150 : Nat.card C ∣ 150 := Nat.dvd_gcd h750 h900
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP P)
  let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP Q)
  have hPC : P.toSubgroup ≤ C := le_centralizer_iff.mp ((show L ≤ P.toSubgroup from inf_le_left).trans P.le_centralizer)
  have hQC : Q.toSubgroup ≤ C := le_centralizer_iff.mp ((show L ≤ Q.toSubgroup from inf_le_right).trans Q.le_centralizer)
  exact false_of_two_sylow_five_small_overgroup (hP P) hne C hPC hQC
    (Or.inl ⟨h150.trans (by decide),(Nat.le_of_dvd (by decide) h150).trans_lt (by decide)⟩)

end Erdos1160.SeedFourteen
