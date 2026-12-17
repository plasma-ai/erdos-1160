module

public import Erdos1160.PrimeSylowInvolutionModel
public import Erdos1160.Order6888FourSubgroup
import all Erdos1160.Order1040SimpleSylow
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.SmallProperSylowFiveSquare
import Mathlib.GroupTheory.IndexNormal

public section

open Equiv Subgroup

namespace Erdos1160

private theorem sup_sylow_mover_top {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p)
    (hsmall : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H < p * (p + 1))
    (t : G) (ht : t ∉ normalizer (P : Set G)) : P.toSubgroup ⊔ zpowers t = ⊤ := by
  let H := P.toSubgroup ⊔ zpowers t
  by_contra hne
  have hPH : P.toSubgroup ≤ H := le_sup_left
  let R := P.subtype hPH
  have hR : Nat.card R = p := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hprod := R.card_mul_index
  rw [hR] at hprod
  have hi : R.index < p + 1 := by
    by_contra! h
    exact (hsmall H hne).not_ge ((Nat.mul_le_mul_left p h).trans_eq hprod)
  have hnum := (Nat.le_of_dvd (Nat.pos_of_ne_zero R.toSubgroup.index_ne_zero_of_finite)
    R.card_dvd_index).trans (Nat.le_of_lt_succ hi)
  have hm := card_sylow_modEq_one p H
  have hp := (Fact.out : p.Prime).one_lt
  change Nat.card (Sylow p H) % p = 1 % p at hm
  rw [Nat.mod_eq_of_lt hp] at hm
  have hone : Nat.card (Sylow p H) = 1 := by
    rcases lt_or_eq_of_le hnum with h | h
    · rwa [Nat.mod_eq_of_lt h] at hm
    · rw [h, Nat.mod_self] at hm
      contradiction
  let : Subsingleton (Sylow p H) := Finite.card_le_one_iff_subsingleton.mp hone.le
  let : R.toSubgroup.Normal := R.normal_of_subsingleton
  have htop : (normalizer (P : Set G)).subgroupOf H = ⊤ :=
    (subgroupOf_normalizer_eq hPH).trans R.toSubgroup.normalizer_eq_top
  have hH : t ∈ H := (show zpowers t ≤ H from le_sup_right) (mem_zpowers _)
  have hn : (⟨t, hH⟩ : H) ∈ (normalizer (P : Set G)).subgroupOf H := htop ▸ mem_top _
  exact ht hn

private theorem four_subgroup_and_mover {G : Type*} [Group G] [Finite G]
    (hg : Nat.card G = 6888) (M : Subgroup G) (hm : Nat.card M = 164) :
    ∃ X : Subgroup G, Nat.card X = 4 ∧ X ≤ M ∧ ∃ t ∈ normalizer (X : Set G), t ∉ M := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q : Sylow 2 M := default
  let X := Q.toSubgroup.map M.subtype
  have hQ : Nat.card Q = 4 := by rw [Q.card_eq_multiplicity, hm]; decide +kernel
  have hX : Nat.card X = 4 := (Subgroup.card_map_of_injective M.subtype_injective).trans hQ
  have hXM : X ≤ M := by rintro _ ⟨q, _, rfl⟩; exact q.property
  obtain ⟨S, hXS⟩ := (IsPGroup.of_card (show Nat.card X = 2 ^ 2 from hX)).exists_le_sylow
  have hS : Nat.card S = 8 := by rw [S.card_eq_multiplicity, hg]; decide +kernel
  have hX' : Nat.card (X.subgroupOf S.toSubgroup) = 4 :=
    (Nat.card_congr (subgroupOfEquivOfLe hXS).toEquiv).trans hX
  have hi : (X.subgroupOf S.toSubgroup).index = 2 := by
    have hh := (X.subgroupOf S.toSubgroup).card_mul_index
    rw [hX', hS] at hh
    omega
  have hn := (normal_subgroupOf_iff_le_normalizer hXS).mp (normal_of_index_eq_two hi)
  have hsM : ¬ S.toSubgroup ≤ M := by
    intro hle
    have hd := Subgroup.card_dvd_of_le hle
    rw [hS, hm] at hd
    exact (by decide : ¬8 ∣ 164) hd
  obtain ⟨t, ht, htm⟩ := IsConcreteLE.not_le_iff_exists.mp hsM
  exact ⟨X, hX, hXM, t, hn ht, htm⟩

theorem gWith_order6888_simple_le : gWith (fun G => IsSimpleGroup G) 6888 ≤ 24961276182528000 := by
  classical
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  let c := order6888Translation
  apply order6888_simple_count_of_marked_cover c order6888Translation_order
  intro G hG hs
  let P : Sylow 41 G := default
  have hinfo (Q : Sylow 41 G) : Nat.card Q = 41 ∧ Q.index = 168 := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 168)
      (by simpa only [pow_one] using hG) (by decide)
  have hproper : P.toSubgroup ≠ ⊤ := by
    apply order1040_sylow_proper
    rw [(hinfo P).1, hG]
    decide
  have hd := (hinfo P).2 ▸ P.card_dvd_index
  have htest : ∀ d ∈ Nat.divisors 168, d ≡ 1 [MOD 41] → d = 1 ∨ d = 42 := by decide +kernel
  have hcount := (htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩)
    (card_sylow_modEq_one 41 G)).resolve_left (order1040_sylow_count_ne_one P (hinfo P).1 hproper)
  have hm : Nat.card (normalizer (P : Set G)) = 164 := by
    have hh := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hcount, hG] at hh
    omega
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 41 (by rw [(hinfo P).1])
  have hz' : orderOf (z : G) = 41 := (Subgroup.orderOf_coe z).trans hz
  have hzP : zpowers (z : G) = P.toSubgroup := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', (hinfo P).1]
  obtain ⟨X, hx, hXM, t, ht, htM⟩ := four_subgroup_and_mover hG _ hm
  have hgen := sup_sylow_mover_top P (hinfo P).1
    (card_lt_of_factorial_index_bound (k := 4) (by rw [hG]; decide) (by rw [hG]; decide)) t htM
  let u := MulAction.toPermHom G (Sylow 41 G)
  have hu : Function.Injective u := simple_sylow_action_injective (fun Q => (hinfo Q).1)
    (by rw [hcount]; decide)
  let e : Sylow 41 G ≃ Fin 42 := (Finite.equivFin _).trans (finCongr hcount)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hf : Function.Injective f := e.permCongrHom.injective.comp hu
  have htype := cycleType_order_prime_on_succ (f z) ((orderOf_injective f hf (z : G)).trans hz')
  obtain ⟨a, ha⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr (htype.trans order6888Translation_cycleType.symm))
  let F := (e.trans a).permCongrHom.toMonoidHom.comp u
  have hF : Function.Injective F := (e.trans a).permCongrHom.injective.comp hu
  have hzF : F z = c := ha
  have hPF : P.toSubgroup.map F = zpowers c := by rw [← hzP, MonoidHom.map_zpowers, hzF]
  have hXN : X.map F ≤ normalizer (zpowers c : Set (Perm (Fin 42))) :=
    hPF ▸ (Subgroup.map_mono hXM).trans (Subgroup.le_normalizer_map F)
  obtain ⟨y, hy, hcycle, hY⟩ := order6888_four_subgroup_generator (X.map F)
    ((Subgroup.card_map_of_injective hF).trans hx) hXN
  have ht' : F t ∈ normalizer ((X.map F) : Set (Perm (Fin 42))) :=
    Subgroup.le_normalizer_map F (Subgroup.mem_map_of_mem F ht)
  refine ⟨y, hXN hy, hcycle, F t, hY ▸ ht', ?_⟩
  have himg : F.range = zpowers c ⊔ zpowers (F t) := by
    rw [← Subgroup.map_top, ← hgen, Subgroup.map_sup, hPF, MonoidHom.map_zpowers]
  exact ⟨(MonoidHom.ofInjective hF).trans (MulEquiv.subgroupCongr himg)⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_order6888_simple_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order6888_simple_le
