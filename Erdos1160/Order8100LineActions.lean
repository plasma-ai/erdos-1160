module

public import Erdos1160.FiveSquareSharedIndex
import all Erdos1160.SmallProperSylowFiveSquare
import all Erdos1160.Order1040SimpleSylow
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Fintype.BigOperators

public section

open MulAction Subgroup Finset
open scoped Pointwise

namespace Erdos1160.SeedThirteen.Order8100

variable {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 5)]

variable (G) in
local instance subgroupConj : MulAction G (Subgroup G) := MulAction.compHom _ MulAut.conj

abbrev Lines (L : Subgroup G) := orbit G L

def incident (L : Subgroup G) (x : Lines L) (S : Sylow 5 G) : Prop := x.val ≤ S.toSubgroup

omit [Finite G] [Fact (Nat.Prime 5)] in
private theorem card_five {L : Subgroup G} (hL : Nat.card L = 5) (x : Lines L) :
    Nat.card x.val = 5 := by
  obtain ⟨g, hg⟩ := x.property
  change L.map (MulAut.conj g).toMonoidHom = x.val at hg
  rw [← hg, card_map_of_injective (MulAut.conj g).injective, hL]

private theorem card_twenty_five (hG : Nat.card G = 8100) (Q : Sylow 5 G) : Nat.card Q = 25 :=
  (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 324) hG (by decide)).1

omit [Finite G] [Fact (Nat.Prime 5)] in
theorem card_lines_mul_normalizer (L : Subgroup G) :
    Nat.card (Lines L) * Nat.card (normalizer (L : Set G)) = Nat.card G := by
  have hstab : stabilizer G L = normalizer (L : Set G) := by
    ext a
    exact mem_normalizer_iff_map_conj_eq.symm
  have h := Nat.card_congr (orbitProdStabilizerEquivGroup G L)
  rwa [Nat.card_prod, hstab] at h

private theorem span_line_pair {L : Subgroup G} (hG : Nat.card G = 8100)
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
  have hd : Nat.card J ∣ 25 := (card_twenty_five hG P) ▸ card_dvd_of_le hJP
  rw [card_five hL x] at hlu
  have htest : ∀ n ∈ (25 : ℕ).divisors, 5 < n → n = 25 := by decide +kernel
  have h9 := htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hlu
  exact eq_of_le_of_card_ge hJP ((card_twenty_five hG P).trans h9.symm).le

private theorem incident_iff_normalizes {L : Subgroup G} (hG : Nat.card G = 8100) (hL : Nat.card L = 5)
    (x : Lines L) (P : Sylow 5 G) : incident L x P ↔ P.toSubgroup ≤ normalizer (x.val : Set G) := by
  constructor
  · intro h
    let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (card_twenty_five hG P)
    exact (le_centralizer_iff.mp (h.trans P.le_centralizer)).trans (centralizer_le_normalizer _)
  · intro h
    let N := normalizer (x.val : Set G)
    let U := x.val.subgroupOf N
    have hU : Nat.card U = 5 := (Nat.card_congr (subgroupOfEquivOfLe x.val.le_normalizer).toEquiv).trans (card_five hL x)
    have hle := (IsPGroup.of_card (show Nat.card U = 5 ^ 1 by simpa using hU)).le_sylow_of_normal (P.subtype h)
    exact fun g hg => hle (show (⟨g, x.val.le_normalizer hg⟩ : N) ∈ U from hg)

private theorem fixed_iff_incident {L : Subgroup G} (hG : Nat.card G = 8100) (hL : Nat.card L = 5)
    (x : Lines L) (P : Sylow 5 G) : x ∈ fixedPoints P (Lines L) ↔ incident L x P := by
  rw [incident_iff_normalizes hG hL, mem_fixedPoints]
  constructor
  · intro h g hg
    exact mem_normalizer_iff_map_conj_eq.mpr (congrArg Subtype.val (h ⟨g, hg⟩))
  · intro h g
    exact Subtype.ext (mem_normalizer_iff_map_conj_eq.mp (h g.property))

omit [Fact (Nat.Prime 5)] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exists_large_line_orbit (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 8100) :
    ∃ L : Subgroup G, Nat.card L = 5 ∧ (Nat.card (Lines L) = 18 ∨ Nat.card (Lines L) = 27) := by
  let m : ℕ := 324
  have hn : 8100 = 25 * m := rfl
  have hm : ¬ 5 ∣ m := by decide
  have hm1 : 1 < m := by decide
  have hc : ∀ r ∈ socleFactoredDivisors m, r ≡ 1 [MOD 25] → r = 1 := by decide +kernel
  have ht : ∀ i ∈ socleFactoredDivisors m, 1 < i → 275 * i ≤ 8100 → (i ≤ 32 → 8100 ∣ i.factorial) →
      (∃ b ∈ socleFactoredDivisors (m / i), 1 < b ∧ b ≡ 1 [MOD 5]) → i ∈ [18,27].toFinset := by
    decide +kernel
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P₀ : Sylow 5 G := default
  have hP (P : Sylow 5 G) : Nat.card P = 25 ∧ P.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (hG.trans hn) hm
  by_contra! hno
  have hti := card_sylow_modEq_one_of_trivial_intersections P₀ (by
    intro P Q x hx hPx hQx
    by_contra hne
    let L := P.toSubgroup ⊓ Q.toSubgroup
    let H := normalizer (L : Set G)
    have hle (T : Sylow 5 G) (hle : L ≤ T) : T.toSubgroup ≤ H := by
      let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP T).1
      exact (le_centralizer_iff.mp (hle.trans (Subgroup.le_centralizer (H := T.toSubgroup)))).trans
        (centralizer_le_normalizer _)
    have hPH := hle P inf_le_left
    have hQH := hle Q inf_le_right
    have hH : H ≠ ⊤ := by
      intro he
      let : L.Normal := normalizer_eq_top_iff.mp he
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with hb | htop
      · have hxL : x ∈ L := ⟨hPx, hQx⟩
        exact hx (Subgroup.mem_bot.mp (hb ▸ hxL))
      · have hsmall : Nat.card L ≤ Nat.card P := card_le_of_le inf_le_left
        rw [htop, card_top, hG, hn, (hP P).1] at hsmall
        omega
    have hlarge : 275 ≤ Nat.card H := by
      by_contra! h
      exact hne (sylow_five_eq_in_small_subgroup h (hP P).1 hPH hQH)
    let U := P.subtype hPH
    let V := Q.subtype hQH
    let : Nontrivial (Sylow 5 H) := ⟨⟨U, V, fun h => hne (Sylow.subtype_injective h)⟩⟩
    have hU : Nat.card U = 25 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv).trans (hP P).1
    have hu := U.card_mul_index
    rw [hU] at hu
    have hmul := H.card_mul_index
    rw [← hu, hG, hn, Nat.mul_assoc] at hmul
    have hp := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 25) hmul
    have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
      (fun he => hH (top_le_iff.mp (he ▸ H.normalCore_le)))
    have hfac := card_core_quotient_dvd_factorial H
    rw [← Subgroup.index_eq_card, hcore, Subgroup.index_bot, hG] at hfac
    have hd := ht H.index (socleFactoredDivisors_eq m ▸ Nat.mem_divisors.mpr ⟨hp ▸ dvd_mul_left _ _, by omega⟩)
      (one_lt_index_of_ne_top hH) ((Nat.mul_le_mul_right H.index hlarge).trans_eq (H.card_mul_index.trans hG))
      (fun _ => hfac) (by
        refine ⟨Nat.card (Sylow 5 H), ?_, Finite.one_lt_card, card_sylow_modEq_one 5 H⟩
        rw [socleFactoredDivisors_eq, ← hp, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
        exact Nat.mem_divisors.mpr ⟨U.card_dvd_index, U.toSubgroup.index_ne_zero_of_finite⟩)
    have h1 : Nat.card L ≠ 1 := by
      intro he
      exact hx (Subgroup.mem_bot.mp ((Subgroup.card_eq_one.mp he) ▸ (show x ∈ L from ⟨hPx,hQx⟩)))
    have h25 : Nat.card L ≠ 25 := by
      intro he
      have hLP := eq_of_le_of_card_ge (show L ≤ P.toSubgroup from inf_le_left) ((hP P).1.trans he.symm).le
      have hLQ := eq_of_le_of_card_ge (show L ≤ Q.toSubgroup from inf_le_right) ((hP Q).1.trans he.symm).le
      exact hne (Sylow.ext (hLP.symm.trans hLQ))
    have hdiv : Nat.card L ∣ 25 := (hP P).1 ▸ card_dvd_of_le (show L ≤ P.toSubgroup from inf_le_left)
    have htest : ∀ a ∈ (25 : ℕ).divisors, a ≠ 1 → a ≠ 25 → a = 5 := by decide +kernel
    have hL := htest _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) h1 h25
    have hdegree := card_lines_mul_normalizer L
    have he : Nat.card (Lines L) = H.index :=
      Nat.eq_of_mul_eq_mul_right Nat.card_pos (hdegree.trans ((Nat.mul_comm _ _).trans H.card_mul_index).symm)
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h
    · exact (hno L hL).1 (he.trans h)
    · exact (hno L hL).2 (he.trans h))
  rw [(hP P₀).1] at hti
  have he := hc _ (socleFactoredDivisors_eq m ▸ Nat.mem_divisors.mpr ⟨(hP P₀).2 ▸ P₀.card_dvd_index, by omega⟩) hti
  let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp he.le
  let : P₀.toSubgroup.Normal := P₀.normal_of_subsingleton
  have hcard := (hP P₀).1
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P₀.toSubgroup with hb | htop
  · rw [hb, card_bot] at hcard
    contradiction
  · rw [htop, card_top, hG, hn] at hcard
    omega

omit [Fact (Nat.Prime 5)] in
theorem three_card (hG : Nat.card G = 8100) (T : Sylow 3 G) : Nat.card T = 81 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (sylow_card_index_of_card_eq_prime_pow_mul T (a := 4) (k := 100) hG (by decide)).1

section
variable {A : Type*} [Group A] [Finite A] {T : Sylow 3 G} (m : A ≃* T) {L : Subgroup G}

@[expose, reducible] def lineAction (m : A ≃* T) (L : Subgroup G) : MulAction A (Lines L) :=
  MulAction.compHom _ (T.toSubgroup.subtype.comp m.toMonoidHom)


omit [Fact (Nat.Prime 5)] [Finite A] in
theorem orbit_sizes (hG : Nat.card G = 8100) (x : Lines L)
    (hd : Nat.card (Lines L) = 18 ∨ Nat.card (Lines L) = 27) :
    let _ := lineAction m L
    (Nat.card (Lines L) = 18 ∧ Nat.card (orbit A x) = 9 ∧ Nat.card (stabilizer A x) = 9) ∨
    (Nat.card (Lines L) = 27 ∧ Nat.card (orbit A x) = 27 ∧ Nat.card (stabilizer A x) = 3) := by
  let := lineAction m L
  have hprod := Nat.card_congr (orbitProdStabilizerEquivGroup A x)
  rw [Nat.card_prod, Nat.card_congr m.toEquiv, three_card hG] at hprod
  have hn := Nat.card_congr (orbitProdStabilizerEquivGroup G x.val)
  have horb : orbit G x.val = orbit G L := orbit_eq_iff.mpr x.property
  have hstab : stabilizer G x.val = normalizer (x.val : Set G) := by
    ext a
    exact mem_normalizer_iff_map_conj_eq.symm
  rw [Nat.card_prod, horb, hstab, hG] at hn
  change Nat.card (Lines L) * _ = _ at hn
  let K := stabilizer A x
  let N := normalizer (x.val : Set G)
  let f : K →* N := ((T.toSubgroup.subtype.comp m.toMonoidHom).comp K.subtype).codRestrict N fun a =>
    mem_normalizer_iff_map_conj_eq.mpr (congrArg Subtype.val a.property)
  have hi : Function.Injective f := fun a b h => Subtype.ext (m.injective (Subtype.ext (congrArg (fun q : N => (q : G)) h)))
  have hK := Subgroup.card_dvd_of_injective f hi
  change Nat.card K ∣ Nat.card (normalizer (x.val : Set G)) at hK
  change Nat.card (orbit A x) * Nat.card K = 81 at hprod
  have hdvd : Nat.card K ∣ 81 := hprod ▸ dvd_mul_left _ _
  have hle : Nat.card (orbit A x) ≤ Nat.card (Lines L) := Nat.card_le_card_of_injective _ Subtype.val_injective
  rcases hd with h | h
  · left
    rw [h] at hn hle
    have hN : Nat.card (normalizer (x.val : Set G)) = 450 := by omega
    rw [hN] at hK
    have he := (by decide +kernel : ∀ a ∈ (81 : ℕ).divisors, a ∣ 450 → a = 1 ∨ a = 3 ∨ a = 9) _
      (Nat.mem_divisors.mpr ⟨hdvd, by decide⟩) hK
    rcases he with he | he | he <;> rw [he] at hprod <;> exact ⟨h, by omega, by omega⟩
  · right
    rw [h] at hn hle
    have hN : Nat.card (normalizer (x.val : Set G)) = 300 := by omega
    rw [hN] at hK
    have he := (by decide +kernel : ∀ a ∈ (81 : ℕ).divisors, a ∣ 300 → a = 1 ∨ a = 3) _
      (Nat.mem_divisors.mpr ⟨hdvd, by decide⟩) hK
    rcases he with he | he <;> rw [he] at hprod <;> exact ⟨h, by omega, by omega⟩

omit [Finite A] in
theorem line_generator [IsSimpleGroup G] (hG : Nat.card G = 8100) (hL : Nat.card L = 5)
    (hgap : let _ := lineAction m L
            Nat.card (orbitRel.Quotient A (Lines L)) < Nat.card (Lines L) % 5) :
    ∃ a : G, orderOf a = 5 ∧ T.toSubgroup ⊔ zpowers a = ⊤ := by
  classical
  let := lineAction m L
  let P : Sylow 5 G := default
  let F := fixedPoints P (Lines L)
  let Ω := orbitRel.Quotient A (Lines L)
  have hc := P.isPGroup'.card_modEq_card_fixedPoints (Lines L)
  change Nat.card (Lines L) % 5 = Nat.card F % 5 at hc
  have hlt : Nat.card Ω < Nat.card F := lt_of_lt_of_le hgap (hc ▸ Nat.mod_le _ _)
  let f (z : F) : Ω := Quotient.mk'' z.val
  have hn : ¬ Function.Injective f := fun hi => (Nat.card_le_card_of_injective f hi).not_gt hlt
  simp only [Function.Injective, not_forall] at hn
  obtain ⟨x,y,he,hne⟩ := hn
  obtain ⟨u, hu⟩ := (Quotient.exact he : x.val ∈ orbit A y.val)
  have hspan := span_line_pair hG hL x.val y.val (fun hh => hne (Subtype.ext hh)) P
    ((fixed_iff_incident hG hL _ P).mp x.property) ((fixed_iff_incident hG hL _ P).mp y.property)
  obtain ⟨a, ha⟩ := y.val.val.isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_of_prime_card (card_five hL y.val))
  have ho : orderOf a = 5 := by rw [← Nat.card_zpowers, ha, card_five hL y.val]
  let J := T.toSubgroup ⊔ zpowers a
  have hy : y.val.val ≤ J := ha ▸ (show zpowers a ≤ J from le_sup_right)
  have hx : x.val.val ≤ J := by
    have hm := congrArg Subtype.val hu
    change y.val.val.map (MulAut.conj (m u : G)).toMonoidHom = x.val.val at hm
    rw [← hm]
    rintro _ ⟨v,hv,rfl⟩
    have ht : (m u : G) ∈ J := (show T.toSubgroup ≤ J from le_sup_left) (m u).property
    exact J.mul_mem (J.mul_mem ht (hy hv)) (J.inv_mem ht)
  have hp : P.toSubgroup ≤ J := hspan ▸ sup_le hx hy
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T (p := 3) (a := 4) (k := 100) hG (by decide)).2
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 324) hG (by decide)).2
  have hdiv := Nat.dvd_gcd (hT ▸ index_dvd_of_le (show T.toSubgroup ≤ J from le_sup_left))
    (hP ▸ index_dvd_of_le hp)
  have hle : J.index ≤ 4 := Nat.le_of_dvd (by decide) (show J.index ∣ 4 from hdiv)
  refine ⟨a, ho, ?_⟩
  by_contra hJ
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal J.normalCore).resolve_right
    (fun ht => hJ (top_le_iff.mp (ht ▸ J.normalCore_le)))
  have hdiv := J.index_normalCore_dvd_factorial_index
  rw [hcore, index_bot, hG] at hdiv
  exact (by decide : ¬ 8100 ≤ (4 : ℕ).factorial)
    ((Nat.le_of_dvd (Nat.factorial_pos _) hdiv).trans (Nat.factorial_le hle))

end
end Erdos1160.SeedThirteen.Order8100
