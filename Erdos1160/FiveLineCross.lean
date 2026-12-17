module

public import Erdos1160.FiveLineDistance
import all Erdos1160.FiveLineDistance
import all Erdos1160.Order7200LineFlags
import all Erdos1160.PrimeSquareLineMultiplicity

/-!
# Counting paths through two orbits of subgroups of order five

Start at a line in the first orbit and choose one line of the second orbit
in each Sylow subgroup through it. Each other Sylow subgroup through a chosen
line supplies a different endpoint in the first orbit.
-/

@[expose] public section

open MulAction Subgroup
open Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.PrimeSquareLineGraph

attribute [local instance] subgroupConj
local instance crossFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

variable {G : Type} [Group G] [Finite G]

private theorem other_line {X Y : Subgroup G} (hne : X ≠ Y) (P : Sylow 5 G)
    (hx : X ≤ P.toSubgroup) (hy : Y ≤ P.toSubgroup) (x : Lines X) (Q : Sylow 5 G) :
    ∃ y : Lines Y, lineMem Y y Q ∧ x.val ≠ y.val := by
  obtain ⟨g, hg⟩ := exists_smul_eq G P Q
  subst Q
  let y : Lines Y := ⟨Y, mem_orbit_self Y⟩
  by_cases h : x.val = (g • y).val
  · have hxy : X ∈ orbit G Y := by
      obtain ⟨a, ha⟩ := x.property
      refine ⟨a⁻¹ * g, ?_⟩
      change x.val = g • Y at h
      change a • X = x.val at ha
      change (a⁻¹ * g) • Y = X
      rw [mul_smul, ← h, ← ha, inv_smul_smul]
    let v : Lines Y := ⟨X, hxy⟩
    refine ⟨g • v, (lineMem_smul g v P).mpr hx, fun he => hne ?_⟩
    exact congrArg Subtype.val ((MulAction.toPerm g : Equiv.Perm (Lines Y)).injective
      (Subtype.ext (he.symm.trans h)))
  · exact ⟨g • y, (lineMem_smul g y P).mpr hy, h⟩

private theorem span_two (size : ∀ Q : Sylow 5 G, Nat.card Q = 5 ^ 2)
    {X Y : Subgroup G} (hx : Nat.card X = 5) (hy : Nat.card Y = 5) (hne : X ≠ Y)
    (P : Sylow 5 G) (hxp : X ≤ P.toSubgroup) (hyp : Y ≤ P.toSubgroup) :
    X ⊔ Y = P.toSubgroup := by
  let J := X ⊔ Y
  have hJP : J ≤ P.toSubgroup := sup_le hxp hyp
  have hlt : X < J := lt_of_le_of_ne le_sup_left fun h => by
    have hle : Y ≤ X := h ▸ (show Y ≤ J from le_sup_right)
    exact hne (eq_of_le_of_card_ge hle (hx.trans hy.symm).le).symm
  have hlu := card_lt_of_lt hlt
  have hd : Nat.card J ∣ 5 ^ 2 := (size P) ▸ card_dvd_of_le hJP
  rw [hx] at hlu
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hd
  apply eq_of_le_of_card_ge hJP
  rw [size]
  rw [he] at hlu ⊢
  interval_cases i <;> first | decide | exact absurd hlu (by decide)

set_option maxHeartbeats 3000000 in
theorem cross_bound [IsSimpleGroup G] (hg : Nat.card G < 36000) (h11 : ¬ 11 ∣ Nat.card G)
    (h5 : 25 ∣ Nat.card G) (h125 : ¬ 125 ∣ Nat.card G)
    (size : ∀ Q : Sylow 5 G, Nat.card Q = 5 ^ 2)
    {X Y : Subgroup G} (hx : Nat.card X = 5) (hy : Nat.card Y = 5) (hne : X ≠ Y)
    (P : Sylow 5 G) (hxp : X ≤ P.toSubgroup) (hyp : Y ≤ P.toSubgroup) :
    Nat.card (Sylow 5 (normalizer (X : Set G))) *
      (Nat.card (Sylow 5 (normalizer (Y : Set G))) - 1) ≤ Nat.card (Lines X) := by
  classical
  let x : Lines X := ⟨X, mem_orbit_self X⟩
  let A := {Q : Sylow 5 G // lineMem X x Q}
  choose y hy' using fun a : A => other_line hne P hxp hyp x a.val
  let B (a : A) := {Q : Sylow 5 G // lineMem Y (y a) Q}
  let base (a : A) : B a := ⟨a.val, (hy' a).1⟩
  let I (a : A) := {b : B a // b ≠ base a}
  choose z hz using fun (a : A) (b : I a) => other_line hne.symm P hyp hxp (y a) b.val.val
  have hspan (a : A) := span_two size hx (card_line hy (y a)) (hy' a).2 a.val
    a.property (hy' a).1
  have hspan' (a : A) (b : I a) := span_two size (card_line hy (y a)) (card_line hx (z a b))
    (hz a b).2 b.val.val b.val.property (hz a b).1
  have hnear {U V : Subgroup G} (Q : Sylow 5 G) (hu : U ≤ Q.toSubgroup)
      (hv : V ≤ Q.toSubgroup) : U ≤ centralizer (V : Set G) := by
    let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (size Q)
    exact hu.trans (le_centralizer_iff.mp (hv.trans Q.le_centralizer))
  have hfar (a : A) (b : I a) : ¬ X ≤ centralizer ((z a b).val : Set G) := by
    intro h
    have hc : a.val.toSubgroup ≤ centralizer ((z a b).val : Set G) := by
      rw [← hspan]
      exact sup_le h (hnear b.val.val b.val.property (hz a b).1)
    have hm := (lineMem_iff_normalizes size hx (z a b) a.val).mpr
      (hc.trans (centralizer_le_normalizer _))
    apply b.property
    apply Subtype.ext
    exact Sylow.ext ((hspan' a b).symm.trans
      (span_two size (card_line hy (y a)) (card_line hx (z a b)) (hz a b).2 a.val (hy' a).1 hm))
  let f (t : Sigma I) := z t.1 t.2
  have hi : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ (he : z a b = z c d)
    have he' : (y a).val = (y c).val := by
      apply common_line hg h11 h5 h125 X (z a b).val _ _ hx (card_line hx _) (card_line hy _)
        (card_line hy _) (hfar a b) (hnear a.val a.property (hy' a).1)
        (hnear b.val.val (hz a b).1 b.val.property) (hnear c.val c.property (hy' c).1)
      rw [he]
      exact hnear d.val.val (hz c d).1 d.val.property
    have hac : a = c := by
      apply Subtype.ext
      apply Sylow.ext
      rw [← hspan, ← hspan c, he']
    subst c
    have hbd : b = d := by
      apply Subtype.ext
      apply Subtype.ext
      apply Sylow.ext
      rw [← hspan', ← hspan' a d, he]
    rw [hbd]
  have hI (a : A) : Nat.card (I a) = Nat.card (Sylow 5 (normalizer (Y : Set G))) - 1 := by
    have h := Set.ncard_compl ({base a} : Set (B a))
    rw [Set.ncard_singleton] at h
    exact h.trans (congrArg (· - 1) (row_card P hyp size rfl (y a)))
  have hA : Nat.card A = Nat.card (Sylow 5 (normalizer (X : Set G))) := row_card P hxp size rfl x
  have h := Nat.card_le_card_of_injective f hi
  let := Fintype.ofFinite A
  let := fun a : A => Fintype.ofFinite (I a)
  rw [Nat.card_eq_fintype_card (α := Sigma I), Fintype.card_sigma] at h
  simp only [← Nat.card_eq_fintype_card, hI, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    hA] at h
  exact h

end Erdos1160.PrimeSquareLineGraph
