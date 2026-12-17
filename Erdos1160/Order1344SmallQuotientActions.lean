module

public import Erdos1160.Order1344SevenClosure
public import Erdos1160.GroupExtensionRank
public import Erdos1160.NormalThreeRankCount

/-!
# Action counts for groups of order dividing six
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem isCyclic_of_card_dvd_prime {W : Type*} [Group W] [Finite W]
    {p : ℕ} (hp : p.Prime) (hW : Nat.card W ∣ p) : IsCyclic W := by
  rcases (Nat.dvd_prime hp).mp hW with h | h
  · let : Subsingleton W := (Nat.card_eq_one_iff_unique.mp h).1
    infer_instance
  · let : Fact p.Prime := ⟨hp⟩
    exact isCyclic_of_prime_card h

private theorem card_sylow_of_card_dvd_six_dvd_prime {W : Type*} [Group W] [Finite W]
    {p : ℕ} [Fact p.Prime] (P : Sylow p W) (hW : Nat.card W ∣ 6)
    (hp : p = 2 ∨ p = 3) : Nat.card P ∣ p := by
  obtain ⟨d, hd⟩ := P.isPGroup'.exists_card_eq
  have hv := P.toSubgroup.card_subgroup_dvd_card.trans hW
  rw [hd] at hv ⊢
  cases d with
  | zero => simp
  | succ d =>
    cases d with
    | zero => simp
    | succ d =>
      have hbad : p ^ 2 ∣ 6 :=
        (pow_dvd_pow p (by omega : 2 ≤ d + 1 + 1)).trans hv
      rcases hp with rfl | rfl
      · exact ((by decide : ¬ 2 ^ 2 ∣ 6) hbad).elim
      · exact ((by decide : ¬ 3 ^ 2 ∣ 6) hbad).elim

private theorem card_cube_roots_le_three_of_card_dvd_six {A : Type*} [Group A] [Finite A]
    (hA : Nat.card A ∣ 6) : Nat.card {a : A // a ^ 3 = 1} ≤ 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 A := default
  have hp : Nat.card P ∣ 3 :=
    card_sylow_of_card_dvd_six_dvd_prime P hA (Or.inr rfl)
  have hidx : P.index ∣ 6 :=
    P.index_dvd_card.trans hA
  have hcop : P.index.Coprime 3 :=
    ((Nat.prime_three.coprime_iff_not_dvd).mpr P.not_dvd_index).symm
  have hidx' : P.index ∣ 2 := hcop.dvd_of_dvd_mul_left (show P.index ∣ 3 * 2 from hidx)
  have hcnt := P.card_dvd_index.trans hidx'
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hcnt
  have hm := card_sylow_modEq_one 3 A
  change Nat.card (Sylow 3 A) % 3 = 1 at hm
  have hone : Nat.card (Sylow 3 A) = 1 := by omega
  let : Subsingleton (Sylow 3 A) := Finite.card_le_one_iff_subsingleton.mp hone.le
  have hmem (a : A) (ha : a ^ 3 = 1) : a ∈ (P : Subgroup A) := by
    have horder : orderOf a ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr ha
    have hz : IsPGroup 3 (zpowers a) := by
      rcases (Nat.dvd_prime Nat.prime_three).mp horder with h | h
      · apply IsPGroup.of_card (n := 0)
        simpa only [Nat.card_zpowers, pow_zero] using h
      · apply IsPGroup.of_card (n := 1)
        simpa only [Nat.card_zpowers, pow_one] using h
    obtain ⟨R, hR⟩ := hz.exists_le_sylow
    rw [Subsingleton.elim R P] at hR
    exact hR (mem_zpowers a)
  let e : {a : A // a ^ 3 = 1} → P := fun a => ⟨a, hmem a a.property⟩
  have hinj : Function.Injective e :=
    fun a b h => Subtype.ext (congrArg (fun a : P => (a : A)) h)
  exact (Nat.card_le_card_of_injective e hinj).trans (Nat.le_of_dvd (by decide) hp)

/-- Homomorphisms into a group of order dividing six are determined by
at most six images of the Sylow two generator and three of the Sylow three generator. -/
theorem card_hom_le_eighteen_of_card_dvd_six {R A : Type*} [Group R] [Finite R]
    [Group A] [Finite A] (hR : Nat.card R ∣ 6) (hA : Nat.card A ∣ 6) :
    Nat.card (R →* A) ≤ 18 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 2 R := default
  let S : Sylow 3 R := default
  have hP := card_sylow_of_card_dvd_six_dvd_prime P hR (Or.inl rfl)
  have hS := card_sylow_of_card_dvd_six_dvd_prime S hR (Or.inr rfl)
  let : IsCyclic P := isCyclic_of_card_dvd_prime Nat.prime_two hP
  let : IsCyclic S := isCyclic_of_card_dvd_prime Nat.prime_three hS
  have hgen : (P : Subgroup R) ⊔ (S : Subgroup R) = ⊤ := by
    let T := (P : Subgroup R) ⊔ (S : Subgroup R)
    apply T.eq_top_of_card_eq
    have hd := T.card_subgroup_dvd_card
    have htwo (hp : 2 ∣ Nat.card R) : 2 ∣ Nat.card T :=
      (P.dvd_card_of_dvd_card hp).trans (card_dvd_of_le (show (P : Subgroup R) ≤ T from le_sup_left))
    have hthree (hp : 3 ∣ Nat.card R) : 3 ∣ Nat.card T :=
      (S.dvd_card_of_dvd_card hp).trans (card_dvd_of_le (show (S : Subgroup R) ≤ T from le_sup_right))
    have htest : ∀ i j : Fin 7, i.val ∣ 6 → j.val ∣ i.val → (2 ∣ i.val → 2 ∣ j.val) →
        (3 ∣ i.val → 3 ∣ j.val) → i.val = j.val := by decide +kernel
    exact (htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hR)⟩
      ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) (hd.trans hR))⟩ hR hd htwo hthree).symm
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := P)
  obtain ⟨y, hy⟩ := IsCyclic.exists_generator (α := S)
  have hy3 : (y : R) ^ 3 = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [Subgroup.orderOf_coe]
    exact (orderOf_dvd_natCard y).trans hS
  let encode (f : R →* A) : A × {a : A // a ^ 3 = 1} :=
    ⟨f x, ⟨f y, by rw [← map_pow, hy3, map_one]⟩⟩
  have hinj : Function.Injective encode := by
    intro f g h
    have hxfg := congrArg Prod.fst h
    have hyfg := congrArg (fun z => z.2.val) h
    change f x = g x at hxfg
    change f y = g y at hyfg
    refine MonoidHom.eq_of_eqOn_dense (s := (P : Set R) ∪ (S : Set R)) ?_ ?_
    · apply top_unique
      rw [← hgen]
      exact sup_le (fun _ hp => subset_closure (Or.inl hp))
        (fun _ hs => subset_closure (Or.inr hs))
    · rintro z (hz | hz)
      · obtain ⟨k, hk⟩ := hx ⟨z, hz⟩
        have he : (x : R) ^ k = z := congrArg Subtype.val hk
        change f z = g z
        rw [← he, map_zpow, map_zpow, hxfg]
      · obtain ⟨k, hk⟩ := hy ⟨z, hz⟩
        have he : (y : R) ^ k = z := congrArg Subtype.val hk
        change f z = g z
        rw [← he, map_zpow, map_zpow, hyfg]
  exact (Nat.card_le_card_of_injective encode hinj).trans
    (by
      rw [Nat.card_prod]
      exact Nat.mul_le_mul (Nat.le_of_dvd (by decide) hA)
        (card_cube_roots_le_three_of_card_dvd_six hA))

/-- Killing a fixed Sylow seven subgroup at order 336 leaves at most
eighteen actions on a group of order dividing six. -/
theorem card_hom_kill_seven_three_hundred_thirty_six_le {Q A : Type*}
    [Group Q] [Finite Q] [Group A] [Finite A] [Fact (Nat.Prime 7)]
    (P : Sylow 7 Q) (hQ : Nat.card Q = 336) (hc : Nat.card (Sylow 7 Q) = 8)
    (hA : Nat.card A ∣ 6) :
    Nat.card {f : Q →* A // (P : Subgroup Q) ≤ f.ker} ≤ 18 := by
  let C := normalClosure (P : Set Q)
  let : Finite ((Q ⧸ C) →* A) := Finite.of_injective
    (fun f : (Q ⧸ C) →* A => (f : (Q ⧸ C) → A)) DFunLike.coe_injective
  let lift (f : {f : Q →* A // (P : Subgroup Q) ≤ f.ker}) : (Q ⧸ C) →* A :=
    QuotientGroup.lift C f.val (normalClosure_le_normal f.property)
  have hinj : Function.Injective lift := by
    intro f g h
    apply Subtype.ext
    ext q
    exact DFunLike.congr_fun h (QuotientGroup.mk' C q)
  exact (Nat.card_le_card_of_injective lift hinj).trans
    (card_hom_le_eighteen_of_card_dvd_six
      (card_quotient_normalClosure_sylow_seven_dvd P (m := 6) hQ (by decide) hc) hA)

/-- Killing a fixed Sylow seven subgroup at order 168 leaves a cyclic
quotient and at most one generator image to choose. -/
theorem card_hom_kill_seven_one_hundred_sixty_eight_le {Q A : Type*}
    [Group Q] [Finite Q] [Group A] [Finite A] [Fact (Nat.Prime 7)]
    (P : Sylow 7 Q) (hQ : Nat.card Q = 168) (hc : Nat.card (Sylow 7 Q) = 8) :
    Nat.card {f : Q →* A // (P : Subgroup Q) ≤ f.ker} ≤ Nat.card A := by
  let C := normalClosure (P : Set Q)
  have hdiv : Nat.card (Q ⧸ C) ∣ 3 :=
    card_quotient_normalClosure_sylow_seven_dvd P (m := 3) hQ (by decide) hc
  let : IsCyclic (Q ⧸ C) := isCyclic_of_card_dvd_prime Nat.prime_three hdiv
  let : Finite ((Q ⧸ C) →* A) := Finite.of_injective
    (fun f : (Q ⧸ C) →* A => (f : (Q ⧸ C) → A)) DFunLike.coe_injective
  let lift (f : {f : Q →* A // (P : Subgroup Q) ≤ f.ker}) : (Q ⧸ C) →* A :=
    QuotientGroup.lift C f.val (normalClosure_le_normal f.property)
  have hinj : Function.Injective lift := by
    intro f g h
    apply Subtype.ext
    ext q
    exact DFunLike.congr_fun h (QuotientGroup.mk' C q)
  have : Nat.card (Q ⧸ C →* A) ≤ Nat.card A :=
    (card_monoidHom_le_card_pow_rank (Q ⧸ C) A).trans
      (by
        simpa only [pow_one] using
          (Nat.pow_le_pow_right (Nat.card_pos (α := A))
            (rank_le_one_of_isCyclic (G := Q ⧸ C))))
  exact (Nat.card_le_card_of_injective lift hinj).trans this

end Erdos1160

/-- info: 'Erdos1160.card_hom_kill_seven_three_hundred_thirty_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_hom_kill_seven_three_hundred_thirty_six_le
