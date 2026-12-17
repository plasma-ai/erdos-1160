module

public import Erdos1160.OddSylowCentralizingInvolution
import all Erdos1160.Order1040SylowFixedPoints

@[expose] public section

open Subgroup MulAction

namespace Erdos1160

/-- A prime dividing an element centralizer yields a prime Sylow subgroup
centralized by that element whenever the Sylow subgroups have prime order. -/
theorem not_dvd_element_centralizer_of_prime_sylow {G : Type*} [Group G] [Finite G]
    {p c : ℕ} [Fact p.Prime] (hP : ∀ P : Sylow p G, Nat.card P = p)
    (hC : ∀ P : Sylow p G, Nat.card (centralizer (P : Set G)) = c)
    (x : G) (hx : ¬orderOf x ∣ c) : ¬p ∣ Nat.card (centralizer ({x} : Set G)) := by
  intro hd
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({x} : Set G)) p hd
  let R := zpowers (z : G)
  have hR : Nat.card R = p := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe z).trans hz)
  have hpow : IsPGroup p R := IsPGroup.of_card (n := 1) (by simpa using hR)
  obtain ⟨P,hRP⟩ := hpow.exists_le_sylow
  have hpeq : R = P.toSubgroup := eq_of_le_of_card_ge hRP (by rw [hR,hP P])
  have hmem : x ∈ centralizer (P : Set G) := by
    rw [← P.coe_coe,← hpeq]
    change x ∈ centralizer (zpowers (z : G) : Set G)
    rw [zpowers_eq_closure,centralizer_closure]
    exact mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp z.property).symm
  exact hx (hC P ▸ (centralizer (P : Set G)).orderOf_dvd_natCard hmem)

/-- A prime-order subgroup commuting with t acts on the Sylow subgroups fixed
by t. If none of their normalizers contains that prime, its action is free. -/
theorem dvd_card_fixedBy_of_centralizing_prime_sylow {G : Type} [Group G] [Finite G]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (P : Sylow p G) (hP : Nat.card P = p)
    (t : G) (hc : t ∈ centralizer (P : Set G))
    (hfree : ∀ Q : Sylow q G, ¬p ∣ Nat.card (normalizer (Q : Set G))) :
    p ∣ Nat.card (fixedBy (Sylow q G) t) := by
  let F := fixedBy (Sylow q G) t
  let : MulAction P F :=
    { smul := fun a z => ⟨(a.val : G) • z.val, mem_fixedBy.mpr (by
        have he := mem_centralizer_iff.mp hc a.val a.property
        change t • (a.val • z.val) = a.val • z.val
        rw [← mul_smul,← he,mul_smul,mem_fixedBy.mp z.property])⟩
      one_smul := fun z => Subtype.ext (one_smul G z.val)
      mul_smul := fun a b z => Subtype.ext (mul_smul a.val b.val z.val) }
  by_contra h
  obtain ⟨z,hz⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card F h
  have hPN : P.toSubgroup ≤ normalizer (z.val : Set G) := by
    intro a ha
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : F => v.val) ((mem_fixedPoints.mp hz) (⟨a,ha⟩ : P))
  exact hfree z.val (hP ▸ card_dvd_of_le hPN)

end Erdos1160
