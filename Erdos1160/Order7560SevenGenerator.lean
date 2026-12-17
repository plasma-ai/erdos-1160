module

public import Erdos1160.Order7560MarkedQuartic
import all Erdos1160.Order7560ThreeSylow
import all Erdos1160.Order7560QuarticFlags
import all Erdos1160.TwiceOddOrderCount
import Erdos1160.Order840Sylow
import Erdos1160.OrderThreeHundredFifteen

@[expose] public section
open Subgroup MulAction
namespace Erdos1160.Order7560

private theorem mem_normal_of_order_coprime_index {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (x : G) (hc : (orderOf x).Coprime K.index) : x ∈ K := by
  let f := QuotientGroup.mk' K
  have h := Nat.dvd_gcd (orderOf_map_dvd f x) (orderOf_dvd_natCard (f x))
  rw [← index_eq_card,hc.gcd_eq_one] at h
  exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h))

private theorem commute_normal_prime {G : Type*} [Group G] [Finite G] {p q : ℕ}
    [Fact q.Prime] (K : Subgroup G) [K.Normal] (hK : Nat.card K = p)
    (x y : G) (hx : orderOf x = p) (hy : orderOf y = q) (hc : p.Coprime K.index)
    (ht : ∀ a ∈ p.divisors, p ≡ a [MOD q] → a = p) : Commute x y := by
  have hxK := mem_normal_of_order_coprime_index K x (hx.symm ▸ hc)
  let D := zpowers y
  have hD : Nat.card D = q := (Nat.card_zpowers _).trans hy
  have hp := IsPGroup.of_card (p := q) (n := 1) (by simpa using hD)
  have hle := SeedThirteen.centralizes_of_fixed_divisor K D hp (by rw [K.normalizer_eq_top]; exact le_top)
    (hK.symm ▸ ht)
  exact hle (mem_zpowers y) x hxK

private theorem commute840 (G : FiniteGrp.{0}) (hG : Nat.card G = 840) (x y : G)
    (hx : orderOf x = 5) (hy : orderOf y = 7) : Commute x y := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rcases order840_normal_five_or_seven G hG with ⟨K,_,hk⟩ | ⟨K,_,hk⟩
  · exact commute_normal_prime K hk x y hx hy (by rw [index_eq_card_div,hG,hk]; decide) (by decide +kernel)
  · exact (commute_normal_prime K hk y x hy hx (by rw [index_eq_card_div,hG,hk]; decide) (by decide +kernel)).symm

private theorem commute315 {G : Type} [Group G] [Finite G] (hG : Nat.card G = 315)
    (x y : G) (hx : orderOf x = 5) (hy : orderOf y = 7) : Commute x y := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨K,_,hk⟩ := exists_normal_seven_of_card_three_hundred_fifteen hG
  exact (commute_normal_prime K hk y x hy hx (by rw [index_eq_card_div,hG,hk]; decide) (by decide +kernel)).symm

private theorem commute630 {G : Type} [Group G] [Finite G] (hG : Nat.card G = 630)
    (x y : G) (hx : orderOf x = 5) (hy : orderOf y = 7) : Commute x y := by
  obtain ⟨K,hK,_⟩ := twice_odd_split (k := 315) (by decide) hG
  have hi : K.index = 2 := by rw [index_eq_card_div,hG,hK]
  let : K.Normal := normal_of_index_eq_two hi
  have hxK := mem_normal_of_order_coprime_index K x (by rw [hx,hi]; decide)
  have hyK := mem_normal_of_order_coprime_index K y (by rw [hy,hi]; decide)
  exact congrArg Subtype.val (commute315 hK ⟨x,hxK⟩ ⟨y,hyK⟩
    (by rwa [← orderOf_coe]) (by rwa [← orderOf_coe])).eq

private theorem commute_divisor840 {G : Type} [Group G] [Finite G] (hd : Nat.card G ∣ 840)
    (x y : G) (hx : orderOf x = 5) (hy : orderOf y = 7) : Commute x y := by
  obtain ⟨k,hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! h
    obtain rfl : k = 0 := by omega
    simp at hk
  let : NeZero k := ⟨hkpos.ne'⟩
  let A := Multiplicative (ZMod k)
  let E := FiniteGrp.of (G × A)
  have hE : Nat.card E = 840 := by
    change Nat.card (G × A) = 840
    rw [Nat.card_prod,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod,hk]
  let f := MonoidHom.inl G A
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have hc := commute840 E hE (f x) (f y) ((orderOf_injective f hi x).trans hx) ((orderOf_injective f hi y).trans hy)
  exact hi (by simp only [map_mul]; exact hc.eq)

private theorem commute_in_proper {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 7560) (J : Subgroup G) (hJ : J ≠ ⊤) (x y : J)
    (hx : orderOf x = 5) (hy : orderOf y = 7) : Commute x y := by
  have hf := not_small hG J hJ
  have he := J.card_mul_index.trans hG
  have hi : J.index = 7560 / Nat.card J := by rw [← he,Nat.mul_div_cancel_left _ Nat.card_pos]
  have h5 : 5 ∣ Nat.card J := hx ▸ orderOf_dvd_natCard x
  have h7 : 7 ∣ Nat.card J := hy ▸ orderOf_dvd_natCard y
  have hidx : 8 < J.index := by
    by_contra! hh
    exact (by decide : ¬ 7560 ∣ (8 : ℕ).factorial) (hf.trans (Nat.factorial_dvd_factorial hh))
  rw [hi] at hidx
  have hc := (by decide +kernel : ∀ a ∈ (7560 : ℕ).divisors, 8 < 7560/a → 5 ∣ a → 7 ∣ a →
    a ∣ 840 ∨ a = 315 ∨ a = 630) _ (Nat.mem_divisors.mpr ⟨hG ▸ J.card_subgroup_dvd_card,by decide⟩) hidx h5 h7
  rcases hc with h | h | h
  · exact commute_divisor840 h x y hx hy
  · exact commute315 h x y hx hy
  · exact commute630 h x y hx hy

theorem exists_seven_generator (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 7560) :
    ∃ z t : G, orderOf z = 7 ∧ zpowers z ⊔ zpowers t = ⊤ := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 (by rw [hG]; decide)
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [hG]; decide)
  let M := centralizer ({z} : Set G)
  have hm : M ≠ ⊤ := by
    intro hh
    have hzC := centralizer_eq_top_iff_subset.mp hh (Set.mem_singleton z)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G) with hb | ht
    · change z ∈ center G at hzC
      rw [hb,mem_bot] at hzC
      rw [hzC,orderOf_one] at hz
      contradiction
    · let : IsMulCommutative G := (center_eq_top_iff.mp ht)
      let : CommGroup G := { (inferInstance : Group G) with mul_comm := isMulCommutative_iff.mp inferInstance }
      have hprime : (Nat.card G).Prime := IsSimpleGroup.prime_card
      rw [hG] at hprime
      exact (hprime.eq_one_or_self_of_dvd 2 (by decide)).elim (by decide) (by decide)
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal M.normalCore).resolve_right
    (fun he => hm (top_le_iff.mp (he ▸ M.normalCore_le)))
  have hex : ∃ t : G, orderOf t = 5 ∧ t ∉ M := by
    by_contra! hh
    have hv' : v ∈ M.normalCore := fun g => hh _ (((MulAut.conj g).orderOf_eq v).trans hv)
    rw [hcore,mem_bot] at hv'
    rw [hv',orderOf_one] at hv
    contradiction
  obtain ⟨t,ht,htM⟩ := hex
  refine ⟨z,t,hz,?_⟩
  let J := zpowers z ⊔ zpowers t
  by_contra h
  have hjt : t ∈ J := (show zpowers t ≤ J from le_sup_right) (mem_zpowers t)
  have hjz : z ∈ J := (show zpowers z ≤ J from le_sup_left) (mem_zpowers z)
  have hc := commute_in_proper hG J h (⟨t,hjt⟩ : J) (⟨z,hjz⟩ : J)
    (by rwa [← orderOf_coe]) (by rwa [← orderOf_coe])
  exact htM (by rintro a (rfl : a = z); exact congrArg Subtype.val hc.symm.eq)

theorem simple_count_le : gWith (fun G => IsSimpleGroup G) 7560 ≤ 2822326781995470563573760 :=
  simple_count_of_seven_generator fun G hs hG => @exists_seven_generator G hs hG

end Erdos1160.Order7560

/--
info: 'Erdos1160.Order7560.simple_count_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order7560.simple_count_le
