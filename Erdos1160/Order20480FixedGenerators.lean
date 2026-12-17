module

public import Erdos1160.OrderFiveOrbitCentralizer
import all Erdos1160.OrderThreeHundredTwentyCentralizer

/-! # Generators over the fixed subgroup of a five-rotation on 2048 points -/

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.Order20480

variable {G : Type*} [Group G]

abbrev Fixed (a : MulAut G) := FixedPoints.subgroup (zpowers a) G

def adjoinOrbit (a : MulAut G) (H : Subgroup G) (x : G) : Subgroup G :=
  H ⊔ closure (orbit (zpowers a) x)

private theorem stable_adjoin (a : MulAut G) (H : Subgroup G) (x : G)
    (hH : ∀ (b : zpowers a) (y : G), y ∈ H → (b : MulAut G) y ∈ H) :
    ∀ (b : zpowers a) (y : G), y ∈ adjoinOrbit a H x → (b : MulAut G) y ∈ adjoinOrbit a H x := by
  intro b
  change adjoinOrbit a H x ≤ (adjoinOrbit a H x).comap (b : MulAut G).toMonoidHom
  apply sup_le
  · intro y hy
    exact (show H ≤ adjoinOrbit a H x from le_sup_left) (hH b y hy)
  · apply (closure_le _).mpr
    intro y hy
    obtain ⟨z,rfl⟩ := mem_orbit_iff.mp hy
    exact (show closure (orbit (zpowers a) x) ≤ adjoinOrbit a H x from le_sup_right)
      (subset_closure (mem_orbit_iff.mpr ⟨b*z,rfl⟩))

private theorem stable_fixed (a : MulAut G) (b : zpowers a) (y : G) (hy : y ∈ Fixed a) :
    (b : MulAut G) y ∈ Fixed a := by
  rw [show (b : MulAut G) y = y from hy b]
  exact hy

private theorem lt_adjoin (a : MulAut G) (H : Subgroup G) (x : G) (hx : x ∉ H) :
    H < adjoinOrbit a H x := lt_of_le_of_ne le_sup_left fun he => hx (he ▸
      (show closure (orbit (zpowers a) x) ≤ adjoinOrbit a H x from le_sup_right)
        (subset_closure (mem_orbit_self x)))

theorem five_orbit_range [Finite G] (a : MulAut G) (x : G) :
    orbit (zpowers a) x = Set.range (fun i : ℕ => (a ^ i) x) := by
  classical
  let : Finite (MulAut G) := Finite.of_injective (fun f : MulAut G => (f : G → G)) DFunLike.coe_injective
  ext y
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨n,_,hn⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp b.property)
    exact ⟨n,DFunLike.congr_fun hn x⟩
  · rintro ⟨n,rfl⟩
    exact mem_orbit_iff.mpr ⟨⟨a^n,(zpowers a).pow_mem (mem_zpowers a) _⟩,rfl⟩

variable [Finite G]

private theorem stable_card (hg : Nat.card G = 2048) (a : MulAut G) (ha : orderOf a = 5)
    (H : Subgroup G) (hle : Fixed a ≤ H)
    (hs : ∀ (b : zpowers a) (y : G), y ∈ H → (b : MulAut G) y ∈ H) :
    Nat.card H = 8 ∨ Nat.card H = 128 ∨ Nat.card H = 2048 := by
  let A := zpowers a
  let U : SubMulAction A G := ⟨H,fun b y hy => hs b y hy⟩
  let e : fixedPoints A U ≃ Fixed a := {
    toFun x := ⟨x.val.val,fun b => congrArg Subtype.val (x.property b)⟩
    invFun x := ⟨⟨x.val,hle x.property⟩,fun b => Subtype.ext (x.property b)⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hA : IsPGroup 5 A := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers,ha,pow_one])
  have h1 := hA.card_modEq_card_fixedPoints U
  have h2 := hA.card_modEq_card_fixedPoints G
  rw [Nat.card_congr e] at h1
  change Nat.card H ≡ Nat.card (Fixed a) [MOD 5] at h1
  change Nat.card G ≡ Nat.card (Fixed a) [MOD 5] at h2
  have hc : ∀ d ∈ (2048 : ℕ).divisors, d ≡ 2048 [MOD 5] → d = 8 ∨ d = 128 ∨ d = 2048 := by
    decide +kernel
  exact hc _ (Nat.mem_divisors.mpr ⟨hg ▸ H.card_subgroup_dvd_card,by decide⟩) (hg ▸ h1.trans h2.symm)

theorem fixed_card_cases (hg : Nat.card G = 2048) (a : MulAut G) (ha : orderOf a = 5) :
    Nat.card (Fixed a) = 8 ∨ Nat.card (Fixed a) = 128 := by
  rcases stable_card hg a ha (Fixed a) le_rfl (stable_fixed a) with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have ht := (Fixed a).eq_top_of_card_eq (h.trans hg.symm)
    have he : a = 1 := MulEquiv.ext fun x =>
      (mem_orderFiveFixedSubgroup_iff a x).mp (show x ∈ Fixed a from ht ▸ mem_top x)
    simp [he] at ha

theorem one_orbit (hg : Nat.card G = 2048) (a : MulAut G) (ha : orderOf a = 5)
    (hF : Nat.card (Fixed a) = 128) (x : G) (hx : x ∉ Fixed a) :
    adjoinOrbit a (Fixed a) x = ⊤ := by
  have hl := card_lt_of_lt (lt_adjoin a (Fixed a) x hx)
  rcases stable_card hg a ha (adjoinOrbit a (Fixed a) x) le_sup_left (stable_adjoin a _ x (stable_fixed a)) with h | h | h
  · omega
  · omega
  · exact (adjoinOrbit a (Fixed a) x).eq_top_of_card_eq (h.trans hg.symm)

theorem two_orbits (hg : Nat.card G = 2048) (a : MulAut G) (ha : orderOf a = 5)
    (hF : Nat.card (Fixed a) = 8) :
    ∃ x y : G, adjoinOrbit a (adjoinOrbit a (Fixed a) x) y = ⊤ := by
  have hne : Fixed a ≠ ⊤ := by intro he; rw [he,card_top,hg] at hF; contradiction
  obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne)
  let H := adjoinOrbit a (Fixed a) x
  have hle : Fixed a ≤ H := le_sup_left
  by_cases hh : H = ⊤
  · refine ⟨x,1,?_⟩
    change adjoinOrbit a H 1 = ⊤
    rw [adjoinOrbit,hh,top_sup_eq]
  have hl := card_lt_of_lt (lt_adjoin a (Fixed a) x hx)
  have hH := stable_card hg a ha H hle (stable_adjoin a _ x (stable_fixed a))
  have h128 : Nat.card H = 128 := by
    rcases hH with h | h | h
    · change Nat.card (Fixed a) < Nat.card H at hl
      omega
    · exact h
    · exact (hh (H.eq_top_of_card_eq (h.trans hg.symm))).elim
  obtain ⟨y,_,hy⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hh)
  have hlt := card_lt_of_lt (lt_adjoin a H y hy)
  obtain h | h | h := stable_card hg a ha (adjoinOrbit a H y) (hle.trans le_sup_left)
    (stable_adjoin a H y (stable_adjoin a _ x (stable_fixed a)))
  · omega
  · omega
  · exact ⟨x,y,(adjoinOrbit a H y).eq_top_of_card_eq (h.trans hg.symm)⟩

end Erdos1160.Order20480
