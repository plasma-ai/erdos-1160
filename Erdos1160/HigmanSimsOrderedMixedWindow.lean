module

public import Erdos1160.HigmanSimsOrderedMixedBudget
public import Erdos1160.HigmanSimsOffCriticalBinary
public import Erdos1160.HigmanSimsSecondRadix
import all Erdos1160.HigmanSimsRawBreadthPairs

/-!
# A constant breadth threshold on the triangular complement
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- A binary profile whose exact ordered-site cost fits its breadth and pivot credits. -/
structure SimsOrderedMixedWindow (P : SimsOuterProfile m d c) : Prop where
  cutoff : 3 ≤ c
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  binarySecond : ∀ j, P.radixExponent 2 j = 1
  heightBound : 1024 ≤ m-d
  lower : 19*(m-d) ≤ 10*d
  upper : 10*d ≤ 21*(m-d)
  budget :
    let z := m-d
    let r := P.layout.layerSize 2
    (r+Nat.card P.sites.Mixed)*(z-r)+(P.coreSize+1)*P.higherPairs+4*z^2 ≤
      z*r+(d-P.coreSize).choose 2*P.totalBreadth

private theorem ordered_positive_cost {r s F H T B z : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hB : 0 ≤ B) (hz : 0 ≤ z) (hn : r+H=z)
    (hsmall : 512*(s+2) ≤ z) (hss : s*(s+1) ≤ 2*r+4*(s+2))
    (hfan : 3*F ≤ 2*(s+1)*(r+s+2)) (hh : H ≤ s*B) (ht : 2*T ≤ H^2) :
    (r+F)*H+(s+1)*T ≤ (27/20)*z^2*B := by
  have hsu : s*(s+1) ≤ 2*r+z/128 := by linarith only [hsmall,hss]
  have hsr : r+s+2 ≤ r+z/512 := by linarith only [hsmall]
  have hprod := mul_le_mul hsu hsr (by linarith only [hr,hs])
    (by linarith only [hr,hz])
  have hfan' := mul_le_mul_of_nonneg_right hfan hs
  have hrz := mul_le_mul_of_nonneg_right (show r ≤ z by linarith only [hH,hn]) hz
  have hfs : 3*F*s ≤ 4*r^2+z^2/32 := by
    nlinarith only [hprod,hfan',hrz,sq_nonneg z]
  have hrs := mul_le_mul (show s ≤ z/512 by linarith only [hsmall])
    (show r ≤ z by linarith only [hn,hH]) hr (by linarith only [hz])
  have hlast := mul_le_mul_of_nonneg_right hsu hH
  have hHz := mul_le_mul_of_nonneg_right (show H ≤ z by linarith only [hr,hn]) hz
  have hrtri : 4*r^2/3+r*H ≤ 4*z^2/3 := by
    rw [← hn]
    nlinarith only [mul_nonneg hr hH,sq_nonneg H]
  have hcoef : (r+F)*s+(s+1)*s*H/2 ≤ (27/20)*z^2 := by
    nlinarith only [hfs,hrs,hlast,hHz,hrtri,sq_nonneg z]
  have hfirst := mul_le_mul_of_nonneg_left hh (add_nonneg hr hF)
  have hh' := mul_le_mul_of_nonneg_right hh hH
  have htail := mul_le_mul_of_nonneg_left (show 2*T ≤ s*B*H by nlinarith only [ht,hh'])
    (show 0 ≤ s+1 by linarith only [hs])
  nlinarith only [hfirst,htail,mul_le_mul_of_nonneg_right hcoef hB]

private theorem ordered_reserve {d r s H B z : ℕ} (hz : 1048576 ≤ z) (hr : r+H=z)
    (hlo : 19*z ≤ 10*d) (hsmall : 512*(s+2) ≤ z) (hh : H ≤ s*B)
    (hb : 7 ≤ B ∨ (199*z ≤ 100*d ∧ 5 ≤ B)) :
    (27/20:ℝ)*(z:ℝ)^2*B+4*(z:ℝ)^2 ≤ (z:ℝ)*r+((d-s).choose 2:ℕ)*B := by
  have hz' : (1048576:ℝ) ≤ z := by exact_mod_cast hz
  have hz₀ : (0:ℝ) ≤ z := by positivity
  have hr₀ : (0:ℝ) ≤ r := by positivity
  have hB₀ : (0:ℝ) ≤ B := by positivity
  have hlow : 19*(z:ℝ) ≤ 10*d := by exact_mod_cast hlo
  have hs' : 512*((s:ℝ)+2) ≤ z := by exact_mod_cast hsmall
  have hsd : s ≤ d := by omega
  have hQ (a : ℝ) (ha : 1 ≤ a*(z:ℝ)) (h : a*z ≤ (d:ℝ)-s) :
      a*z*(a*z-1) ≤ 2*((d-s).choose 2 : ℕ) := by
    have hprod := mul_le_mul h (sub_le_sub_right h 1) (sub_nonneg.mpr ha) (by linarith only [h,ha])
    rw [Nat.cast_choose_two,Nat.cast_sub hsd]
    nlinarith only [hprod]
  have hbig := mul_nonneg (sub_nonneg.mpr hz') hz₀
  have hu : (9/5:ℝ)*(z:ℝ)^2 ≤ ((d-s).choose 2:ℕ) := by
    have h := hQ (1898/1000) (by linarith only [hz']) (by linarith only [hs',hlow])
    nlinarith only [h,hbig,hz']
  have huB := mul_le_mul_of_nonneg_right hu hB₀
  by_cases hmany : 9 ≤ B
  · have hb' : (9:ℝ) ≤ B := by exact_mod_cast hmany
    have h := mul_le_mul_of_nonneg_right hb' (sq_nonneg (z:ℝ))
    nlinarith only [h,huB,mul_nonneg hz₀ hr₀,sq_nonneg (z:ℝ)]
  have hnear : 63*z ≤ 64*r := by
    have hb' : B ≤ 8 := by omega
    have hl := Nat.mul_le_mul_left s hb'
    omega
  have hnear' : 63*(z:ℝ) ≤ 64*r := by exact_mod_cast hnear
  have hzR := mul_le_mul_of_nonneg_right hnear' hz₀
  rcases hb with hseven | ⟨hd,hfive⟩
  · have hseven' : (7:ℝ) ≤ B := by exact_mod_cast hseven
    have h := mul_le_mul_of_nonneg_right hseven' (sq_nonneg (z:ℝ))
    nlinarith only [huB,h,hzR,sq_nonneg (z:ℝ)]
  · have hd' : 199*(z:ℝ) ≤ 100*d := by exact_mod_cast hd
    have hv : (79/40:ℝ)*(z:ℝ)^2 ≤ ((d-s).choose 2:ℕ) := by
      have h := hQ (1988/1000) (by linarith only [hz']) (by linarith only [hs',hd'])
      nlinarith only [h,hbig,hz']
    have hfive' : (5:ℝ) ≤ B := by exact_mod_cast hfive
    have h := mul_le_mul_of_nonneg_right hfive' (sq_nonneg (z:ℝ))
    nlinarith only [mul_le_mul_of_nonneg_right hv hB₀,h,hzR,sq_nonneg (z:ℝ)]

/-- On the complement of the variable-wedge rank gap, a bounded number of
breadth units pays for every higher layer. -/
theorem simsOrderedMixedWindow_of_triangular {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (W : P.Witness G) (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (hz : 1048576 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d)
    (hhi : 10*d ≤ 21*(m-d)) (hs : 96 ≤ P.coreSize)
    (htri : ¬ P.layout.layerSize 2+4 ≤ (P.coreSize-1).choose 2)
    (hb : 7 ≤ P.totalBreadth ∨ (199*(m-d) ≤ 100*d ∧ 5 ≤ P.totalBreadth)) : SimsOrderedMixedWindow P := by
  let z := m-d
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := z-r
  let B := P.totalBreadth
  let F := Nat.card P.sites.Mixed
  let T := P.higherPairs
  have hrz : r ≤ z := SimsOuterProfile.Witness.secondRank_le_orderComplement hc h₁ h₂
  have hn : r+H=z := Nat.add_sub_of_le hrz
  have hh : H ≤ s*B := W.higherHeight_le_core_mul_totalBreadth h₁ h₂
  have hsq : s^2 ≤ 3*z := simsCore_sq_le_three_mul_of_triangular_complement (by omega) hrz (Or.inr htri)
  have hsmall : 512*(s+2) ≤ z := by
    by_cases h : s ≤ 1800
    · change 1048576 ≤ z at hz; omega
    · have hprod := Nat.mul_le_mul_right s (show 1800 ≤ s by omega)
      nlinarith only [hprod,hsq,show 1800 ≤ s by omega]
  have hgap : (s-1).choose 2 ≤ r+3 := by change ¬ r+4 ≤ (s-1).choose 2 at htri; omega
  have htri' : s.choose 2 ≤ r+s+2 := by
    have hrec : s.choose 2 = (s-1).choose 2 + (s-1) := by
      conv_lhs => rw [show s = (s-1)+1 by omega]
      rw [Nat.choose_succ_succ' (s-1) 1,Nat.choose_one_right,Nat.add_comm]
    omega
  have hchoose : ((s.choose 2:ℕ):ℝ) ≤ r+s+2 := by exact_mod_cast htri'
  rw [Nat.cast_choose_two] at hchoose
  have hss : (s:ℝ)*(s+1) ≤ 2*r+4*(s+2) := by nlinarith only [hchoose]
  have hf := P.sites.three_mul_card_mixed_le
  have hfanNat : 3*F ≤ 2*(s+1)*(r+s+2) := hf.trans (Nat.mul_le_mul_left _ htri')
  have hfan : 3*(F:ℝ) ≤ 2*((s:ℝ)+1)*(r+s+2) := by exact_mod_cast hfanNat
  have hT : 2*T ≤ H^2 := twice_higherPairs_le h₁ h₂
  have hcost := ordered_positive_cost (r := (r:ℝ)) (s := (s:ℝ)) (F := (F:ℝ)) (H := (H:ℝ))
    (T := (T:ℝ)) (B := (B:ℝ)) (z := (z:ℝ)) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast hn) (by exact_mod_cast hsmall)
    hss hfan (by exact_mod_cast hh) (by exact_mod_cast hT)
  have hreserve := ordered_reserve (d := d) hz hn hlo hsmall hh hb
  refine ⟨hc,h₁,h₂,by omega,hlo,hhi,?_⟩
  change (r+F)*H+(s+1)*T+4*z^2 ≤ z*r+(d-s).choose 2*B
  exact_mod_cast (show ((r:ℝ)+F)*H+((s:ℝ)+1)*T+4*(z:ℝ)^2 ≤
      (z:ℝ)*r+((d-s).choose 2:ℕ)*B by linarith only [hcost,hreserve])


namespace SimsOrderedMixedWindow

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (S : SimsOrderedMixedWindow P) (W : P.Witness G)

include S W in
theorem exponent_margin :
    (P.totalExponent : ℝ) + ((m-d : ℕ) : ℝ)^2/3 ≤ higmanExponent (m+1)-m-m := by
  let z := m-d
  have hz : 1024 ≤ z := S.heightBound
  have hlo : 19*z ≤ 10*d := S.lower
  have hhi : 10*d ≤ 21*z := S.upper
  have hm : m=d+z := by dsimp only [z] at *; omega
  let r := P.layout.layerSize 2
  let H := z-r
  let F := Nat.card P.sites.Mixed
  let s := P.coreSize
  let Q := (d-s).choose 2
  have hr : r ≤ d.choose 2 := by
    have h := Nat.card_le_card_of_injective P.sites.secondSite P.sites.secondSite.injective
    simp only [Nat.card_fin, card_simsFirstPairWithCoreEndpoint, P.2.1.property] at h
    exact h.trans (Nat.sub_le _ _)
  have hsaved : (r+F)*H+(s+1)*P.higherPairs+4*z^2 ≤ z*r+Q*P.totalBreadth := S.budget
  have hc : P.totalExponent+Q*P.totalBreadth ≤ z*(d.choose 2-r)+d*z+(r+F)*H+(s+1)*P.higherPairs :=
    W.totalExponent_add_breadth_le_orderedSites S.cutoff S.binaryFirst S.binarySecond
  have hsplit : z*(d.choose 2-r)+z*r = z*d.choose 2 := by rw [← Nat.mul_add,Nat.sub_add_cancel hr]
  have hNat : P.totalExponent+4*z^2 ≤ z*d.choose 2+d*z := by omega
  have hR := (Nat.cast_le (α := ℝ)).mpr hNat
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_choose_two] at hR
  have hupper : 10*(d:ℝ) ≤ 21*z := by exact_mod_cast hhi
  have hlarge : (1024:ℝ) ≤ z := by exact_mod_cast hz
  have hz₀ : (0:ℝ) ≤ z := by positivity
  have hm₂ : ((d:ℝ)+z)^2 ≤ (31*(z:ℝ)/10)^2 := by
    rw [sq,sq]; apply mul_le_mul <;> linarith only [hupper,hz₀,Nat.cast_nonneg (α := ℝ) d]
  have hdz := mul_le_mul_of_nonneg_right hupper hz₀
  have hbig := mul_nonneg (sub_nonneg.mpr hlarge) hz₀
  have hcubic := mul_nonneg (sq_nonneg ((d:ℝ)-2*z)) (show 0 ≤ 4*(d:ℝ)+z by positivity)
  change (P.totalExponent:ℝ)+(z:ℝ)^2/3 ≤ _
  conv_rhs => rw [hm]
  unfold higmanExponent
  push_cast
  nlinarith only [hR,hm₂,hdz,hbig,hcubic,hlarge,hupper]

include S in
theorem gWith_le :
    (gWith (fun G => Nonempty (P.Witness G)) (2^m) : ℝ) ≤
      (2:ℝ)^(higmanExponent (m+1)-m-m-((m-d : ℕ) : ℝ)^2/3) := by
  classical
  let T := {G : FiniteGrp.{0} | Nat.card G = 2^m ∧ Nonempty (P.Witness G)}
  by_cases hn : T.Nonempty
  case neg =>
    have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    unfold gWith
    change ((Quotient.mk _ '' T).ncard : ℝ) ≤ _
    rw [he, Set.image_empty, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨G,hG,⟨W⟩⟩ := hn
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  have h := (Nat.cast_le (α := ℝ)).mpr (gWith_simsOuterProfile_le P (by have := S.cutoff; omega))
  push_cast only [Nat.cast_pow,Nat.cast_ofNat] at h
  rw [← Real.rpow_natCast] at h
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_sub_iff_add_le.mpr (S.exponent_margin W)))

end SimsOrderedMixedWindow

/-- A group whose ordered mixed sites and breadth fit the profile budget. -/
def HasSimsOrderedMixedProfile (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d c : ℕ) (P : SimsOuterProfile m d c), Nonempty (P.Witness G) ∧ c ≤ m ∧ SimsOrderedMixedWindow P

/-- At near-critical rank, every binary least-core witness with enough
breadth or higher height enters one of the counted group families. -/
theorem simsOrderedMixed_or_binaryFamilies_of_height {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (W : P.Witness G) (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize = S.flag.length)
    (hc : 3 ≤ c) (hcm : c ≤ m) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (hz : 1048576 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d))
    (hpaid : 7 ≤ P.totalBreadth ∨ 108*(m-d) < (m-d-P.layout.layerSize 2)^2 ∨
      (199*(m-d) ≤ 100*d ∧ (5 ≤ P.totalBreadth ∨ 48*(m-d) < (m-d-P.layout.layerSize 2)^2))) :
    HasSimsOrderedMixedProfile m G ∨ HasSimsRawBreadthPairs m G ∨ HasSimsVariableWedgeLeastCoreProfile m G := by
  let z := m-d
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := z-r
  let B := P.totalBreadth
  have h₂ := W.second_radix_one_of_binaryFirst h₁
  have hr : r ≤ z := SimsOuterProfile.Witness.secondRank_le_orderComplement hc h₁ h₂
  by_cases hw : 96 ≤ s ∧ r+4 ≤ (s-1).choose 2
  · have hfit : 5 * (m - d) ≤ 3 * d := by omega
    exact Or.inr (Or.inr ⟨⟨d, by omega⟩, ⟨⟨c, by omega⟩, hc⟩, P, W, S,
      ⟨hfit, h₁, h₂, hw.1, hw.2⟩, hcore⟩)
  have hcomp : s ≤ 95 ∨ ¬ r+4 ≤ (s-1).choose 2 := by omega
  have hsquare := simsCore_sq_le_three_mul_of_triangular_complement (by omega : 3072 ≤ z) hr hcomp
  have hHB : H ≤ s*B := W.higherHeight_le_core_mul_totalBreadth h₁ h₂
  have hbound (k : ℕ) (hk : B ≤ k) : H^2 ≤ k^2*(3*z) := calc
    _ ≤ (s*k)^2 := Nat.pow_le_pow_left (hHB.trans (Nat.mul_le_mul_left s hk)) 2
    _ = k^2*s^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsquare
  change 7 ≤ B ∨ 108*z < H^2 ∨ (199*z ≤ 100*d ∧ (5 ≤ B ∨ 48*z < H^2)) at hpaid
  have hb : 7 ≤ B ∨ (199*z ≤ 100*d ∧ 5 ≤ B) := by
    rcases hpaid with h | h | ⟨h, h' | h'⟩
    · exact Or.inl h
    · left; by_contra! hn
      have he := hbound 6 (by omega)
      norm_num at he
      omega
    · exact Or.inr ⟨h,h'⟩
    · right; refine ⟨h,?_⟩; by_contra! hn
      have he := hbound 4 (by omega)
      norm_num at he
      omega
  by_cases hsmall : s ≤ 95
  · have hcore' : 4*s*(s+1) ≤ z := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hsmall) (Nat.add_le_add_right hsmall 1)
      change 1048576 ≤ z at hz; omega
    exact Or.inr (Or.inl ⟨d,c,P,W,hcm,(simsRawBreadthDepthWindow_of_smallCore W hc h₁ h₂ (by omega)
      hlo hhi hcore' (by change 4 ≤ B; omega)).toPairWindow⟩)
  · exact Or.inl ⟨d,c,P,⟨W⟩,hcm,
      simsOrderedMixedWindow_of_triangular W hc h₁ h₂ hz hlo hhi (by omega) (hcomp.resolve_left hsmall) hb⟩

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOrderedMixedWindow.gWith_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOrderedMixedWindow.gWith_le
