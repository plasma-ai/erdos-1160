module

public import Erdos1160.HigmanSimsOrdinaryThirdRemainder
import all Erdos1160.HigmanSimsFirstHeightBudget
import Erdos1160.HigmanSimsFrattiniParity

/-! # Small rank complements in the finite binary count -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- A bound on the rank complement and the core size gives an explicit exponent cutoff. -/
private theorem not_deepOrdinaryThird_of_complement_bound {m Z K E : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : m-Group.rank G≤Z) (hK : 95≤K)
    (hchoose : Z+4≤K.choose 2) (hm : 3*Z+E≤m) (hE : 189≤E)
    (hmargin : 189*E+(567+27*K)*Z≤E^2) : ¬ DeepOrdinaryThirdMiddleRankRemainder m G := by
  intro h
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  change z≤Z at hz
  have hp : ParityMiddleRankRemainder m G := h.1.1
  have hmid := hp.1.1.1.1.2.1
  have hdm : d≤m := by dsimp only [d]; omega
  have hdz : d+z=m := Nat.add_sub_of_le hdm
  have hc : 3≤m := by omega
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,hsecond,_⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  let r := P.layout.layerSize 2
  let s := P.coreSize
  have hsplit := first_excess_split (P := P) hc
  have hr := layerSize_le_height P 2
  have hrz : r≤z := by dsimp only [r,z]; omega
  have hs : s≤K := by
    by_contra! hs
    have htri : Z+4≤(s-1).choose 2 :=
      hchoose.trans (Nat.choose_le_choose 2 (show K≤s-1 by omega))
    exact hp.2 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,Or.inr
      ⟨S,hcore,hsecond,by omega,by change r+4≤(s-1).choose 2; omega,
        Or.inl (by change 5*z≤3*d; omega)⟩⟩
  let e : ℝ := (d:ℝ)-2*z
  have hg := hp.1.rank_gap_lt W hdm hc le_rfl
  change e^2<189*(m:ℝ)+27*(s:ℝ)*z at hg
  have he : (E:ℝ)≤e := by
    have hh : (E:ℝ)+2*z≤d := by exact_mod_cast (show E+2*z≤d by omega)
    dsimp only [e]
    linarith only [hh]
  have hem : e+3*z=m := by
    have hh : (d:ℝ)+z=m := by exact_mod_cast hdz
    dsimp only [e]
    linarith only [hh]
  have hzR : (z:ℝ)≤Z := by exact_mod_cast hz
  have hsz : (s:ℝ)*z≤(K:ℝ)*Z :=
    mul_le_mul (by exact_mod_cast hs) hzR (Nat.cast_nonneg z) (Nat.cast_nonneg K)
  have hER : (189:ℝ)≤E := by exact_mod_cast hE
  have hsq := mul_nonneg (sub_nonneg.mpr he) (show 0≤e+E-189 by linarith only [he,hER])
  have hcost : (189:ℝ)*E+(567+27*(K:ℝ))*(Z:ℝ)≤(E:ℝ)^2 := by exact_mod_cast hmargin
  nlinarith only [hg,hem,hzR,hsz,hsq,hcost]

/-- The cubic rank deficit excludes complements below 65536 from exponent 222767 onward. -/
theorem not_deepOrdinaryThird_of_finite_small_complement {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hm : 222767≤m) (hz : m-Group.rank G<65536) :
    ¬ DeepOrdinaryThirdMiddleRankRemainder m G :=
  not_deepOrdinaryThird_of_complement_bound (Z := 65535) (K := 363) (E := 26162)
    hG (by omega) (by decide) (by norm_num [Nat.choose_two_right]) (by omega) (by decide) (by decide)

/-- The smaller complement interval only requires exponents below 30428. -/
theorem not_deepOrdinaryThird_of_finite_complement_lt_8192 {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hm : 30428≤m) (hz : m-Group.rank G<8192) :
    ¬ DeepOrdinaryThirdMiddleRankRemainder m G :=
  not_deepOrdinaryThird_of_complement_bound (Z := 8191) (K := 129) (E := 5855)
    hG (by omega) (by decide) (by norm_num [Nat.choose_two_right]) (by omega) (by decide) (by decide)

/-- The rank-gap exclusion applies below complement 6144 from exponent 23222. -/
theorem not_deepOrdinaryThird_of_finite_complement_lt_6144 {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hm : 23222≤m) (hz : m-Group.rank G<6144) :
    ¬ DeepOrdinaryThirdMiddleRankRemainder m G :=
  not_deepOrdinaryThird_of_complement_bound (Z := 6143) (K := 112) (E := 4793)
    hG (by omega) (by norm_num) (by norm_num [Nat.choose_two_right]) (by omega) (by norm_num) (by norm_num)

end Erdos1160

/-- info: 'Erdos1160.not_deepOrdinaryThird_of_finite_small_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.not_deepOrdinaryThird_of_finite_small_complement

/-- info: 'Erdos1160.not_deepOrdinaryThird_of_finite_complement_lt_8192' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.not_deepOrdinaryThird_of_finite_complement_lt_8192

/-- info: 'Erdos1160.not_deepOrdinaryThird_of_finite_complement_lt_6144' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.not_deepOrdinaryThird_of_finite_complement_lt_6144
