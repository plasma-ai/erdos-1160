module

public import Erdos1160.HigmanSimsUnrestrictedEightWedgeCost
import Mathlib.Tactic.Linarith

/-! # Bounded rank complements with unrestricted ordinary third height -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def coreRankFloor (u : ℕ) : ℕ :=
  max (u-1) (if 11<u then 9*u-57 else 0)

private def coreTile (a t k u : ℕ) : Prop :=
  let r₀ := coreRankFloor u
  let h := a-r₀
  h*(u^2*a+u*h-(t-u).choose 2) ≤ u*(k*t.choose 2+r₀^2)

private theorem core_tiles (u : Fin 21) :
    coreTile 79 177 0 u ∧ coreTile 89 167 1 u ∧ coreTile 99 180 1 u ∧
    coreTile 110 200 1 u ∧ coreTile 99 157 2 u ∧ coreTile 110 167 2 u ∧
    coreTile 120 185 2 u ∧ coreTile 124 200 2 u := by
  revert u
  simp only [coreTile,coreRankFloor,Nat.choose_two_right]
  decide

private theorem cost_of_core_tile {a t k m d z x r H K b u : ℕ} (ht : coreTile a t k u)
    (hu : 0<u) (hr : coreRankFloor u≤r) (ha : z≤a) (hd : t≤d)
    (hx : k+2≤x) (hH : r+H≤z) (hK : K≤z*H) (hb : H≤u*b) :
    2*d.choose 2+u*K+H^2 ≤ m+x*d.choose 2+r^2+(d-u).choose 2*b := by
  let r₀ := coreRankFloor u
  let h := a-r₀
  let Q := (t-u).choose 2
  let Q' := (d-u).choose 2
  let D := d.choose 2
  let D₀ := t.choose 2
  let v := u^2*a+u*h
  change h*(v-Q)≤u*(k*D₀+r₀^2) at ht
  have hHh : H≤h := by dsimp only [h,r₀]; omega
  have hv : v≤v-Q+Q := by omega
  have hmixed := Nat.mul_le_mul_left (u^2) (hK.trans (Nat.mul_le_mul_right H ha))
  have hsquare := Nat.mul_le_mul_left (u*H) hHh
  have hcharge : u^2*K+u*H^2≤H*v := by dsimp only [v]; nlinarith only [hmixed,hsquare]
  have hiss := Nat.mul_le_mul_right (v-Q) hHh
  have hsplit := Nat.mul_le_mul_left H hv
  have hQ := Nat.mul_le_mul (Nat.choose_le_choose 2 (Nat.sub_le_sub_right hd u)) hb
  change Q*H ≤ Q'*(u*b) at hQ
  have hcredit := Nat.mul_le_mul_left u (Nat.add_le_add
    (Nat.mul_le_mul_left k (Nat.choose_le_choose 2 hd)) (Nat.pow_le_pow_left hr 2))
  change u*(k*D₀+r₀^2)≤u*(k*D+r^2) at hcredit
  have hxD := Nat.mul_le_mul_left u (Nat.mul_le_mul_right D hx)
  change 2*D+u*K+H^2 ≤ m+x*D+r^2+Q'*b
  apply Nat.le_of_mul_le_mul_left (c := u) (hc := hu)
  nlinarith only [hcharge,hiss,hsplit,hQ,hcredit,ht,hxD,Nat.zero_le (u*m)]

/-- Small complements admit all heights when the first excess pays for the remaining mixed digits. -/
def BoundedWedgeCoreRange (d z x : ℕ) : Prop :=
  5*z≤3*d ∧ z≤124 ∧
    ((2≤x ∧ z≤79) ∨ (3≤x ∧ (z≤89 ∨ (2*z≤d ∧ z≤110))) ∨ 4≤x)

theorem bounded_wedge_core_cost {m d z x r H K b : ℕ} (hm : 256≤m) (hdz : d+z=m)
    (hp : BoundedWedgeCoreRange d z x) (hH : r+H≤z) (hK : K≤z*H)
    (hb : H≤wedgeCoreCap r*b) :
    2*d.choose 2+wedgeCoreCap r*K+H^2 ≤ m+x*d.choose 2+r^2+(d-wedgeCoreCap r).choose 2*b := by
  let u := wedgeCoreCap r
  have hcap : u≤max 11 ((r+57)/9) ∧ u≤r+1 := by dsimp [u,wedgeCoreCap]; omega
  have hr : coreRankFloor u≤r := by dsimp only [coreRankFloor]; split_ifs <;> omega
  obtain ⟨hrank,hz,hx⟩ := hp
  have hu : 0<u := by dsimp [u,wedgeCoreCap]; omega
  have hule : u<21 := by omega
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := core_tiles ⟨u,hule⟩
  have pay {a t k : ℕ} (ht : coreTile a t k u) (ha : z≤a) (hd : t≤d) (hx : k+2≤x) :=
    cost_of_core_tile (m := m) ht hu hr ha hd hx hH hK hb
  by_cases hs : z≤79
  · exact pay h₀ hs (by omega) (by omega)
  by_cases hs' : z≤89
  · exact pay h₁ hs' (by omega) (by omega)
  by_cases hx' : 4≤x
  · by_cases ha : z≤99
    · exact pay h₄ ha (by omega) (by omega)
    by_cases ha : z≤110
    · exact pay h₅ ha (by omega) (by omega)
    by_cases ha : z≤120
    · exact pay h₆ ha (by omega) (by omega)
    exact pay h₇ hz (by omega) (by omega)
  by_cases ha : z≤99
  · exact pay h₂ ha (by omega) (by omega)
  exact pay h₃ (by omega) (by omega) (by omega)

end Erdos1160.Higman
