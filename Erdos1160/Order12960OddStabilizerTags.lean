module

public import Erdos1160.IndexPrimeSubgroupMark
public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.Sylow

/-! # Stabilizer representatives at indices twelve and twenty-seven in order 324 -/

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.Order12960

noncomputable def oddTagSylow (p : ℕ) (B : Type) [Group B] : Sylow p B := default

abbrev WidthTwelveTag {B : Type} [Group B] (R : Subgroup B) :=
  {U : {L : Subgroup (oddTagSylow 3 B) // L.index = 3} //
    U.val.map (oddTagSylow 3 B).toSubgroup.subtype ≠ R}

noncomputable def widthTwelveRep {B : Type} [Group B] (R : Subgroup B) (u : WidthTwelveTag R) : Subgroup B :=
  u.val.val.map (oddTagSylow 3 B).toSubgroup.subtype

theorem card_widthTwelveTag_le {B : Type} [Group B] [Finite B] (hb : Nat.card B = 324)
    (R : Subgroup B) [R.Normal] (hr : Nat.card R = 27) : Nat.card (WidthTwelveTag R) ≤ 39 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let T := oddTagSylow 3 B
  have ht : Nat.card T = 81 := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 4) (k := 4) hb (by decide)).1
  have hRT := (IsPGroup.of_card (p := 3) (n := 3) hr).le_sylow_of_normal T
  let V := {L : Subgroup T // L.index = 3}
  have hV : Nat.card V ≤ 40 := card_index_prime_subgroups_le (a := 4) Nat.prime_three ht (by decide +kernel)
  let r : V := ⟨R.subgroupOf T.toSubgroup,by rw [index_eq_card_div,Nat.card_congr (subgroupOfEquivOfLe hRT).toEquiv,ht,hr]⟩
  have hrest (t : WidthTwelveTag R) : t.val ≠ r := fun he =>
    t.property (he ▸ map_subgroupOf_eq_of_le hRT)
  let f (t : WidthTwelveTag R) : {u : V // u ≠ r} := ⟨t.val,hrest t⟩
  have hle := Nat.card_le_card_of_injective f (fun _ _ he => Subtype.ext (congrArg (fun v : {u : V // u ≠ r} => v.val) he))
  have hsub : Nat.card {u : V // u ≠ r} = Nat.card V - 1 := by
    let : Fintype V := Fintype.ofFinite _
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  omega

theorem widthTwelveRep_index {B : Type} [Group B] [Finite B] (hb : Nat.card B = 324)
    (R : Subgroup B) (u : WidthTwelveTag R) : (widthTwelveRep R u).index = 12 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let T := oddTagSylow 3 B
  have ht : Nat.card T = 81 := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 4) (k := 4) hb (by decide)).1
  have hm := u.val.val.card_mul_index
  rw [u.val.property,ht] at hm
  have hc : Nat.card (widthTwelveRep R u) = Nat.card u.val.val := card_map_of_injective T.toSubgroup.subtype_injective
  rw [index_eq_card_div,hb,hc,show Nat.card u.val.val = 27 by omega]

theorem exists_widthTwelveRep {B : Type} [Group B] [Finite B] (hb : Nat.card B = 324)
    (R : Subgroup B) [R.Normal] (K : Subgroup B) (hk : Nat.card K = 27) (hne : K ≠ R) :
    ∃ u : WidthTwelveTag R, ∃ g : B, K.map (MulAut.conj g).toMonoidHom = widthTwelveRep R u := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let T := oddTagSylow 3 B
  have ht : Nat.card T = 81 := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 4) (k := 4) hb (by decide)).1
  obtain ⟨S,hKS⟩ := (IsPGroup.of_card (p := 3) (n := 3) hk).exists_le_sylow
  obtain ⟨g,hg⟩ := exists_smul_eq B S T
  let f := (MulAut.conj g).toMonoidHom
  let L := K.map f
  have hLT : L ≤ T.toSubgroup := by rw [← hg,Sylow.coe_subgroup_smul]; exact map_mono hKS
  let U := L.subgroupOf T.toSubgroup
  have hU : Nat.card U = 27 := (Nat.card_congr (subgroupOfEquivOfLe hLT).toEquiv).trans
    ((card_map_of_injective (MulAut.conj g).injective).trans hk)
  have hidx : U.index = 3 := by rw [index_eq_card_div,ht,hU]
  have hmap : U.map T.toSubgroup.subtype = L := map_subgroupOf_eq_of_le hLT
  have hne' : L ≠ R := by
    intro h
    apply hne
    have he : K.map f = R.map f := h.trans (Subgroup.Normal.map_conj_eq (H := R) g).symm
    have hh := congrArg (fun S : Subgroup B => S.comap f) he
    simpa only [comap_map_eq_self_of_injective (f := f) (MulAut.conj g).injective] using hh
  exact ⟨⟨⟨U,hidx⟩,fun he => hne' (hmap.symm.trans he)⟩,g,hmap.symm⟩

theorem exists_widthTwelveRep_of_comap {E B : Type} [Group E] [Group B] [Finite E] [Finite B]
    (hb : Nat.card B = 324) (e : E →* B) [e.range.Normal] (he : Nat.card E = 27)
    (K : Subgroup B) (hk : Nat.card K = 27) (hw : Nat.card (K.comap e) = 9) :
    ∃ u : WidthTwelveTag e.range, ∃ g : B, K.map (MulAut.conj g).toMonoidHom = widthTwelveRep e.range u := by
  apply exists_widthTwelveRep hb e.range K hk
  intro hh
  rw [hh,MonoidHom.comap_range_self,card_top,he] at hw
  contradiction

abbrev WidthTwentySevenTag (B : Type) [Group B] :=
  {y : B // ((oddTagSylow 2 B).toSubgroup ⊔ zpowers y).index = 27}

noncomputable def widthTwentySevenRep {B : Type} [Group B] (u : WidthTwentySevenTag B) : Subgroup B :=
  (oddTagSylow 2 B).toSubgroup ⊔ zpowers u.val

theorem card_widthTwentySevenTag_le {B : Type} [Group B] [Finite B] (hb : Nat.card B = 324) :
    Nat.card (WidthTwentySevenTag B) ≤ 324 :=
  (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hb

theorem widthTwentySevenRep_index {B : Type} [Group B] (u : WidthTwentySevenTag B) :
    (widthTwentySevenRep u).index = 27 := u.property

theorem exists_widthTwentySevenRep {B : Type} [Group B] [Finite B] (hb : Nat.card B = 324)
    (K : Subgroup B) (hk : Nat.card K = 12) :
    ∃ u : WidthTwentySevenTag B, ∃ g : B, K.map (MulAut.conj g).toMonoidHom = widthTwentySevenRep u := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T := oddTagSylow 2 B
  let S : Sylow 2 K := default
  have hs := (sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 3) hk (by decide)).1
  let V := S.toSubgroup.map K.subtype
  have hv : Nat.card V = 4 := (card_map_of_injective K.subtype_injective).trans hs
  let P := (IsPGroup.of_card (p := 2) (n := 2) hv).toSylow (show ¬ 2 ∣ V.index by rw [index_eq_card_div,hb,hv]; decide)
  obtain ⟨g,hg⟩ := exists_smul_eq B P T
  let f := (MulAut.conj g).toMonoidHom
  let L := K.map f
  have hL : Nat.card L = 12 := (card_map_of_injective (MulAut.conj g).injective).trans hk
  have hT : Nat.card T = 4 := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 81) hb (by decide)).1
  have hTL : T.toSubgroup ≤ L := by rw [← hg,Sylow.coe_subgroup_smul]; exact map_mono (map_subtype_le S.toSubgroup)
  have hlt : T.toSubgroup < L := lt_of_le_of_ne hTL (fun he => by rw [← he,hT] at hL; contradiction)
  obtain ⟨y,hy,hyout⟩ := IsConcreteLE.exists_of_lt hlt
  let D := T.toSubgroup ⊔ zpowers y
  have hDL : D ≤ L := sup_le hTL (zpowers_le.mpr hy)
  have h4 : 4 ∣ Nat.card D := hT ▸ card_dvd_of_le (show T.toSubgroup ≤ D from le_sup_left)
  have h12 : Nat.card D ∣ 12 := hL ▸ card_dvd_of_le hDL
  have hbig : 4 < Nat.card D := hT ▸ card_lt_of_lt (lt_of_le_of_ne (show T.toSubgroup ≤ D from le_sup_left)
    (fun he => hyout (he ▸ (show y ∈ D from (show zpowers y ≤ D from le_sup_right) (mem_zpowers y)))))
  have ht : ∀ d ∈ (12 : ℕ).divisors, 4 ∣ d → 4 < d → d = 12 := by decide
  have he : D = L := eq_of_le_of_card_ge hDL ((ht _ (Nat.mem_divisors.mpr ⟨h12,by decide⟩) h4 hbig).trans hL.symm).ge
  exact ⟨⟨y,by change D.index = 27; rw [index_eq_card_div,hb,he,hL]⟩, g, he.symm⟩

end Erdos1160.Order12960

/-- info: 'Erdos1160.Order12960.exists_widthTwentySevenRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order12960.exists_widthTwentySevenRep

/-- info: 'Erdos1160.Order12960.card_widthTwelveTag_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order12960.card_widthTwelveTag_le
