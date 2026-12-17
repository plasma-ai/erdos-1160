module

public import Erdos1160.FivePlaneOrderThree
public import Erdos1160.SharedFiveLineScreen

/-!
# A shared subgroup of order five in degree twelve

If the line normalizer has index twelve and six Sylow five-subgroups,
an element of order three in the local Sylow normalizer centralizes
25 elements. No permutation of degree twelve and order three admits
such a subgroup in its centralizer.
-/

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.SeedFourteen

local instance lineThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance lineFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem no_five_line_degree_twelve (P : Sylow 5 G) (L : Subgroup G) (hP : Nat.card P = 25)
    (hL : Nat.card L = 5) (hLP : L ≤ P.toSubgroup)
    (hi : (normalizer (L : Set G)).index = 12)
    (hr : Nat.card (Sylow 5 (normalizer (L : Set G))) = 6)
    (hdiv : 216 ∣ Nat.card G) : False := by
  let H := normalizer (L : Set G)
  have hH : H ≠ ⊤ := fun he => by change H.index = 12 at hi; rw [he, index_top] at hi; contradiction
  obtain ⟨f, hf⟩ := exists_embedding_of_simple_subgroup_index H hH hi
  let j := f.comp H.subtype
  have hj : Function.Injective j := hf.comp H.subtype_injective
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hP
  have hPH : P.toSubgroup ≤ H :=
    (le_centralizer_iff.mp (hLP.trans P.le_centralizer)).trans (centralizer_le_normalizer _)
  let A := P.subtype hPH
  let M := normalizer (A : Set H)
  let T := L.subgroupOf H
  have hAT : T ≤ A.toSubgroup := fun z hz => hLP hz
  have hT : Nat.card T = 5 :=
    (Nat.card_congr (subgroupOfEquivOfLe L.le_normalizer).toEquiv).trans hL
  have hA : Nat.card A = 25 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hHcard := H.card_mul_index
  change H.index = 12 at hi
  rw [hi] at hHcard
  have hMcard := M.card_mul_index
  change Nat.card (Sylow 5 H) = 6 at hr
  rw [← A.card_eq_index_normalizer, hr] at hMcard
  have hd : 3 ∣ Nat.card M := by
    rw [← hHcard, ← hMcard] at hdiv
    omega
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := M) 3 hd
  let u : H := w.val
  have hu : orderOf u = 3 := (Subgroup.orderOf_coe w).trans hw
  let : T.Normal := (normal_subgroupOf_iff_le_normalizer L.le_normalizer).mpr le_rfl
  have huT : u ∈ normalizer (T : Set H) :=
    normalizer_eq_top_iff.mpr (inferInstance : T.Normal) ▸ mem_top _
  have hc := centralizes_five_plane_of_normalizes_line A.toSubgroup T hA hT hAT u hu w.property huT
  have hmap : A.toSubgroup.map j ≤ centralizer ({j u} : Set (Perm (Fin 12))) := by
    rintro _ ⟨a, ha, rfl⟩
    apply mem_centralizer_singleton_iff.mpr
    exact (map_mul j _ _).symm.trans
      ((congrArg j (mem_centralizer_iff.mp hc a ha)).trans (map_mul j _ _))
  have hdiv := card_dvd_of_le hmap
  rw [card_map_of_injective hj, hA] at hdiv
  exact not_twentyfive_dvd_centralizer_order_three_degree_twelve (j u)
    ((orderOf_injective j hj u).trans hu) hdiv

end Erdos1160.SeedFourteen
