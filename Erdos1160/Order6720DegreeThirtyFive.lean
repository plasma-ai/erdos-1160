module

public import Erdos1160.Order6720Action
public import Erdos1160.Order6720FourSeven

public section

open Equiv Subgroup

namespace Erdos1160.Order6720

theorem seven_not_dvd_four_centralizer_of_index_thirty_five
    {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hg : Nat.card G = 6720)
    (H : Subgroup G) (hi : H.index = 35) (x : G) (hx : orderOf x = 4) :
    ¬7 ∣ Nat.card (centralizer ({x} : Set G)) := by
  classical
  have hm := H.card_mul_index
  rw [hi,hg] at hm
  obtain ⟨f,hf,hcycles⟩ := fixed_free_seven_action H hi (by decide) (by
    rw [show Nat.card H = 192 by omega]; decide)
  apply seven_not_dvd_four_centralizer hg f hf _ x hx
  intro y hy i
  have hs := (f y).sum_cycleType
  rw [hcycles y hy,Multiset.sum_replicate,nsmul_eq_mul] at hs
  have he := (f y).support.eq_univ_of_card (by rw [Fintype.card_fin]; exact hs.symm)
  exact Perm.mem_support.mp (he ▸ Finset.mem_univ i)

end Erdos1160.Order6720
