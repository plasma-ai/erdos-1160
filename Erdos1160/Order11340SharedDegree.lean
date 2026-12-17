module

public import Erdos1160.ScreenedSharedSylowDegree
public import Erdos1160.CrossSylowAction
import all Erdos1160.ScreenedSharedSylowDegree
import all Erdos1160.Order1260SimpleDivisors
import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192

theorem exists_faithful_action_of_simple_order11340 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 11340) (hns : ¬ Group.IsSolvable G) :
    ∃ f : G →* Perm (Fin 35), Function.Injective f := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfit (H : Subgroup G) (hH : H ≠ ⊤) (hi : H.index ≤ 35) :
      ∃ f : G →* Perm (Fin 35), Function.Injective f := by
    obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index H hH rfl
    let j := Perm.viaEmbeddingHom (Fin.castLEEmb hi)
    exact ⟨j.comp f,(Perm.viaEmbeddingHom_injective _).comp hf⟩
  have hP (P : Sylow 3 G) := sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 140) hG (by decide)
  let P : Sylow 3 G := default
  obtain ⟨hd,hpos,hmod,hfac⟩ := cross_sylow_count P (hG ▸ (by decide : 3 ∣ 11340)) hns (hP P).2
  rw [hG] at hfac
  have hnum : ∀ r ∈ (140 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 3] → (r ≤ 32 → 11340 ∣ r.factorial) →
      r ≤ 35 ∨ ¬3 ^ 2 ∣ r - 1 := by decide +kernel
  rcases hnum _ hd hpos hmod (fun _ => hfac) with h | h
  · let N := normalizer (P : Set G)
    have hi : N.index = Nat.card (Sylow 3 G) := P.card_eq_index_normalizer.symm
    exact hfit N (fun he => by rw [he,index_top] at hi; omega) (hi ▸ h)
  · obtain ⟨Q,R,hne,hL⟩ := exists_shared_sylow_subgroup_of_count (v := 27) (fun P => (hP P).1)
      (by decide : 0 < 3 ^ 4) h (by decide +kernel)
    obtain ⟨H,hH,_,hsize⟩ := exists_shared_normalizer_index hG hP (by decide : 1 < 27)
      (by decide) (by decide) (by decide +kernel) Q R hne hL
    exact hfit H hH (by omega)

end Erdos1160.SeedFourteen
