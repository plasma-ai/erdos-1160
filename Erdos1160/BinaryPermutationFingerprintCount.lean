module

public import Erdos1160.BinaryPermutationProfileCount
public import Erdos1160.SmallGroupProfileFingerprint

@[expose] public section

namespace Erdos1160

/-- Applying a summary to pointwise equal mapped values gives equal results. -/
theorem map_profile_summary_eq {α β γ δ : Type*}
    (summary : Multiset γ → δ) (key : β → γ)
    (points : Multiset α) (actual expected : α → β)
    (h : ∀ x ∈ points, key (actual x) = key (expected x)) :
    summary ((points.map actual).map key) = summary ((points.map expected).map key) := by
  have hm : points.map (key ∘ actual) = points.map (key ∘ expected) :=
    Multiset.map_congr rfl (fun x hx => h x hx)
  have he : (points.map actual).map key = (points.map expected).map key :=
    (Multiset.map_map key actual points).trans (hm.trans (Multiset.map_map key expected points).symm)
  exact congrArg summary he

end Erdos1160
