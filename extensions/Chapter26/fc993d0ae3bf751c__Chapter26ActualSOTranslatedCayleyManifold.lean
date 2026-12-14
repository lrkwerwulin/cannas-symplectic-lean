import CannasHarness.Chapter26ActualSOTranslatedCayleyOverlap
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The actual translated Cayley atlas satisfies Mathlib's smooth
manifold groupoid of the original SO(n) subtype, with no assumed
manifold or compatibility. Lie-group operations and bracket
identification are separate, not consequences asserted here. -/

namespace CannasHarness.Smooth.Ch26Orthogonal

open Set Function
open scoped Matrix.Norms.Operator ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem actualSOTranslatedCayleyManifold (n : Type*) [Fintype n] [DecidableEq n] :
    letI : ChartedSpace (ActualSkew n) (ActualSO n) := actualSOTranslatedCayleyAtlas n
    IsManifold (𝓘(ℝ, ActualSkew n)) ∞ (ActualSO n) := by
  letI : ChartedSpace (ActualSkew n) (ActualSO n) := actualSOTranslatedCayleyAtlas n
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ Set.range (soTranslatedCayleyChart (n := n)) at he
  change e' ∈ Set.range (soTranslatedCayleyChart (n := n)) at he'
  obtain ⟨g,rfl⟩ := he
  obtain ⟨h,rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
    Set.preimage_id,Set.range_id,Set.inter_univ] using soCayleyOverlap_smooth g h

#print axioms actualSOTranslatedCayleyManifold

end
end CannasHarness.Smooth.Ch26Orthogonal
