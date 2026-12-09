import CannasHarness.NativeFixedPointRepresentation
import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Bundle
open scoped Manifold
noncomputable section

namespace CannasHarness.NativeDelzant

variable {E H F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    [MulAction (Multiplicative (UnitTorus n)) M] [ChartedSpace H (UnitTorus n)]
    {J : ModelWithCorners ℝ F H}

local notation "MI" => 𝓘(ℝ, E)

theorem torusFixedPointRepresentation_preserves_form
    (x : M) (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (h : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2))
    (ω : Smooth.Form E M 2)
    (hω : ∀ t : Multiplicative (UnitTorus n),
      Smooth.Form.pullback (fun y : M => t • y) ω = ω)
    (t : Multiplicative (UnitTorus n)) :
    (ω x).compContinuousLinearMap (torusFixedPointRepresentation x hx h t) = ω x := by
  have he := congrFun (hω t) x
  change (ω (t • x)).compContinuousLinearMap
    (mfderiv MI MI (fun y : M => t • y) x) = ω x at he
  rw [hx t] at he
  exact he

variable [FiniteDimensional ℝ E] [IsManifold (𝓘(ℝ, E)) 1 M] [IsManifold J 1 (UnitTorus n)]

theorem torusFixedPointRepresentation_continuous
    (x : M) (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (h : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2)) :
    Continuous (fun t : UnitTorus n =>
      torusFixedPointRepresentation x hx h (Multiplicative.ofAdd t)) := by
  apply continuous_clm_apply.mpr
  intro v
  apply (FiberBundle.totalSpaceMk_isInducing E (TangentSpace MI) x).continuous_iff.mpr
  have hv := continuous_tangent_evaluation_of_joint_contMDiff h x v
  convert hv using 1
  funext t
  change (⟨x, mfderiv MI MI (fun y : M => Multiplicative.ofAdd t • y) x v⟩ :
      TangentBundle MI M) =
    ⟨Multiplicative.ofAdd t • x,
      mfderiv MI MI (fun y : M => Multiplicative.ofAdd t • y) x v⟩
  rw [hx]

end CannasHarness.NativeDelzant
