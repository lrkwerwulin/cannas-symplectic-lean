import Mathlib.Geometry.Manifold.MFDeriv.Basic

noncomputable section
open Set Function
open scoped Manifold

namespace CannasHarness.NativeDelzant

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

local notation "IM" => 𝓘(ℝ, E)

/-- The coordinate action at the actual fixed point uses the same extended chart
on input and output. Its Euclidean derivative is precisely the manifold derivative. -/
theorem fixed_point_chart_fderiv_eq_mfderiv
    (a : M → M) (p : M) (ha : a p = p) (hd : MDifferentiableAt IM IM a p) :
    fderiv ℝ (extChartAt IM p ∘ a ∘ (extChartAt IM p).symm) (extChartAt IM p p) =
      mfderiv IM IM a p := by
  have h : range IM = (univ : Set E) := by
    rw [modelWithCornersSelf_coe, range_id]
  rw [mfderiv, if_pos hd, h, fderivWithin_univ, writtenInExtChartAt, ha]

end CannasHarness.NativeDelzant
