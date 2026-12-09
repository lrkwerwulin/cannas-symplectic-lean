import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Cannas HW17(4),(5), p.139/PDF147:b003. The actual written orbit
differential on a real open patch is the composite of the actual
native source chart inverse, orbit map, and target chart. The
linear chart inverse identities are native, not supplied. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch22KKSWrittenMapDerivative

variable {D E G M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Native chain rule on real presentations of an actual manifold
map, with original chart source/target membership recorded. -/
theorem fderivWithin_written_actual_map (π : G → M)
    (hπ : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ π) (a : G) (b : M)
    {U : Set D} (hU : IsOpen U) {x : D} (hx : x ∈ U)
    (hxt : x ∈ (chartAt D a).target)
    (hex : π ((chartAt D a).symm x) ∈ (chartAt E b).source) :
    let c := chartAt D a
    let e := chartAt E b
    fderivWithin ℝ ((e : M → E) ∘ π ∘ c.symm) U x =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e : M → E) (π (c.symm x))).comp
        ((mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) π (c.symm x)).comp (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c.symm x)) := by
  let c := chartAt D a
  let e := chartAt E b
  have hc : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) c.symm x :=
    (mdifferentiable_chart a).mdifferentiableAt_symm hxt
  have he : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e (π (c.symm x)) :=
    (mdifferentiable_chart b).mdifferentiableAt hex
  have hπc : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) π (c.symm x) :=
    hπ.mdifferentiableAt (by simp)
  change fderivWithin ℝ ((e : M → E) ∘ π ∘ c.symm) U x = _
  rw [fderivWithin_of_isOpen hU hx,← mfderiv_eq_fderiv,
    mfderiv_comp x he (hπc.comp x hc),mfderiv_comp x hπc hc]
  rfl

/-- Native coordinate recovery on each true tangent vector in the real
source chart, even off its center. -/
theorem chart_backward_forward_apply (a q : G) (hq : q ∈ (chartAt D a).source)
    (v : TangentSpace 𝓘(ℝ,D) q) :
    mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (chartAt D a).symm (chartAt D a q)
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (chartAt D a : G → D) q v) = v := by
  have hqe : q ∈ (extChartAt 𝓘(ℝ,D) a).source := by rw [extChartAt_source]; exact hq
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ,D))
    (x := a) (y := q) hqe
  rw [show range (𝓘(ℝ,D)) = (univ : Set D) by simp,mfderivWithin_univ] at h
  exact congrArg (fun C : D →L[ℝ] D => C v) h

/-- Native coordinate forward recovery on the entire real chart target. -/
theorem chart_forward_backward_apply (a : G) {y : D} (hy : y ∈ (chartAt D a).target) (v : D) :
    mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (chartAt D a : G → D) ((chartAt D a).symm y)
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (chartAt D a).symm y v) = v := by
  let e := extChartAt 𝓘(ℝ,D) a
  have ht : y ∈ e.target := by
    rw [show e.target = (𝓘(ℝ,D)).symm ⁻¹' (chartAt D a).target ∩ range (𝓘(ℝ,D)) from
      extChartAt_target 𝓘(ℝ,D) a]
    exact ⟨hy,mem_range_self y⟩
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ,D)) (x := a) ht
  rw [show range (𝓘(ℝ,D)) = (univ : Set D) by simp,mfderivWithin_univ] at h
  exact congrArg (fun C : D →L[ℝ] D => C v) h

end CannasHarness.Smooth.Ch22KKSWrittenMapDerivative
