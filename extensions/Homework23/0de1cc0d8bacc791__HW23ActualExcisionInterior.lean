import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Intrinsic interior points admit true ambient charts with wholly
positive first coordinate. The chart is an ordinary manifold chart
postcomposed with an explicit affine real frame and actually restricted
to the interior of the specified subset. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualExcisionInterior

local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

private def realPlaneTranslatedFrame (L : E ≃L[ℝ] P) (b : P) : E ≃ₜ P where
  toFun x := L x + b
  invFun z := L.symm (z - b)
  left_inv x := by simp
  right_inv z := by simp
  continuous_toFun := L.continuous.add continuous_const
  continuous_invFun := L.symm.continuous.comp (continuous_id.sub continuous_const)

/-- A genuine smooth ordinary chart above any interior point. Its source
lies in the actual ambient interior and its entire image lies strictly
above the boundary face. The center is sent to (1,0). -/
theorem actualInterior_positiveAmbientChart (A : Set M) (x : M) (hx : x ∈ interior A)
    (e : E ≃ₗᵢ[ℝ] ℂ) :
    ∃ H : OpenPartialHomeomorph M P, x ∈ H.source ∧ H x = (1,0) ∧
      H.source ⊆ interior A ∧
      (∀ y ∈ H.source, 0 < (H y).1) ∧
      ContMDiffOn IE IP ∞ H H.source ∧ ContMDiffOn IP IE ∞ H.symm H.target := by
  let c := chartAt E x
  let L := e.toContinuousLinearEquiv.trans Complex.equivRealProdCLM
  let b : P := (1,0) - L (c x)
  let K := realPlaneTranslatedFrame L b
  let H₀ := c.trans K.toOpenPartialHomeomorph
  have hsource : H₀.source = c.source := by
    rw [show H₀.source = c.source ∩ c ⁻¹' K.toOpenPartialHomeomorph.source from
      c.trans_source _]
    simp
  have hc : x ∈ H₀.source := by rw [hsource]; exact mem_chart_source E x
  have hc1 : H₀ x = (1,0) := by
    change L (c x) + ((1,0) - L (c x)) = (1,0)
    abel
  let U : Set M := interior A ∩ (H₀.source ∩ H₀ ⁻¹' {z : P | 0 < z.1})
  have hpos : IsOpen {z : P | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have hU : IsOpen U := isOpen_interior.inter (H₀.isOpen_inter_preimage hpos)
  let H := H₀.restrOpen U hU
  have hHs : H.source = H₀.source ∩ U := H₀.restrOpen_source U hU
  have hxU : x ∈ U := by
    refine ⟨hx,hc,?_⟩
    change 0 < (H₀ x).1
    rw [hc1]
    exact zero_lt_one
  have hK : ContMDiff IE IP ∞ K := by
    apply ContDiff.contMDiff
    exact L.toContinuousLinearMap.contDiff.add contDiff_const
  have hKi : ContMDiff IP IE ∞ K.symm := by
    apply ContDiff.contMDiff
    exact L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have hs : ContMDiffOn IE IP ∞ H₀ H₀.source := by
    rw [hsource]
    exact hK.comp_contMDiffOn (contMDiffOn_chart (I := IE) (x := x))
  have hi : ContMDiffOn IP IE ∞ H₀.symm H₀.target := by
    refine (contMDiffOn_chart_symm (I := IE) (x := x)).comp hKi.contMDiffOn ?_
    intro z hz
    change z ∈ (c.trans K.toOpenPartialHomeomorph).target at hz
    rw [c.trans_target K.toOpenPartialHomeomorph] at hz
    exact hz.2
  refine ⟨H, ?_, hc1, ?_, ?_, ?_, ?_⟩
  · rw [hHs]
    exact ⟨hc,hxU⟩
  · rw [hHs]
    exact fun _ hy => hy.2.1
  · intro y hy
    rw [hHs] at hy
    exact hy.2.2.2
  · exact hs.mono (by rw [hHs]; exact inter_subset_left)
  · exact hi.mono (fun _ hz => hz.1)

#print axioms actualInterior_positiveAmbientChart
end CannasHarness.Smooth.HW23ActualExcisionInterior
