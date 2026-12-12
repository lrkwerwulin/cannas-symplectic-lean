import CannasHarness.Chapter30NativeCompactParameterVectorAverage
import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The actual fiberwise average of a genuine jointly smooth compact
parameter tangent section is a genuine smooth native tangent section.
The local coordinate formula uses the true tangent trivialization and
actual commutation of its fiber linear isomorphism with Bochner
integration. No supplied averaged section or differential. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000

noncomputable section
open Set Function Filter Topology ChartedSpace Manifold Bundle MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {E P G : Type} {M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace G] [ChartedSpace P G] [IsManifold 𝓘(ℝ,P) ∞ G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IG" => 𝓘(ℝ,P)

/-- Actual Bochner average in the native fixed fiber. -/
def nativeCompactAverageTangentValue (ν : Measure G)
    (X : (p : M) → G → TangentSpace IE p) (p : M) : TangentSpace IE p :=
  let v : E := ∫ g, (show E from X p g) ∂ν
  v

omit [CompleteSpace E] [IsManifold 𝓘(ℝ,P) ∞ G] in
/-- The actual vector-valued parameter slice is continuous and
Bochner integrable in its original fixed fiber. -/
theorem native_smooth_parameter_tangent_integrable (ν : Measure G) [IsFiniteMeasure ν]
    (X : (p : M) → G → TangentSpace IE p)
    (hX : ContMDiff ((IE).prod IG) (IE).tangent ∞
      (fun q : M × G => (⟨q.1,X q.1 q.2⟩ : TangentBundle IE M))) (p : M) :
    Integrable (fun g : G => (show E from X p g)) ν := by
  have hT : Continuous (fun g : G => (⟨p,X p g⟩ : TangentBundle IE M)) :=
    hX.continuous.comp (continuous_const.prodMk continuous_id)
  have hC : Continuous (fun g : G => (show E from X p g)) :=
    (FiberBundle.totalSpaceMk_isInducing E (TangentSpace IE) p).continuous_iff.mpr hT
  exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Bundle the actual compact probability average. At a base point
use its genuine tangent-trivialization fiber isomorphism to compare
the Bochner average with the checked Euclidean compact parameter
integral. All local smoothness hypotheses are derived. -/
theorem native_compact_average_tangent_smooth (ν : Measure G) [IsFiniteMeasure ν]
    (hν : ν univ=1) (X : (p : M) → G → TangentSpace IE p)
    (hX : ContMDiff ((IE).prod IG) (IE).tangent ∞
      (fun q : M × G => (⟨q.1,X q.1 q.2⟩ : TangentBundle IE M))) :
    ContMDiff IE (IE).tangent ∞ (fun p =>
      (⟨p,nativeCompactAverageTangentValue ν X p⟩ : TangentBundle IE M)) := by
  intro p
  let tr := trivializationAt E (TangentSpace IE (M:=M)) p
  let c := extChartAt IE p
  let U : Set E := c.target ∩ c.symm ⁻¹' tr.baseSet
  have hcp : p∈c.source := mem_extChartAt_source p
  have hcTar : c p∈c.target := c.map_source hcp
  have hcpEq : c.symm (c p)=p := c.left_inv hcp
  have hTrP : p∈tr.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace IE) p
  have hU : IsOpen U :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) tr.open_baseSet
  have hcU : c p∈U := by
    refine ⟨hcTar,?_⟩
    change c.symm (c p)∈tr.baseSet
    rw [hcpEq]
    exact hTrP
  let J : E×G → M×G := fun q => (c.symm q.1,q.2)
  let K : E×G → TangentBundle IE M := fun q => ⟨c.symm q.1,X (c.symm q.1) q.2⟩
  let F : E×G → E := fun q => (tr (K q)).2
  have hJ : ContMDiffOn ((IE).prod IG) ((IE).prod IG) ∞ J (U ×ˢ (univ : Set G)) :=
    ((contMDiffOn_extChartAt_symm p).comp contMDiffOn_fst
      (fun _ hq => hq.1.1)).prodMk contMDiffOn_snd
  have hK : ContMDiffOn ((IE).prod IG) (IE).tangent ∞ K (U ×ˢ (univ : Set G)) :=
    hX.comp_contMDiffOn hJ
  have hTr : ContMDiffOn (IE).tangent ((IE).prod IE) ∞ tr tr.source := tr.contMDiffOn
  have hF : ContMDiffOn ((IE).prod IG) IE ∞ F (U ×ˢ (univ : Set G)) :=
    contMDiff_snd.comp_contMDiffOn (hTr.comp hK (fun _ hq => tr.mem_source.mpr hq.1.2))
  let H : E → E := fun y => ∫ g, F (y,g) ∂ν
  have hH : ContMDiffOn IE IE ∞ H U :=
    (native_joint_family_compact_average_contDiffOn ν hν F U hU hF).contMDiffOn
  apply (contMDiffAt_section p).mpr
  change ContMDiffAt IE IE ∞ (fun x => (tr
    (⟨x,nativeCompactAverageTangentValue ν X x⟩ : TangentBundle IE M)).2) p
  refine ((hH (c p) hcU).contMDiffAt (hU.mem_nhds hcU) |>.comp p
    (contMDiffAt_extChartAt (I:=IE))).congr_of_eventuallyEq ?_
  have hNear : ∀ᶠ q in 𝓝 p, c q∈U :=
    (continuousAt_extChartAt (I:=IE) p) (hU.mem_nhds hcU)
  filter_upwards [(isOpen_extChartAt_source p).mem_nhds hcp,hNear] with q hq hqU
  have hqEq : c.symm (c q)=q := c.left_inv hq
  have hqTr : q∈tr.baseSet := by
    have hqTr' : c.symm (c q)∈tr.baseSet := hqU.2
    rwa [hqEq] at hqTr'
  let L : E ≃L[ℝ] E := tr.continuousLinearEquivAt ℝ q hqTr
  have hFq : (fun g : G => F (c q,g))=(fun g : G => L (X q g)) := by
    funext g
    change (tr (⟨c.symm (c q),X (c.symm (c q)) g⟩ : TangentBundle IE M)).2=L (X q g)
    rw [hqEq]
    rfl
  change L (∫ g, (show E from X q g) ∂ν)=∫ g, F (c q,g) ∂ν
  rw [hFq]
  exact (L.integral_comp_comm (fun g : G => (show E from X q g))).symm

#print axioms native_smooth_parameter_tangent_integrable
#print axioms native_compact_average_tangent_smooth
end CannasHarness.Smooth.Ch30ActualCircleCoupling
