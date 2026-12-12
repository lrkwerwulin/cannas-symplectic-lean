import CannasHarness.Chapter28NativeStabilizerTangentRealization
import CannasHarness.Chapter28ActualStabilizerChartTangent
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! The ACTUAL original derivative representation is C∞ along actual
smooth subgroup-valued families, without a manifold structure on H.
This supplies a genuine linear infinitesimal isotropy operator on the
literal native orbit kernel. No connection or quadratic moment is
supplied, and no full orbit normal form is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualStabilizerChartTangent
variable {D E G P : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
variable (ψ : SmoothAction D G E M) (p : M)

/-- Operator-norm C∞ of the unchanged native isotropy representation
along every actual ambient-smooth family in the ACTUAL full subgroup.
The proof constructs the Bochner chart and rescales arbitrary vectors
into its true source; H is never assigned an assumed smooth atlas. -/
theorem actual_isotropy_family_smoothOn (a : P → ↥(ψ.stabilizer p))
    (U : Set P) (ha : ContMDiffOn 𝓘(ℝ,P) ID ∞ (fun x ↦ (a x).val) U) :
    ContDiffOn ℝ ∞ (fun x ↦ (stabilizerRepresentation ψ p (a x)).toContinuousLinearMap) U := by
  obtain ⟨e,hp,h0,hF,_,hInv,hEq,_,_⟩ := exists_native_normalized_stabilizer_bochner_chart ψ p
  have h0t : (0 : E) ∈ e.target := by rw [← h0]; exact e.map_source hp
  apply contDiffOn_clm_apply.mpr
  intro v
  have hNear : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), r • v ∈ e.target := by
    have ht : Tendsto (fun r : ℝ ↦ r • v) (𝓝 (0 : ℝ)) (𝓝 (0 : E)) := by
      have hc : Continuous (fun r : ℝ ↦ r • v) := continuous_id.smul continuous_const
      have hc0 : ContinuousAt (fun r : ℝ ↦ r • v) 0 := hc.continuousAt
      change Tendsto (fun r : ℝ ↦ r • v) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • v)) at hc0
      simpa only [zero_smul] using hc0
    exact ht (e.open_target.mem_nhds h0t)
  have hNear' : ∀ᶠ r : ℝ in 𝓝[≠] (0 : ℝ), r • v ∈ e.target :=
    hNear.filter_mono nhdsWithin_le_nhds
  have hNe : ∀ᶠ r : ℝ in 𝓝[≠] (0 : ℝ), r ≠ 0 := self_mem_nhdsWithin
  obtain ⟨r,hr,hr0⟩ := (hNear'.and hNe).exists
  have hrne : r ≠ 0 := hr0
  let q := e.symm (r • v)
  have hq : q ∈ e.source := e.map_target hr
  have hAction : ContMDiffOn 𝓘(ℝ,P) IE ∞ (fun x ↦ ψ.action (a x).val q) U :=
    ψ.smooth.comp_contMDiffOn (ha.prodMk contMDiffOn_const)
  have hChart : ContDiffOn ℝ ∞ (fun x ↦ e (ψ.action (a x).val q)) U :=
    (hF.comp hAction (fun x _ ↦ (hInv (a x) q).mpr hq)).contDiffOn
  apply (contDiffOn_const.smul hChart : ContDiffOn ℝ ∞
    (fun x ↦ r⁻¹ • e (ψ.action (a x).val q)) U).congr
  intro x _
  change stabilizerRepresentation ψ p (a x) v = r⁻¹ • e (ψ.action (a x).val q)
  rw [hEq (a x) q hq]
  change stabilizerRepresentation ψ p (a x) v =
    r⁻¹ • stabilizerRepresentation ψ p (a x) (e (e.symm (r • v)))
  rw [e.right_inv hr,map_smul,smul_smul,inv_mul_cancel₀ hrne,one_smul]

variable {ψ p}
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
variable (F : ActualOrbitLocalFactorization ψ p)

/-- The literal original native isotropy operator evaluated on the
actual kernel patch, not an independently selected representation. -/
def actualKernelIsotropyOperators (b : K) : E →L[ℝ] E :=
  (stabilizerRepresentation ψ p (actualKernelStabilizerPatch F b)).toContinuousLinearMap

/-- Genuine joint smoothness in the native kernel parameter. -/
theorem actualKernelIsotropyOperators_smoothOn :
    ContDiffOn ℝ ∞ (actualKernelIsotropyOperators F) (actualKernelPatchWindow F) :=
  actual_isotropy_family_smoothOn ψ p _ _ (actualKernelStabilizerPatch_smoothOn F)

/-- Operator-norm C∞, not merely pointwise continuity. -/
theorem actualKernelIsotropyOperators_smoothAt :
    ContDiffAt ℝ ∞ (actualKernelIsotropyOperators F) 0 :=
  ((actualKernelIsotropyOperators_smoothOn F) 0 (actualKernelPatchWindow_zero F)).contDiffAt
    ((actualKernelPatchWindow_open F).mem_nhds (actualKernelPatchWindow_zero F))

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G]
  [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- True identity operator at the actual subgroup unit. -/
theorem actualKernelIsotropyOperators_zero :
    actualKernelIsotropyOperators F 0 = ContinuousLinearMap.id ℝ E := by
  unfold actualKernelIsotropyOperators
  rw [actualKernelStabilizerPatch_zero,map_one]
  rfl

/-- An ACTUALLY DIFFERENTIATED continuous linear infinitesimal isotropy
operator on the literal native orbit kernel. Its construction uses no
native H Lie atlas and no supplied infinitesimal representation. -/
def actualKernelIsotropyDerivative : K →L[ℝ] (E →L[ℝ] E) :=
  fderiv ℝ (actualKernelIsotropyOperators F) 0

/-- Native derivative receipt for the constructed operator; all of its
smoothness is derived above from the original action. -/
theorem actualKernelIsotropyDerivative_hasFDerivAt :
    HasFDerivAt (actualKernelIsotropyOperators F) (actualKernelIsotropyDerivative F) 0 :=
  ((actualKernelIsotropyOperators_smoothAt F).differentiableAt (by simp)).hasFDerivAt

/-- Pointwise derivative of the ACTUAL original representation. -/
theorem actualKernelIsotropyDerivative_apply_hasFDerivAt (v : E) :
    HasFDerivAt (fun b ↦ actualKernelIsotropyOperators F b v)
      ((ContinuousLinearMap.apply ℝ E v).comp (actualKernelIsotropyDerivative F)) 0 :=
  (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp 0 (actualKernelIsotropyDerivative_hasFDerivAt F)

/-- Exact derivative along the ACTUALLY CONSTRUCTED original subgroup
curve, not an independently prescribed one-parameter representation. -/
theorem actualKernelIsotropyDerivative_actual_curve (b : K) :
    fderiv ℝ
      (fun t : ℝ ↦ (stabilizerRepresentation ψ p (actualKernelStabilizerCurve F b t)).toContinuousLinearMap)
      0 (1 : ℝ) = actualKernelIsotropyDerivative F b := by
  let L : ℝ →L[ℝ] K := (ContinuousLinearMap.id ℝ ℝ).smulRight b
  have hL0 : L 0 = 0 := map_zero L
  have hD := actualKernelIsotropyDerivative_hasFDerivAt F
  have hComp := (hL0.symm ▸ hD).comp (0 : ℝ) L.hasFDerivAt
  change fderiv ℝ ((actualKernelIsotropyOperators F) ∘ L) 0 (1 : ℝ) = actualKernelIsotropyDerivative F b
  rw [hComp.fderiv]
  change actualKernelIsotropyDerivative F ((1 : ℝ) • b) = actualKernelIsotropyDerivative F b
  rw [one_smul]

end CannasHarness.Chapter28ActualIsotropyKernelDerivative
