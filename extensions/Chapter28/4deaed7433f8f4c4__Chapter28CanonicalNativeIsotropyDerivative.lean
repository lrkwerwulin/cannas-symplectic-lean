import CannasHarness.Chapter28ActualSliceQuadraticMomentum
import CannasHarness.Chapter28ActualStabilizerChartTangent

/-! Canonical independence of the GENUINELY DIFFERENTIATED original
stabilizer action from the chosen kernel patch. The proof constructs
true ambient smooth extensions of every evaluated native operator;
no ambient extension/derivative matching or H Lie atlas is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalNativeIsotropyDerivative
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualStabilizerChartTangent
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
variable (ψ : SmoothAction D G E M) (p : M)

/-- Construct an ACTUAL ambient-G smooth extension at the native unit
of each evaluated full-H isotropy operator. The normalized Bochner
chart and rescaling vector are constructed internally. -/
theorem exists_actual_isotropy_vector_extension (v : E) :
    ∃ f : G → E, ContMDiffAt ID IE ∞ f 1 ∧
      ∀ h : ↥(ψ.stabilizer p), f h.val = stabilizerRepresentation ψ p h v := by
  obtain ⟨e,hp,h0,hF,_,hInv,hEq,_,_⟩ := exists_native_normalized_stabilizer_bochner_chart ψ p
  have h0t : (0 : E) ∈ e.target := by rw [← h0]; exact e.map_source hp
  have hNear : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), r • v ∈ e.target := by
    have hc : Continuous (fun r : ℝ ↦ r • v) := continuous_id.smul continuous_const
    have hc0 : ContinuousAt (fun r : ℝ ↦ r • v) 0 := hc.continuousAt
    change Tendsto (fun r : ℝ ↦ r • v) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • v)) at hc0
    have ht : Tendsto (fun r : ℝ ↦ r • v) (𝓝 (0 : ℝ)) (𝓝 (0 : E)) := by
      simpa only [zero_smul] using hc0
    exact ht (e.open_target.mem_nhds h0t)
  have hNear' : ∀ᶠ r : ℝ in 𝓝[≠] (0 : ℝ), r • v ∈ e.target := hNear.filter_mono nhdsWithin_le_nhds
  have hNe : ∀ᶠ r : ℝ in 𝓝[≠] (0 : ℝ), r ≠ 0 := self_mem_nhdsWithin
  obtain ⟨r,hr,hrne⟩ := (hNear'.and hNe).exists
  let q := e.symm (r • v)
  have hq : q ∈ e.source := e.map_target hr
  let f : G → E := fun g ↦ r⁻¹ • e (ψ.action g q)
  have hAction : ContMDiffAt ID IE ∞ (fun g : G ↦ ψ.action g q) 1 :=
    (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt
  have hChart : ContMDiffAt IE IE ∞ e (ψ.action 1 q) := by
    rw [ψ.one]
    exact (hF q hq).contMDiffAt (e.open_source.mem_nhds hq)
  have hScale : ContMDiff IE IE ∞ (fun x : E ↦ r⁻¹ • x) :=
    (contDiff_const.smul contDiff_id : ContDiff ℝ ∞ (fun x : E ↦ r⁻¹ • x)).contMDiff
  refine ⟨f,hScale.contMDiffAt.comp 1 (hChart.comp 1 hAction),?_⟩
  intro h
  change r⁻¹ • e (ψ.action h.val q) = stabilizerRepresentation ψ p h v
  rw [hEq h q hq]
  change r⁻¹ • stabilizerRepresentation ψ p h (e (e.symm (r • v))) = _
  rw [e.right_inv hr,map_smul,smul_smul,inv_mul_cancel₀ hrne,one_smul]

variable {ψ p}
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)

/-- Any true ambient smooth extension of an evaluated original isotropy
operator computes the new native derivative on every literal kernel
vector. The actual constructed kernel patch has inclusion jet. -/
theorem actual_isotropy_derivative_from_extension
    (F : ActualOrbitLocalFactorization ψ p) (v : E) (f : G → E)
    (hf : MDifferentiableAt ID IE f 1)
    (hEq : ∀ h : ↥(ψ.stabilizer p), f h.val = stabilizerRepresentation ψ p h v)
    (b : K) : actualKernelIsotropyDerivative F b v = mfderiv ID IE f 1 b.val := by
  let a : K → G := fun x ↦ (actualKernelStabilizerPatch F x).val
  have ha0 : a 0 = 1 := congrArg Subtype.val (actualKernelStabilizerPatch_zero F)
  have ha : MDifferentiableAt 𝓘(ℝ,K) ID a 0 :=
    (actualKernelStabilizerPatch_smoothAt F).mdifferentiableAt (by simp)
  have hComp := mfderiv_comp (0 : K) (ha0.symm ▸ hf) ha
  let df (g : G) : D →L[ℝ] E := mfderiv ID IE f g
  change (mfderiv 𝓘(ℝ,K) IE (f ∘ a) 0 : K →L[ℝ] E) =
    (df (a 0)).comp (mfderiv 𝓘(ℝ,K) ID a 0) at hComp
  have hFun : (f ∘ a) = fun x : K ↦ actualKernelIsotropyOperators F x v :=
    funext fun x ↦ hEq (actualKernelStabilizerPatch F x)
  have hJet : fderiv ℝ (fun x : K ↦ actualKernelIsotropyOperators F x v) 0 =
      (ContinuousLinearMap.apply ℝ E v).comp (actualKernelIsotropyDerivative F) :=
    (actualKernelIsotropyDerivative_apply_hasFDerivAt F v).fderiv
  have hBase : df (a 0) = df 1 := congrArg df ha0
  rw [hFun,mfderiv_eq_fderiv,hJet,hBase,actualKernelStabilizerPatch_native_jet] at hComp
  exact congrArg (fun L : K →L[ℝ] E ↦ L b) hComp

/-- CANONICAL independence: every genuinely constructed original
readout/kernel-patch choice differentiates to exactly the same actual
native isotropy operator on the same literal original orbit kernel. -/
theorem actualKernelIsotropyDerivative_independent
    (F F' : ActualOrbitLocalFactorization ψ p) :
    actualKernelIsotropyDerivative F = actualKernelIsotropyDerivative F' := by
  ext b v
  obtain ⟨f,hf,hEq⟩ := exists_actual_isotropy_vector_extension ψ p v
  rw [actual_isotropy_derivative_from_extension F v f (hf.mdifferentiableAt (by simp)) hEq b,
    actual_isotropy_derivative_from_extension F' v f (hf.mdifferentiableAt (by simp)) hEq b]

/-- The actual quadratic coefficients are likewise independent of the
chosen genuine original readout/kernel patch, not merely isomorphic. -/
theorem actualSliceQuadraticMomentum_independent
    (F F' : ActualOrbitLocalFactorization ψ p) (B : LinearMap.BilinForm ℝ E)
    (W : Submodule ℝ E) (w : W) :
    actualSliceQuadraticMomentum F B W w = actualSliceQuadraticMomentum F' B W w := by
  ext b
  rw [actualSliceQuadraticMomentum_actual,actualSliceQuadraticMomentum_actual,
    actualKernelIsotropyDerivative_independent F F']

end CannasHarness.Chapter28CanonicalNativeIsotropyDerivative
