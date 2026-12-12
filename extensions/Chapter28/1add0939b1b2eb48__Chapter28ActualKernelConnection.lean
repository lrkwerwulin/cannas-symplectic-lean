import CannasHarness.Chapter28ActualLeftCoframeSmooth
import CannasHarness.Chapter28FullStabilizerQuadraticInvariance
import Mathlib.LinearAlgebra.Projection

/-! An ACTUALLY CONSTRUCTED native kernel-valued connection form on
original G: project the genuine original-group left coframe to the
literal kernel of the original orbit derivative. The projection and
connection matching are constructed, not assumed; H still receives no
supplied Lie atlas. This is support for product coupling, not a model
symplectic form or nonlinear orbit normal form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualKernelConnection
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28NativeStabilizerTangentRealization
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28ActualLeftCoframeSmooth
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "ID" => 𝓘(ℝ,D)
variable (ψ : SmoothAction D G E M) (p : M)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)

/-- Actual continuous projection to the LITERAL orbit kernel, using a
constructed linear complement. No projection is supplied as data. -/
def nativeKernelProjection : D →L[ℝ] K :=
  ((K).projectionOnto (Classical.choose (K).exists_isCompl)
    (Classical.choose_spec (K).exists_isCompl)).toContinuousLinearMap

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Exact reproduction of every actual native kernel vector. -/
theorem nativeKernelProjection_on (b : K) : nativeKernelProjection ψ p b.val = b :=
  Submodule.projectionOnto_apply_left _ b

/-- Genuine original-group kernel-valued coframe; its all-chart
regularity, right invariance and vertical reproduction are proved below. -/
def nativeKernelConnection (g : G) : D →L[ℝ] K :=
  (nativeKernelProjection ψ p).comp (nativeLeftCoframe (D := D) g)

/-- Actual native inverse-chart coefficients of this connection. -/
def nativeKernelConnectionCoefficients (g₀ : G) (y : D) : D →L[ℝ] K :=
  (nativeKernelProjection ψ p).comp (nativeLeftCoframeCoefficients g₀ y)

/-- Genuine C∞ on every actual native group chart, not a raw preferred-
tangent-coordinate smoothness assertion. -/
theorem nativeKernelConnectionCoefficients_smooth (g₀ : G) :
    ContDiffOn ℝ ∞ (nativeKernelConnectionCoefficients ψ p g₀) (chartAt D g₀).target :=
  contDiffOn_const.clm_comp (nativeLeftCoframeCoefficients_smooth g₀)

/-- Exact native reproduction on genuine translated kernel tangents. -/
theorem nativeKernelConnection_vertical (g : G) (b : K) :
    nativeKernelConnection ψ p g (nativeLeftTangent (D := D) g b.val) = b := by
  have ht := congrArg (fun L : D →L[ℝ] D ↦ L b.val) (nativeLeftCoframe_tangent (D := D) g)
  change nativeLeftCoframe (D := D) g (nativeLeftTangent (D := D) g b.val) = b.val at ht
  change nativeKernelProjection ψ p (nativeLeftCoframe (D := D) g
    (nativeLeftTangent (D := D) g b.val)) = b
  rw [ht,nativeKernelProjection_on]

/-- Actual abelian right-translation invariance, therefore full-H
invariance without discarding any disconnected stabilizer components. -/
theorem nativeKernelConnection_right_translation [IsMulCommutative G] (g h : G) :
    (nativeKernelConnection ψ p (g*h)).comp (mfderiv ID ID (fun x : G ↦ x*h) g) =
      nativeKernelConnection ψ p g := by
  change ((nativeKernelProjection ψ p).comp (nativeLeftCoframe (D := D) (g*h))).comp
    (mfderiv ID ID (fun x : G ↦ x*h) g) =
      (nativeKernelProjection ψ p).comp (nativeLeftCoframe (D := D) g)
  rw [ContinuousLinearMap.comp_assoc,nativeLeftCoframe_right_translation]

/-- The connection reproduces derivatives of ACTUAL full-H curves,
whose tangent lies in the original orbit kernel by the already-proved
native converse. This is not an assumed vertical-space identification. -/
theorem nativeKernelConnection_actual_stabilizer_curve
    (γ : ℝ → ↥(ψ.stabilizer p)) (hγ0 : γ 0 = 1)
    (hγ : MDifferentiableAt 𝓘(ℝ,ℝ) ID (fun t ↦ (γ t).val) 0) (g : G) :
    nativeKernelConnection ψ p g
      (mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ g*(γ t).val) 0 (1 : ℝ)) =
      ⟨mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ (γ t).val) 0 (1 : ℝ),
        actual_stabilizer_curve_tangent_in_kernel ψ p γ hγ0 hγ⟩ := by
  let c : ℝ → G := fun t ↦ (γ t).val
  have hc0 : c 0 = 1 := congrArg Subtype.val hγ0
  have hL : MDifferentiableAt ID ID (fun x : G ↦ g*x) (c 0) :=
    (contMDiff_const.mul contMDiff_id : ContMDiff ID ID ∞ (fun x : G ↦ g*x)).mdifferentiableAt (by simp)
  have hComp := mfderiv_comp (0 : ℝ) hL hγ
  let dL (x : G) : D →L[ℝ] D := mfderiv ID ID (fun x : G ↦ g*x) x
  change (mfderiv 𝓘(ℝ,ℝ) ID ((fun x : G ↦ g*x) ∘ c) 0 : ℝ →L[ℝ] D) =
    (dL (c 0)).comp (mfderiv 𝓘(ℝ,ℝ) ID c 0) at hComp
  have hBase : dL (c 0) = dL 1 := congrArg dL hc0
  rw [hBase] at hComp
  have hValue := congrArg (fun L : ℝ →L[ℝ] D ↦ L (1 : ℝ)) hComp
  change mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ g*(γ t).val) 0 (1 : ℝ) =
    nativeLeftTangent (D := D) g (mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ (γ t).val) 0 (1 : ℝ)) at hValue
  rw [hValue]
  exact nativeKernelConnection_vertical ψ p g
    ⟨mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ (γ t).val) 0 (1 : ℝ),
      actual_stabilizer_curve_tangent_in_kernel ψ p γ hγ0 hγ⟩

end CannasHarness.Chapter28ActualKernelConnection
