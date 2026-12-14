import CannasHarness.Chapter24ActualFirstLevelForm
import CannasHarness.Chapter24ActualSliceComplement

/-! A genuine centered local transverse parameter on the already
chosen manifold chart, with its precise native differential. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualNativeSliceParameter

variable {F K M : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace M] [ChartedSpace K M]
  (p : M) (T : F →L[ℝ] K)

local notation "IF" => 𝓘(ℝ,F)
local notation "IK" => 𝓘(ℝ,K)

/-- Put the given ambient tangent coordinates in the literal native
chart, without replacing the derivative of that chart by identity. -/
def nativeSliceCoordinates (v : F) : K :=
  let e := chartAt K p
  let D : K →L[ℝ] K := mfderiv IK IK (e : M → K) p
  e p + D (T v)

local notation "f" => nativeSliceCoordinates p T
local notation "c" => chartAt K p

theorem nativeSliceCoordinates_smooth : ContMDiff IF IK ∞ f := by
  let D : K →L[ℝ] K := mfderiv IK IK (c : M → K) p
  have hh : ContDiff ℝ ∞ (fun v : F ↦ c p + (D.comp T) v) :=
    contDiff_const.add (D.comp T).contDiff
  exact hh.contMDiff

/-- Actual open domain of the inverse-chart parametrization. -/
def nativeSliceDomain : Opens F :=
  ⟨f ⁻¹' (c).target,(c).open_target.preimage (nativeSliceCoordinates_smooth p T).continuous⟩

/-- True local parameter in the originally given native manifold. -/
def nativeSliceParameter : F → M := (c).symm ∘ f

local notation "U" => nativeSliceDomain p T
local notation "σ" => nativeSliceParameter p T

theorem native_slice_zero_mem : (0 : F) ∈ (U : Set F) := by
  change f 0 ∈ (c).target
  have h₀ : f 0 = c p := by simp [nativeSliceCoordinates]
  rw [h₀]
  exact (c).map_source (mem_chart_source K p)

theorem native_slice_parameter_zero : σ 0 = p := by
  change (c).symm (f 0) = p
  have h₀ : f 0 = c p := by simp [nativeSliceCoordinates]
  rw [h₀]
  exact (c).left_inv (mem_chart_source K p)

variable [IsManifold 𝓘(ℝ,K) ∞ M]

theorem native_slice_parameter_smoothOn : ContMDiffOn IF IK ∞ σ (U : Set F) :=
  (contMDiffOn_chart_symm (I := IK) (x := p)).comp (nativeSliceCoordinates_smooth p T).contMDiffOn
    (fun _ hx ↦ hx)

/-- The derivative of the real inverse chart cancels the real
forward derivative, giving the actual input inclusion T. -/
theorem native_slice_parameter_derivative :
    (mfderiv IF IK σ (0 : F) : F →L[ℝ] K) = T := by
  let D : K →L[ℝ] K := mfderiv IK IK (c : M → K) p
  let L : F →L[ℝ] K := D.comp T
  have hFD : HasFDerivAt f L (0 : F) := L.hasFDerivAt.const_add (c p)
  have hdf : (mfderiv IF IK f (0 : F) : F →L[ℝ] K) = L := by
    rw [mfderiv_eq_fderiv]
    exact hFD.fderiv
  have h₀ : f 0 = c p := by simp [nativeSliceCoordinates]
  have hP : c p ∈ (c).target := (c).map_source (mem_chart_source K p)
  have hcS : ContMDiffAt IK IK ∞ (c).symm (f 0) :=
    ((contMDiffOn_chart_symm (I := IK) (x := p)) (f 0) (h₀.symm ▸ hP)).contMDiffAt
      ((c).open_target.mem_nhds (h₀.symm ▸ hP))
  have hComp := mfderiv_comp (I := IF) (I' := IK) (I'' := IK) (0 : F)
    (hcS.mdifferentiableAt (by simp)) ((nativeSliceCoordinates_smooth p T).mdifferentiableAt (by simp))
  have hInv := (mdifferentiable_chart (I := IK) p).symm_comp_deriv (mem_chart_source K p)
  let ci : K → M := (c).symm
  let Q : K → K →L[ℝ] K := fun y ↦ mfderiv IK IK ci y
  let D' := Q (c p)
  have hLeft : D'.comp D = ContinuousLinearMap.id ℝ K := hInv
  let Df := Q (f 0)
  have hDf : Df = D' := congrArg Q h₀
  have hh : (mfderiv IF IK σ 0 : F →L[ℝ] K) = Df.comp (mfderiv IF IK f 0) := hComp
  calc
    _ = Df.comp (mfderiv IF IK f 0) := hh
    _ = D'.comp L := congrArg₂ (fun (B : K →L[ℝ] K) (J : F →L[ℝ] K) ↦ B.comp J) hDf hdf
    _ = (D'.comp D).comp T := (ContinuousLinearMap.comp_assoc D' D T).symm
    _ = T := by rw [hLeft,ContinuousLinearMap.id_comp]

#print axioms native_slice_zero_mem
#print axioms native_slice_parameter_zero
#print axioms native_slice_parameter_smoothOn
#print axioms native_slice_parameter_derivative
end CannasHarness.Smooth.Ch24ActualNativeSliceParameter

