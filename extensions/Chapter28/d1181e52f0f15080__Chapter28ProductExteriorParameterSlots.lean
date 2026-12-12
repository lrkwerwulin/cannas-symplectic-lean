import CannasHarness.Chapter28NativeParameterExterior
import CannasHarness.Chapter06NativeCartan

/-! Genuine exterior mixed slots of the native original-group product
potential. The pure parameter direction is not a supplied model jet. -/
attribute [local instance] ContinuousAlternatingMap.instNormedAddCommGroup
attribute [local instance] ContinuousAlternatingMap.instSeminormedAddCommGroup
attribute [local instance] ContinuousAlternatingMap.instNormedSpace
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ProductExteriorParameterSlots
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28NativeParameterExterior
open CannasHarness.Chapter28ActualLeftCoframeSmooth
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Smooth.Ch06NativeCartan
variable {D G S : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IS" => 𝓘(ℝ,S)
local notation "X" => D×S
local notation "IX" => 𝓘(ℝ,X)
local instance (priority := 100) productCharts : ChartedSpace X (G×S) :=
  nativeProductChartedSpace (D := D) (G := G) (S := S)
local instance productManifold : IsManifold IX ∞ (G×S) := by
  have h : IsManifold ((ID).prod IS) ∞ (G×S) := inferInstance
  convert! h using 1
  exact modelWithCornersSelf_prod

/-- Literal exterior scalar-evaluation rule, retaining both signs. -/
theorem extDeriv_one_apply {A : X → X [⋀^Fin 1]→L[ℝ] ℝ} {y : X}
    (hA : DifferentiableAt ℝ A y) (u v : X) :
    extDeriv (𝕜 := ℝ) A y ![u,v] =
      fderiv ℝ (fun x ↦ A x ![v]) y u - fderiv ℝ (fun x ↦ A x ![u]) y v := by
  rw [extDeriv_apply hA,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul]
  have h0 : (0 : Fin 2).removeNth ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h1 : (1 : Fin 2).removeNth ![u,v] = ![u] := by funext i; fin_cases i; rfl
  rw [h0,h1]
  rfl

/-- Genuine derivative of an evaluated smooth coefficient on a
pure parameter line. The original group-chart coordinate is fixed. -/
theorem coefficient_parameter_derivative
    (m : S → D →L[ℝ] ℝ) (hm : ContDiff ℝ ∞ m)
    (T : D → D →L[ℝ] D) (y : X) (u : D) (eta : S)
    (hT : DifferentiableAt ℝ T y.1) :
    fderiv ℝ (fun x : X ↦ m x.2 (T x.1 u)) y (0,eta) =
      fderiv ℝ m y.2 eta (T y.1 u) := by
  have hM := ((hm.differentiable (by simp)).differentiableAt).hasFDerivAt.comp y
    (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
  have hTc := hT.hasFDerivAt.comp y (hasFDerivAt_fst (𝕜 := ℝ) (p := y))
  have hTu := hTc.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (x := y) u)
  have hF := hM.clm_apply hTu
  have hValue := congrArg (fun L : X →L[ℝ] ℝ ↦ L (0,eta)) hF.fderiv
  simpa using hValue

/-- Exact native chart mixed parameter slot. No derivative of the group
coframe is assumed; the parameter line fixes its original group coordinate. -/
theorem nativeProductLeftPotential_exterior_chart_parameter
    (m : S → D →L[ℝ] ℝ) (hm : ContDiff ℝ ∞ m)
    (z : G×S) (y : X) (hy : y ∈ (chartAt X z).target) (u : X) (eta : S) :
    extDeriv (𝕜 := ℝ) (Form.inChart (nativeProductLeftPotential m) z) y ![u,(0,eta)] =
      -fderiv ℝ m y.2 eta (nativeLeftCoframeCoefficients z.1 y.1 u.1) := by
  let A : X → X [⋀^Fin 1]→L[ℝ] ℝ := Form.inChart (nativeProductLeftPotential m) z
  have hA : DifferentiableAt ℝ A y :=
    (((nativeProductLeftPotential_smooth (G := G) m hm) z y hy).contDiffAt
      ((chartAt X z).open_target.mem_nhds hy)).differentiableAt (by simp)
  have hZero : (fun x : X ↦ A x ![(0,eta)]) =ᶠ[𝓝 y] (fun _ : X ↦ (0 : ℝ)) := by
    filter_upwards [(chartAt X z).open_target.mem_nhds hy] with x hx
    change Form.inChart (nativeProductLeftPotential m) z x ![(0,eta)] = 0
    rw [nativeProductLeftPotential_chart m z x hx]
    change m x.2 (nativeLeftCoframeCoefficients z.1 x.1 0) = 0
    simp
  have hEval : (fun x : X ↦ A x ![u]) =ᶠ[𝓝 y]
      (fun x : X ↦ m x.2 (nativeLeftCoframeCoefficients z.1 x.1 u.1)) := by
    filter_upwards [(chartAt X z).open_target.mem_nhds hy] with x hx
    change Form.inChart (nativeProductLeftPotential m) z x ![u] = _
    rw [nativeProductLeftPotential_chart m z x hx]
    rfl
  have hT := ((nativeLeftCoframeCoefficients_smooth z.1 y.1 hy.1).contDiffAt
    ((chartAt D z.1).open_target.mem_nhds hy.1)).differentiableAt (by simp)
  have hMix := extDeriv_one_apply hA u (0,eta)
  have hZ : fderiv ℝ (fun _ : X ↦ (0 : ℝ)) y = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (x := y) (0 : ℝ)).fderiv
  rw [hZero.fderiv_eq,hEval.fderiv_eq,hZ,zero_apply,zero_sub] at hMix
  exact hMix.trans (congrArg Neg.neg (coefficient_parameter_derivative m hm
    (nativeLeftCoframeCoefficients z.1) y u.1 eta hT))

/-- Native mixed slot on the original product, with its actual left
coframe. No abstract or supplied group-coordinate comparison occurs. -/
theorem nativeProductLeftPotential_exterior_parameter
    (m : S → D →L[ℝ] ℝ) (hm : ContDiff ℝ ∞ m)
    (z : G×S) (u : X) (eta : S) :
    (nativeProductLeftPotential m).exteriorDerivative z ![u,(0,eta)] =
      -fderiv ℝ m z.2 eta (nativeLeftCoframe (D := D) z.1 u.1) := by
  rw [exterior_at_base]
  have h := nativeProductLeftPotential_exterior_chart_parameter m hm z (chartAt X z z)
    ((chartAt X z).map_source (mem_chart_source X z)) u eta
  have hs : (chartAt X z z).2 = z.2 := by
    change chartAt S z.2 z.2 = z.2
    rw [chartAt_self_eq]
    rfl
  have hT : nativeLeftCoframeCoefficients z.1 (chartAt X z z).1 = nativeLeftCoframe (D := D) z.1 := by
    have hp : (chartAt D z.1).symm (chartAt D z.1 z.1) = z.1 :=
      (chartAt D z.1).left_inv (mem_chart_source D z.1)
    have hJ : (mfderiv ID ID (chartAt D z.1).symm (chartAt D z.1 z.1) : D →L[ℝ] D) =
        ContinuousLinearMap.id ℝ D := by
      have hInv := CannasHarness.Smooth.Ch06PullbackCalculus.chart_inverse_base (E := D) (M := G) z.1
      exact hInv
    have hC := congrArg₂ (fun q : G ↦ fun L : D →L[ℝ] D ↦
      (nativeLeftCoframe (D := D) q).comp L) hp hJ
    exact hC.trans (ContinuousLinearMap.comp_id _)

  rw [hs,hT] at h
  exact h

end CannasHarness.Chapter28ProductExteriorParameterSlots
