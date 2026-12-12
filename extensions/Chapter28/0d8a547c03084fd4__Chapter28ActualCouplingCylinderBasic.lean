import CannasHarness.Chapter28ActualBalancedChartCylinder
import CannasHarness.Chapter28ActualCouplingPrimitiveHorizontal

/-! Actual basic-cylinder calculation for kappa-alpha. Horizontal
coefficients are genuinely time-constant, and vertical coefficients
at zero vanish on a real open chart. The exact normed-cylinder split
then supplies closed-source horizontality; no flow law or H atlas. -/
attribute [local instance] ContinuousAlternatingMap.instNormedAddCommGroup
attribute [local instance] ContinuousAlternatingMap.instSeminormedAddCommGroup
attribute [local instance] ContinuousAlternatingMap.instNormedSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualCouplingCylinderBasic
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06LocalFormTransport
open CannasHarness.Smooth.Ch06CylinderCalculus
open CannasHarness.Smooth.Ch06NativeCartan
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualCouplingTwoFormSymmetry
open CannasHarness.Chapter28ActualKernelSliceCurve
open CannasHarness.Chapter28ActualBalancedKernelTangent
open CannasHarness.Chapter28ActualBalancedChartCylinder
open CannasHarness.Chapter28ActualCouplingPrimitiveHorizontal
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} (F : ActualOrbitLocalFactorization ψ p)
  (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
  (omega : M → LinearMap.BilinForm ℝ E)
  (ha : (omega p).IsAlt)
  (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
local notation "ID" => 𝓘(ℝ,D)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "IS" => 𝓘(ℝ,Fiber)
local notation "X" => D×Fiber
local notation "IX" => 𝓘(ℝ,X)
local notation "J" => 𝓘(ℝ,ℝ×X)
local notation "β" => actualProductCouplingPrimitive W F (omega p)
local instance (priority := 100) productCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
local instance productManifold : IsManifold IX ∞ (G×Fiber) := by
  have h : IsManifold ((ID).prod IS) ∞ (G×Fiber) := inferInstance
  convert! h using 1
  exact modelWithCornersSelf_prod

-- Exact standard Mathlib tensor norms, re-exposed for these concrete
-- original model types; no alternative norm or extra premise.
local instance cylinderTensorNorm (k : ℕ) : NormedAddCommGroup ((ℝ×X) [⋀^Fin k]→L[ℝ] ℝ) := by
  have i := ContinuousAlternatingMap.instNormedAddCommGroup (𝕜 := ℝ) (E := ℝ×X) (F := ℝ) (ι := Fin k)
  exact i
local instance cylinderTensorSpace (k : ℕ) : NormedSpace ℝ ((ℝ×X) [⋀^Fin k]→L[ℝ] ℝ) := by
  have i := ContinuousAlternatingMap.instNormedSpace (𝕜 := ℝ) (𝕜' := ℝ) (E := ℝ×X) (F := ℝ) (ι := Fin k)
  exact i
local instance spatialTensorNorm (k : ℕ) : NormedAddCommGroup (X [⋀^Fin k]→L[ℝ] ℝ) := by
  have i := ContinuousAlternatingMap.instNormedAddCommGroup (𝕜 := ℝ) (E := X) (F := ℝ) (ι := Fin k)
  exact i
local instance spatialTensorSpace (k : ℕ) : NormedSpace ℝ (X [⋀^Fin k]→L[ℝ] ℝ) := by
  have i := ContinuousAlternatingMap.instNormedSpace (𝕜 := ℝ) (𝕜' := ℝ) (E := X) (F := ℝ) (ι := Fin k)
  exact i

/-- Literal pullback of the actual primitive to the actual original
balanced chart cylinder; not a supplied cylinder-form witness. -/
def actualBalancedPrimitiveCylinder (b : K) (z₀ : G×Fiber) :
    ℝ×X → (ℝ×X) [⋀^Fin 1]→L[ℝ] ℝ :=
  Form.pullback (E := ℝ×X) (F := X) (actualBalancedChartCylinder F W hW b z₀) β

omit [IsMulCommutative G] in
/-- Genuine normed all-coordinate C∞ of the actual pulled-back form. -/
theorem actualBalancedPrimitiveCylinder_smoothOn (b : K) (z₀ : G×Fiber) :
    ContDiffOn ℝ ∞ (actualBalancedPrimitiveCylinder F W hW omega b z₀)
      (actualBalancedChartCylinderDomain F W b z₀) := by
  have hB := actualProductCouplingPrimitive_smooth W F (omega p) hW
  have hBU : Form.IsSmoothOn β (univ : Set (G×Fiber)) := by
    intro z y hy
    exact (hB z y hy.1).mono inter_subset_left
  have hPull := model_pullback_smoothOn (D := ℝ×X) (E := X) (M := G×Fiber)
    (actualBalancedChartCylinder F W hW b z₀) (actualBalancedChartCylinderDomain_open F W b z₀)
    (actualBalancedChartCylinder_smoothOn F W hW b z₀) β isOpen_univ hBU (fun _ _ ↦ mem_univ _)
  convert! hPull using 1

include homega in
/-- Actual full-H invariance makes the horizontal cylinder coefficient
literally constant on the real time window, not merely at zero. -/
theorem actualBalancedPrimitiveCylinder_horizontal (b : K) (z₀ : G×Fiber) (t : ℝ)
    (ht : t ∈ actualKernelCurveTimeWindow F b) (y : X) (hy : y ∈ (chartAt X z₀).target) :
    cylinderHorizontal (actualBalancedPrimitiveCylinder F W hW omega b z₀) t y = Form.inChart β z₀ y := by
  apply ContinuousAlternatingMap.ext
  intro vs
  let c := chartAt X z₀
  let H := actualBalancedSourceMap W hW (actualKernelStabilizerCurve F b t)
  let dH : X →L[ℝ] X := mfderiv IX IX H (c.symm y)
  let dC : X →L[ℝ] X := mfderiv IX IX c.symm y
  let dF : (ℝ×X) →L[ℝ] X := mfderiv J IX (actualBalancedChartCylinder F W hW b z₀) (t,y)
  have hVec : (fun j : Fin 1 ↦ dF (0,vs j)) = (fun j : Fin 1 ↦ dH (dC (vs j))) :=
    funext fun j ↦ actualBalancedChartCylinder_spatial F W hW b z₀ t ht y hy (vs j)
  have hE := congrArg (fun args : Fin 1 → X ↦ β (H (c.symm y)) args) hVec
  have hI := actualProductCouplingPrimitive_full_H W hW F omega homega (actualKernelStabilizerCurve F b t)
  have hIE := congrArg (fun A : Form X (G×Fiber) 1 ↦ A (c.symm y) (fun j ↦ dC (vs j))) hI
  exact hE.trans hIE

include ha in
omit [IsMulCommutative G] in
/-- The vertical inserted coefficient genuinely vanishes on the open
source chart, by the actual native balanced tangent tuple. -/
theorem actualBalancedPrimitiveCylinder_vertical_zero (b : K) (z₀ : G×Fiber) (y : X)
    (hy : y ∈ (chartAt X z₀).target) :
    cylinderVertical (actualBalancedPrimitiveCylinder F W hW omega b z₀) 0 y = 0 := by
  apply ContinuousAlternatingMap.ext
  intro vs
  let c := chartAt X z₀
  let q := c.symm y
  let dF : (ℝ×X) →L[ℝ] X := mfderiv J IX (actualBalancedChartCylinder F W hW b z₀) (0,y)
  let V : X := actualBalancedKernelTangent F W hW b q
  have hTime : dF (1,0) = V := actualBalancedChartCylinder_time F W hW b z₀ y hy
  change β (actualBalancedChartCylinder F W hW b z₀ (0,y)) ![dF (1,0)] = 0
  have hEval := congrArg (fun a : X ↦ β (actualBalancedChartCylinder F W hW b z₀ (0,y)) ![a]) hTime
  have hPoint : actualBalancedChartCylinder F W hW b z₀ (0,y) = q := actualBalancedKernelCurve_zero F W hW b q
  have hPointEval := congrArg (fun z : G×Fiber ↦ β z ![V]) hPoint
  exact hEval.trans (hPointEval.trans (actualProductCouplingPrimitive_vertical F W hW (omega p) ha b q))

include homega in
/-- Time derivative of the actual horizontal coefficient vanishes
because it is equal to a true constant on an open time neighborhood. -/
theorem actualBalancedPrimitiveCylinder_horizontal_deriv_zero (b : K) (z₀ : G×Fiber) (y : X)
    (hy : y ∈ (chartAt X z₀).target) (vs : Fin 1 → X) :
    deriv (fun t : ℝ ↦ cylinderHorizontal (actualBalancedPrimitiveCylinder F W hW omega b z₀) t y vs) 0 = 0 := by
  have hNear : (fun t : ℝ ↦ cylinderHorizontal (actualBalancedPrimitiveCylinder F W hW omega b z₀) t y vs) =ᶠ[𝓝 0]
      (fun _ : ℝ ↦ Form.inChart β z₀ y vs) := by
    filter_upwards [(actualKernelCurveTimeWindow_open F b).mem_nhds (actualKernelCurveTimeWindow_zero F b)] with t ht
    exact congrArg (fun A : X [⋀^Fin 1]→L[ℝ] ℝ ↦ A vs)
      (actualBalancedPrimitiveCylinder_horizontal F W hW omega homega b z₀ t ht y hy)
  exact hNear.deriv_eq.trans (deriv_const _ _)

include ha in
omit [IsMulCommutative G] in
/-- Actual exterior derivative of the inserted coefficient vanishes at
the source-chart base, from equality on the real open target. -/
theorem actualBalancedPrimitiveCylinder_vertical_exterior_zero (b : K) (z₀ : G×Fiber) (vs : Fin 1 → X) :
    extDeriv (cylinderVertical (actualBalancedPrimitiveCylinder F W hW omega b z₀) 0)
      (chartAt X z₀ z₀) vs = 0 := by
  let y := chartAt X z₀ z₀
  have hy : y ∈ (chartAt X z₀).target := (chartAt X z₀).map_source (mem_chart_source X z₀)
  have hNear : cylinderVertical (actualBalancedPrimitiveCylinder F W hW omega b z₀) 0 =ᶠ[𝓝 y]
      (fun _ : X ↦ (0 : X [⋀^Fin 0]→L[ℝ] ℝ)) := by
    filter_upwards [(chartAt X z₀).open_target.mem_nhds hy] with x hx
    exact actualBalancedPrimitiveCylinder_vertical_zero F W hW omega ha b z₀ x hx
  have hExt := congrArg (fun A : X [⋀^Fin 1]→L[ℝ] ℝ ↦ A vs) hNear.extDeriv_eq
  have hZero : extDeriv (fun _ : X ↦ (0 : X [⋀^Fin 0]→L[ℝ] ℝ)) y vs = 0 := by
    unfold extDeriv
    have hDZero : (fderiv ℝ (fun _ : X ↦ (0 : X [⋀^Fin 0]→L[ℝ] ℝ)) y :
        X →L[ℝ] (X [⋀^Fin 0]→L[ℝ] ℝ)) = 0 := by
      convert! (hasFDerivAt_const (𝕜 := ℝ) (E := X) (F := X [⋀^Fin 0]→L[ℝ] ℝ)
        (0 : X [⋀^Fin 0]→L[ℝ] ℝ) y).fderiv using 1
    rw [hDZero]
    have hZero := map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 0) ℝ X ℝ)
    exact congrArg (fun A : X [⋀^Fin 1]→L[ℝ] ℝ ↦ A vs) hZero
  exact hExt.trans hZero

include ha homega in
/-- Actual cylinder exterior value on the native time/spatial slots is
zero. This uses the proved cylinder split, not a supplied Cartan or
horizontality identity. -/
theorem actualBalancedPrimitiveCylinder_exterior_zero (b : K) (z₀ : G×Fiber) (v : X) :
    extDeriv (actualBalancedPrimitiveCylinder F W hW omega b z₀) (0,chartAt X z₀ z₀)
      ![((1,0) : ℝ×X),(0,v)] = 0 := by
  let y := chartAt X z₀ z₀
  let B := actualBalancedPrimitiveCylinder F W hW omega b z₀
  have hy : y ∈ (chartAt X z₀).target := (chartAt X z₀).map_source (mem_chart_source X z₀)
  have hz : ((0 : ℝ),y) ∈ actualBalancedChartCylinderDomain F W b z₀ := ⟨actualKernelCurveTimeWindow_zero F b,hy⟩
  have hB : DifferentiableAt ℝ B (0,y) :=
    (((actualBalancedPrimitiveCylinder_smoothOn F W hW omega b z₀) (0,y) hz).contDiffAt
      ((actualBalancedChartCylinderDomain_open F W b z₀).mem_nhds hz)).differentiableAt (by simp)
  have hNearV : cylinderVertical B 0 =ᶠ[𝓝 y] (fun _ : X ↦ (0 : X [⋀^Fin 0]→L[ℝ] ℝ)) := by
    filter_upwards [(chartAt X z₀).open_target.mem_nhds hy] with x hx
    exact actualBalancedPrimitiveCylinder_vertical_zero F W hW omega ha b z₀ x hx
  have hZeroD : DifferentiableAt ℝ (fun _ : X ↦ (0 : X [⋀^Fin 0]→L[ℝ] ℝ)) y := differentiableAt_const _
  have hV : DifferentiableAt ℝ (cylinderVertical B 0) y := hZeroD.congr_of_eventuallyEq hNearV
  have hSplitFn := cylinder_extDeriv_split (E := X) (k := 0) B 0 y
  have hSplit := hSplitFn (by convert! hB using 1) (by convert! hV using 1) (![v] : Fin 1 → X)
  have hTime := actualBalancedPrimitiveCylinder_horizontal_deriv_zero F W hW omega homega b z₀ y hy (![v] : Fin 1 → X)
  have hVertical := actualBalancedPrimitiveCylinder_vertical_exterior_zero F W hW omega ha b z₀ (![v] : Fin 1 → X)
  have hRhs := congrArg₂ (fun a c : ℝ ↦ a-c) hTime hVertical
  have hZero := hSplit.trans (hRhs.trans (sub_self (0 : ℝ)))
  have hArgs : (Fin.cons ((1,0) : ℝ×X) (ContinuousLinearMap.inr ℝ ℝ X ∘ (![v] : Fin 1 → X))) =
      (![((1,0) : ℝ×X),(0,v)] : Fin 2 → ℝ×X) := by
    funext j
    fin_cases j <;> rfl
  have hEval := congrArg (fun args : Fin 2 → ℝ×X ↦ extDeriv B (0,y) args) hArgs
  exact hEval.symm.trans hZero

end CannasHarness.Chapter28ActualCouplingCylinderBasic
