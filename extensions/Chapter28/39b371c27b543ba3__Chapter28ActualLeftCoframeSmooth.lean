import CannasHarness.Chapter28ActualNativeLeftCoframe

/-! True native all-chart C∞ of the original group's left coframe.
The proof differentiates an ACTUAL original-group difference map in
native coordinates at its unit, rather than assuming smooth raw
mfderiv coefficients or replacing the group by an additive model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualLeftCoframeSmooth
open CannasHarness.Chapter28ActualNativeLeftCoframe
variable {D G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)

/-- Literal native coframe coefficients in an actual inverse group chart. -/
def nativeLeftCoframeCoefficients (g₀ : G) (y : D) : D →L[ℝ] D :=
  (nativeLeftCoframe ((chartAt D g₀).symm y)).comp
    (mfderiv ID ID (chartAt D g₀).symm y)

/-- The ACTUAL original-group difference in two native chart variables. -/
def nativeChartDifference (g₀ : G) (z : D × D) : D :=
  (chartAt D (1 : G)) (((chartAt D g₀).symm z.1)⁻¹*((chartAt D g₀).symm z.2))

/-- The difference map is genuinely C∞ near every actual diagonal
chart point; no logarithmic/additive group chart is supplied. -/
theorem nativeChartDifference_smoothAt (g₀ : G) (y : D) (hy : y ∈ (chartAt D g₀).target) :
    ContDiffAt ℝ ∞ (nativeChartDifference g₀) (y,y) := by
  let c := chartAt D g₀
  have hc : ContMDiffAt ID ID ∞ c.symm y :=
    (contMDiffOn_chart_symm (I := ID) (n := ∞) y hy).contMDiffAt (c.open_target.mem_nhds hy)
  have hFst : ContMDiffAt 𝓘(ℝ,D×D) ID ∞ (fun z : D×D ↦ c.symm z.1) (y,y) :=
    hc.comp (y,y) contDiff_fst.contMDiff.contMDiffAt
  have hSnd : ContMDiffAt 𝓘(ℝ,D×D) ID ∞ (fun z : D×D ↦ c.symm z.2) (y,y) :=
    hc.comp (y,y) contDiff_snd.contMDiff.contMDiffAt
  have hMul := hFst.inv.mul hSnd
  have h0 : ((c.symm y)⁻¹*c.symm y : G) = 1 := inv_mul_cancel _
  have hChart : ContMDiffAt ID ID ∞ (chartAt D (1 : G)) ((c.symm y)⁻¹*c.symm y) := by
    rw [h0]
    exact (contMDiffOn_chart (I := ID) (1 : G) (mem_chart_source D 1)).contMDiffAt
      ((chartAt D (1 : G)).open_source.mem_nhds (mem_chart_source D 1))
  exact (hChart.comp (y,y) hMul).contDiffAt

/-- Exact native chain calculation: differentiating the genuine group
difference in its second variable gives the unchanged native coframe
composed with the actual inverse-chart differential. -/
theorem nativeChartDifference_partial_jet (g₀ : G) (y : D) (hy : y ∈ (chartAt D g₀).target) :
    nativeLeftCoframeCoefficients g₀ y =
      (fderiv ℝ (nativeChartDifference g₀) (y,y)).comp (ContinuousLinearMap.inr ℝ D D) := by
  let c := chartAt D g₀
  let c₀ := chartAt D (1 : G)
  let p := c.symm y
  let h : D → G := fun x ↦ p⁻¹*c.symm x
  have hc : MDifferentiableAt ID ID c.symm y :=
    ((contMDiffOn_chart_symm (I := ID) (n := ∞) y hy).contMDiffAt
      (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt ID ID (fun x : G ↦ p⁻¹*x) p :=
    (contMDiff_const.mul contMDiff_id : ContMDiff ID ID ∞ (fun x : G ↦ p⁻¹*x)).mdifferentiableAt (by simp)
  have hD := mfderiv_comp y hL hc
  change (mfderiv ID ID h y : D →L[ℝ] D) = nativeLeftCoframeCoefficients g₀ y at hD
  have h0 : h y = 1 := inv_mul_cancel p
  have hc₀ : MDifferentiableAt ID ID c₀ 1 :=
    (mdifferentiable_chart (1 : G)).mdifferentiableAt (mem_chart_source D 1)
  have hOuter := mfderiv_comp y (h0.symm ▸ hc₀) (hL.comp y hc)
  let dC (g : G) : D →L[ℝ] D := mfderiv ID ID c₀ g
  change (mfderiv ID ID (c₀ ∘ h) y : D →L[ℝ] D) =
    (dC (h y)).comp (mfderiv ID ID h y) at hOuter
  have hBase : dC (h y) = dC 1 := congrArg dC h0
  have hJet : dC 1 = ContinuousLinearMap.id ℝ D := by
    exact (mfderiv_extChartAt_self : mfderiv ID ID (extChartAt ID (1 : G)) 1 = ContinuousLinearMap.id ℝ D)
  rw [hBase,hJet,ContinuousLinearMap.id_comp,hD,mfderiv_eq_fderiv] at hOuter
  have hDiff := (nativeChartDifference_smoothAt g₀ y hy).differentiableAt (by simp)
  have hPair := hDiff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right y y)
  have hPairJet := hPair.fderiv
  change fderiv ℝ (fun x : D ↦ nativeChartDifference g₀ (y,x)) y =
    (fderiv ℝ (nativeChartDifference g₀) (y,y)).comp (ContinuousLinearMap.inr ℝ D D) at hPairJet
  change fderiv ℝ (fun x : D ↦ nativeChartDifference g₀ (y,x)) y = nativeLeftCoframeCoefficients g₀ y at hOuter
  exact hOuter.symm.trans hPairJet

/-- The constructed actual coframe is genuinely C∞ in EVERY native
chart. This is the precise one-form regularity, not the false assertion
that arbitrary preferred raw tangent coordinates vary globally smoothly. -/
theorem nativeLeftCoframeCoefficients_smooth (g₀ : G) :
    ContDiffOn ℝ ∞ (nativeLeftCoframeCoefficients g₀) (chartAt D g₀).target := by
  intro y hy
  have hH := nativeChartDifference_smoothAt g₀ y hy
  have hDer := hH.fderiv_right (show ∞+1 ≤ (∞ : ℕ∞ω) by simp)
  have hDiag : ContDiff ℝ ∞ (fun x : D ↦ (x,x)) := contDiff_id.prodMk contDiff_id
  have hComp := (hDer.comp (f := fun x : D ↦ (x,x)) y hDiag.contDiffAt).clm_comp
    (show ContDiffAt ℝ ∞ (fun _ : D ↦ ContinuousLinearMap.inr ℝ D D) y from contDiffAt_const)
  have hEq : (fun x : D ↦ (fderiv ℝ (nativeChartDifference g₀) (x,x)).comp
      (ContinuousLinearMap.inr ℝ D D)) =ᶠ[𝓝 y] nativeLeftCoframeCoefficients g₀ := by
    filter_upwards [(chartAt D g₀).open_target.mem_nhds hy] with x hx
    exact (nativeChartDifference_partial_jet g₀ x hx).symm
  exact (hComp.congr_of_eventuallyEq hEq.symm).contDiffWithinAt

end CannasHarness.Chapter28ActualLeftCoframeSmooth
