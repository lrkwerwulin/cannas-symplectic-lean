import CannasHarness.Chapter24ActualHW18LevelCanonicalReduction

/-! The actual nonzero spherical-pendulum orbit quotient itself carries
the smooth canonical form in one genuine height-momentum chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Bundle ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance ch24ReducedSymplecticFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
abbrev PendulumReducedModel := ℝ × ℝ
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JZ" => 𝓘(ℝ,PendulumReducedModel)

def pendulumReducedOpen : TopologicalSpace.Opens PendulumReducedModel :=
  ⟨Prod.fst ⁻¹' Ioo (-1 : ℝ) 1,isOpen_Ioo.preimage continuous_fst⟩

def pendulumReducedOpenCoordinates : PendulumReducedCoordinates ≃ₜ pendulumReducedOpen where
  toFun x := ⟨(x.1.val,x.2),x.1.property⟩
  invFun x := (⟨x.val.1,x.property⟩,x.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
  continuous_invFun := (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val))

def actualPendulumReducedOpen {j : ℝ} (hj : j ≠ 0) :
    ActualPendulumOrbit j ≃ₜ pendulumReducedOpen :=
  (actualPendulumReducedHeightMomentum hj).trans pendulumReducedOpenCoordinates

def actualPendulumReducedChart {j : ℝ} (hj : j ≠ 0) (p : ActualPendulumOrbit j) :
    PendulumReducedModel := (actualPendulumReducedOpen hj p).val

theorem actualPendulumReducedChart_openEmbedding {j : ℝ} (hj : j ≠ 0) :
    Topology.IsOpenEmbedding (actualPendulumReducedChart hj) :=
  pendulumReducedOpen.isOpen.isOpenEmbedding_subtypeVal.comp (actualPendulumReducedOpen hj).isOpenEmbedding

theorem actualPendulumOrbit_nonempty {j : ℝ} (hj : j ≠ 0) : Nonempty (ActualPendulumOrbit j) :=
  ⟨(actualPendulumReducedHeightMomentum hj).symm (⟨0,by constructor <;> norm_num⟩,0)⟩

@[implicit_reducible] def actualPendulumOrbitCharts {j : ℝ} (hj : j ≠ 0) :
    ChartedSpace PendulumReducedModel (ActualPendulumOrbit j) := by
  letI := actualPendulumOrbit_nonempty hj
  exact (actualPendulumReducedChart_openEmbedding hj).singletonChartedSpace

theorem actualPendulumOrbitIsManifold {j : ℝ} (hj : j ≠ 0) :
    letI := actualPendulumOrbitCharts hj
    IsManifold JZ ∞ (ActualPendulumOrbit j) := by
  letI := actualPendulumOrbit_nonempty hj
  exact (actualPendulumReducedChart_openEmbedding hj).isManifold_singleton

theorem actualPendulumReducedChart_smooth {j : ℝ} (hj : j ≠ 0) :
    letI := actualPendulumOrbitCharts hj
    ContMDiff JZ JZ ∞ (actualPendulumReducedChart hj) := by
  letI := actualPendulumOrbit_nonempty hj
  exact contMDiff_isOpenEmbedding (actualPendulumReducedChart_openEmbedding hj)

theorem actualPendulumReducedChart_eq_extChart {j : ℝ} (hj : j ≠ 0) (p : ActualPendulumOrbit j) :
    letI := actualPendulumOrbitCharts hj
    (extChartAt JZ p : ActualPendulumOrbit j → PendulumReducedModel) =
      actualPendulumReducedChart hj := rfl

theorem actualPendulumReducedChart_mfderiv {j : ℝ} (hj : j ≠ 0) (p : ActualPendulumOrbit j) :
    letI := actualPendulumOrbitCharts hj
    mfderiv JZ JZ (actualPendulumReducedChart hj) p = ContinuousLinearMap.id ℝ PendulumReducedModel := by
  letI := actualPendulumOrbitCharts hj
  letI := actualPendulumOrbitIsManifold hj
  rw [← actualPendulumReducedChart_eq_extChart hj p]
  exact mfderiv_extChartAt_self

theorem actualPendulumReducedChart_inverse_mfderiv {j : ℝ} (hj : j ≠ 0)
    (p : ActualPendulumOrbit j) (y : PendulumReducedModel) :
    letI := actualPendulumOrbitCharts hj
    y ∈ (chartAt PendulumReducedModel p).target →
      mfderiv JZ JZ (chartAt PendulumReducedModel p).symm y =
        ContinuousLinearMap.id ℝ PendulumReducedModel := by
  letI := actualPendulumOrbitCharts hj
  letI := actualPendulumOrbitIsManifold hj
  intro hy
  have hr : range (JZ : PendulumReducedModel → PendulumReducedModel) = univ := range_id
  have hy' : y ∈ (extChartAt JZ p).target := by
    simpa only [extChartAt_target,modelWithCornersSelf_coe_symm,preimage_id,hr,inter_univ] using hy
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := JZ) (x := p) hy'
  rw [hr,mfderivWithin_univ,actualPendulumReducedChart_eq_extChart hj p,
    actualPendulumReducedChart_mfderiv hj] at h
  let L : PendulumReducedModel →L[ℝ] PendulumReducedModel :=
    mfderiv JZ JZ (chartAt PendulumReducedModel p).symm y
  change (ContinuousLinearMap.id ℝ PendulumReducedModel).comp L =
    ContinuousLinearMap.id ℝ PendulumReducedModel at h
  rwa [ContinuousLinearMap.id_comp] at h

private def pendulumReducedOneDerivative :
    PendulumReducedModel →L[ℝ] PendulumReducedModel [⋀^Fin 1]→L[ℝ] ℝ :=
  (scalarOneAlt PendulumReducedModel).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
    (ContinuousLinearMap.fst ℝ ℝ ℝ))

def pendulumReducedArea : PendulumReducedModel [⋀^Fin 2]→L[ℝ] ℝ :=
  -alternatizeUncurryFin pendulumReducedOneDerivative

theorem pendulumReducedArea_eval (v w : PendulumReducedModel) :
    pendulumReducedArea ![v,w] = v.1*w.2 - w.1*v.2 := by
  rw [pendulumReducedArea,ContinuousAlternatingMap.neg_apply,alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have hv : Fin.removeNth (0 : Fin 2) (![v,w] : Fin 2 → PendulumReducedModel) = ![w] := by
    funext i; fin_cases i; rfl
  have hw : Fin.removeNth (1 : Fin 2) (![v,w] : Fin 2 → PendulumReducedModel) = ![v] := by
    funext i; fin_cases i; rfl
  rw [hv,hw]
  change -((1 : ℤ) • (v.2*w.1) + (-1 : ℤ) • (w.2*v.1)) = _
  simp
  ring

def actualPendulumReducedForm {j : ℝ} (hj : j ≠ 0) :
    letI := actualPendulumOrbitCharts hj
    Form PendulumReducedModel (ActualPendulumOrbit j) 2 :=
  fun _ => pendulumReducedArea

theorem actualPendulumReducedForm_constInChart {j : ℝ} (hj : j ≠ 0)
    (p : ActualPendulumOrbit j) :
    letI := actualPendulumOrbitCharts hj
    EqOn (Form.inChart (actualPendulumReducedForm hj) p) (fun _ => pendulumReducedArea)
      (chartAt PendulumReducedModel p).target := by
  letI := actualPendulumOrbitCharts hj
  intro y hy
  apply ContinuousAlternatingMap.ext
  intro w
  have h : mfderiv JZ JZ (chartAt PendulumReducedModel p).symm y =
      ContinuousLinearMap.id ℝ PendulumReducedModel := actualPendulumReducedChart_inverse_mfderiv hj p y hy
  change pendulumReducedArea (fun i => (mfderiv JZ JZ (chartAt PendulumReducedModel p).symm y) (w i)) =
    pendulumReducedArea w
  rw [h]
  rfl

theorem actualPendulumReducedForm_symplectic {j : ℝ} (hj : j ≠ 0) :
    letI := actualPendulumOrbitCharts hj
    (actualPendulumReducedForm hj).IsSymplectic := by
  letI := actualPendulumOrbitCharts hj
  let A := actualPendulumReducedForm hj
  refine ⟨?_,?_,?_⟩
  · intro p
    have hC : ContDiffOn ℝ ∞ (fun _ : PendulumReducedModel => pendulumReducedArea)
        (chartAt PendulumReducedModel p).target := contDiffOn_const
    exact hC.congr (actualPendulumReducedForm_constInChart hj p)
  · intro p y hy
    rw [extDerivWithin_congr' (actualPendulumReducedForm_constInChart hj p) hy,extDerivWithin]
    change alternatizeUncurryFin (fderivWithin ℝ (Function.const PendulumReducedModel pendulumReducedArea)
      (chartAt PendulumReducedModel p).target y) = _
    rw [fderivWithin_const]
    apply ContinuousAlternatingMap.ext
    intro v
    simp [alternatizeUncurryFin_apply]
  · intro p v h
    have h₁ := h ((0,1) : PendulumReducedModel)
    have h₂ := h ((1,0) : PendulumReducedModel)
    change pendulumReducedArea ![v,(0,1)] = 0 at h₁
    change pendulumReducedArea ![v,(1,0)] = 0 at h₂
    rw [pendulumReducedArea_eval] at h₁ h₂
    exact Prod.ext (by change v.1 = 0; linarith) (by change v.2 = 0; linarith)

def actualPendulumReducedSymplecticForm {j : ℝ} (hj : j ≠ 0) :
    letI := actualPendulumOrbitCharts hj
    letI := actualPendulumOrbitIsManifold hj
    SymplecticForm PendulumReducedModel (ActualPendulumOrbit j) := by
  letI := actualPendulumOrbitCharts hj
  letI := actualPendulumOrbitIsManifold hj
  exact ⟨actualPendulumReducedForm hj,actualPendulumReducedForm_symplectic hj⟩

#print axioms actualPendulumOrbitIsManifold
#print axioms actualPendulumReducedChart_mfderiv
#print axioms pendulumReducedArea_eval
#print axioms actualPendulumReducedForm_symplectic
end CannasHarness.Smooth.Ch24HW18
