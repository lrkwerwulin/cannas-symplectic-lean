import CannasHarness.Chapter24ActualHW18NativeReducedSymplectic

/-! The actual orbit map, in the whole genuine level product, is smooth
and submersive. Its true form pullback is the original restriction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter Bundle
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance ch24NativeProjectionFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JC" => ModelWithCorners.prod (𝓡 1) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JA" => 𝓘(ℝ,PendulumAngularModel)
local notation "JZ" => 𝓘(ℝ,PendulumReducedModel)

def includeReducedCoordinates (x : PendulumReducedCoordinates) : PendulumReducedModel :=
  (x.1.val,x.2)

theorem includeReducedCoordinates_smooth : ContMDiff JP JZ ∞ includeReducedCoordinates := by
  let f : PendulumReducedCoordinates → PendulumAngularCoordinates := fun x => (0,x)
  let p := ContinuousLinearMap.snd ℝ ℝ PendulumReducedModel
  have hf : ContMDiff JP JA ∞ f := by
    rw [pendulumAngularModel_withCorners]
    exact contMDiff_const.prodMk contMDiff_id
  exact p.contDiff.contMDiff.comp (includeAngular_smooth.comp hf)

theorem includeReducedCoordinates_mfderiv (x : PendulumReducedCoordinates) :
    mfderiv JP JZ includeReducedCoordinates x = ContinuousLinearMap.id ℝ PendulumReducedModel := by
  let f : PendulumReducedCoordinates → PendulumAngularCoordinates := fun y => (0,y)
  let p := ContinuousLinearMap.snd ℝ ℝ PendulumReducedModel
  have hf : MDifferentiableAt JP JA f x := by
    rw [pendulumAngularModel_withCorners]
    exact mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hI : mfderiv JP JA f x = ContinuousLinearMap.inr ℝ ℝ PendulumReducedModel := by
    rw [pendulumAngularModel_withCorners]
    exact mfderiv_prod_right
  have hf' : HasMFDerivAt JP JA f x (ContinuousLinearMap.inr ℝ ℝ PendulumReducedModel) := by
    rw [← hI]
    exact hf.hasMFDerivAt
  have hA : HasMFDerivAt JA JA includeAngular (f x) (ContinuousLinearMap.id ℝ PendulumAngularModel) := by
    rw [← includeAngular_mfderiv (f x)]
    exact (includeAngular_smooth.contMDiffAt (x := f x)).mdifferentiableAt (by simp) |>.hasMFDerivAt
  have hp : HasMFDerivAt JA JZ (p : PendulumAngularModel → PendulumReducedModel)
      (includeAngular (f x)) p := p.hasFDerivAt.hasMFDerivAt
  have h := (hp.comp x (hA.comp x hf')).mfderiv
  change (mfderiv JP JZ includeReducedCoordinates x : PendulumReducedModel →L[ℝ] PendulumReducedModel) =
    p.comp ((ContinuousLinearMap.id ℝ PendulumAngularModel).comp
      (ContinuousLinearMap.inr ℝ ℝ PendulumReducedModel)) at h
  refine h.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  rfl

def actualOrbitFromLevelCoordinates {j : ℝ} (hj : j ≠ 0) (q : PendulumLevelCoordinates) :
    ActualPendulumOrbit j := pendulumOrbitProjection ((actualPendulumLevelHeightProduct hj).symm q)

theorem actualOrbitFromLevelCoordinates_chart {j : ℝ} (hj : j ≠ 0) :
    actualPendulumReducedChart hj ∘ actualOrbitFromLevelCoordinates hj =
      includeReducedCoordinates ∘ (Prod.snd : PendulumLevelCoordinates → PendulumReducedCoordinates) := by
  funext q
  let x := (actualPendulumLevelHeightProduct hj).symm q
  have h := (actualPendulumLevelHeightProduct_projection hj x).trans
    (congrArg Prod.snd ((actualPendulumLevelHeightProduct hj).apply_symm_apply q))
  exact congrArg includeReducedCoordinates h

theorem actualOrbitFromLevelCoordinates_smooth {j : ℝ} (hj : j ≠ 0) :
    letI := actualPendulumOrbitCharts hj
    ContMDiff JC JZ ∞ (actualOrbitFromLevelCoordinates hj) := by
  letI := actualPendulumOrbitCharts hj
  letI := actualPendulumOrbitIsManifold hj
  let Q := actualOrbitFromLevelCoordinates hj
  let C := actualPendulumReducedChart hj
  have hQ : Continuous Q := (pendulumOrbitProjection_continuous j).comp
    (actualPendulumLevelHeightProduct hj).symm.continuous
  have hs : ContMDiff JC JZ ∞ (C ∘ Q) := by
    rw [actualOrbitFromLevelCoordinates_chart hj]
    exact includeReducedCoordinates_smooth.comp contMDiff_snd
  intro x
  let c := chartAt PendulumReducedModel (Q x)
  have hc : (c : ActualPendulumOrbit j → PendulumReducedModel) = C := rfl
  have hCx : C (Q x) ∈ c.target := by
    rw [← hc]
    exact c.map_source (mem_chart_source _ _)
  have hi : ContMDiffAt JZ JZ ∞ c.symm (C (Q x)) :=
    (contMDiffOn_chart_symm (I := JZ) _ hCx).contMDiffAt (c.open_target.mem_nhds hCx)
  refine (hi.comp x hs.contMDiffAt).congr_of_eventuallyEq ?_
  have hN : ∀ᶠ y in 𝓝 x, Q y ∈ c.source :=
    hQ.continuousAt (c.open_source.mem_nhds (mem_chart_source _ _))
  filter_upwards [hN] with y hy
  change Q y = c.symm (C (Q y))
  rw [← hc,c.left_inv hy]

theorem actualOrbitFromLevelCoordinates_mfderiv {j : ℝ} (hj : j ≠ 0) (q : PendulumLevelCoordinates) :
    letI := actualPendulumOrbitCharts hj
    mfderiv JC JZ (actualOrbitFromLevelCoordinates hj) q =
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) PendulumReducedModel := by
  letI := actualPendulumOrbitCharts hj
  letI := actualPendulumOrbitIsManifold hj
  let Q := actualOrbitFromLevelCoordinates hj
  let C := actualPendulumReducedChart hj
  have hQ : MDifferentiableAt JC JZ Q q :=
    (actualOrbitFromLevelCoordinates_smooth hj).contMDiffAt.mdifferentiableAt (by simp)
  have hC : MDifferentiableAt JZ JZ C (Q q) :=
    (actualPendulumReducedChart_smooth hj).contMDiffAt.mdifferentiableAt (by simp)
  let D : PendulumLevelModel →L[ℝ] PendulumReducedModel := mfderiv JC JZ Q q
  let B : PendulumReducedModel →L[ℝ] PendulumReducedModel := mfderiv JZ JZ C (Q q)
  have hB : B = ContinuousLinearMap.id ℝ PendulumReducedModel := actualPendulumReducedChart_mfderiv hj (Q q)
  have h : (mfderiv JC JZ (C ∘ Q) q : PendulumLevelModel →L[ℝ] PendulumReducedModel) = B.comp D :=
    mfderiv_comp q hC hQ
  have he : C ∘ Q = includeReducedCoordinates ∘ (Prod.snd : PendulumLevelCoordinates → PendulumReducedCoordinates) :=
    actualOrbitFromLevelCoordinates_chart hj
  rw [hB,ContinuousLinearMap.id_comp,he] at h
  have hP : MDifferentiableAt JC JP (Prod.snd : PendulumLevelCoordinates → PendulumReducedCoordinates) q :=
    mdifferentiableAt_snd
  have hI : MDifferentiableAt JP JZ includeReducedCoordinates q.2 :=
    includeReducedCoordinates_smooth.contMDiffAt.mdifferentiableAt (by simp)
  let S : PendulumLevelModel →L[ℝ] PendulumReducedModel :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) PendulumReducedModel
  let DS : PendulumLevelModel →L[ℝ] PendulumReducedModel :=
    mfderiv JC JP (Prod.snd : PendulumLevelCoordinates → PendulumReducedCoordinates) q
  let DI : PendulumReducedModel →L[ℝ] PendulumReducedModel :=
    mfderiv JP JZ includeReducedCoordinates q.2
  have hs : (mfderiv JC JZ (includeReducedCoordinates ∘
      (Prod.snd : PendulumLevelCoordinates → PendulumReducedCoordinates)) q :
      PendulumLevelModel →L[ℝ] PendulumReducedModel) = DI.comp DS := mfderiv_comp q hI hP
  have hDS : DS = S := mfderiv_snd
  have hDI : DI = ContinuousLinearMap.id ℝ PendulumReducedModel := includeReducedCoordinates_mfderiv q.2
  rw [hDS,hDI,ContinuousLinearMap.id_comp] at hs
  exact h.symm.trans hs

theorem actualPendulumReducedForm_literal_pullback {j : ℝ} (hj : j ≠ 0) (q : PendulumLevelCoordinates)
    (v w : PendulumLevelModel) :
    letI := actualPendulumOrbitCharts hj
    Form.eval₂ (actualPendulumReducedForm hj) (actualOrbitFromLevelCoordinates hj q)
      (mfderiv JC JZ (actualOrbitFromLevelCoordinates hj) q v)
      (mfderiv JC JZ (actualOrbitFromLevelCoordinates hj) q w) =
      Form.eval₂ nativeSphericalPendulumCanonical (actualLevelCoordinateParameter j q)
        (mfderiv JC PhaseI (actualLevelCoordinateParameter j) q v)
        (mfderiv JC PhaseI (actualLevelCoordinateParameter j) q w) := by
  letI := actualPendulumOrbitCharts hj
  rw [actualPendulumLevel_canonical_from_reduced]
  let D : PendulumLevelModel →L[ℝ] PendulumReducedModel :=
    mfderiv JC JZ (actualOrbitFromLevelCoordinates hj) q
  have h : D = ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) PendulumReducedModel :=
    actualOrbitFromLevelCoordinates_mfderiv hj q
  change pendulumReducedArea ![D v,D w] = _
  rw [h]
  exact pendulumReducedArea_eval v.2 w.2

#print axioms actualOrbitFromLevelCoordinates_smooth
#print axioms actualOrbitFromLevelCoordinates_mfderiv
#print axioms actualPendulumReducedForm_literal_pullback
end CannasHarness.Smooth.Ch24HW18
