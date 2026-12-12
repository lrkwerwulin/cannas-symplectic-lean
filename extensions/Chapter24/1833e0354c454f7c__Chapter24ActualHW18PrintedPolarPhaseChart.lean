import CannasHarness.Chapter24ActualHW18PolarMechanicalLegendre
import CannasHarness.Chapter24ActualHW18VaryingMomentumDynamics
import Mathlib.Geometry.Manifold.Algebra.Structures

/-! Actual cotangent spherical phase coordinates. The open colatitude
keeps the nonzero sine and the printed azimuth is the usual slit
restriction of the angular covering. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Bundle ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance printedPolarPhaseFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JZ" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

abbrev PendulumPrintedPhaseCoordinates := (ℝ × (PendulumInclinationDomain × ℝ)) × ℝ

instance actualPrintedPolarPhaseCharts : ChartedSpace PendulumVaryingModel PendulumPrintedPhaseCoordinates := by
  change ChartedSpace (ModelProd (ModelProd ℝ (ModelProd ℝ ℝ)) ℝ)
    ((ℝ × (PendulumInclinationDomain × ℝ)) × ℝ)
  infer_instance

theorem nativePrintedPolarPhaseIsManifold : IsManifold JF ∞ PendulumPrintedPhaseCoordinates := by
  rw [pendulumVaryingModel_withCorners,pendulumAngularModel_withCorners]
  change IsManifold ((JT).prod JR) ∞ ((ℝ × (PendulumInclinationDomain × ℝ)) × ℝ)
  infer_instance

attribute [local instance] nativePrintedPolarPhaseIsManifold

def includePrintedPhaseCoordinates (p : PendulumPrintedPhaseCoordinates) : PendulumVaryingModel :=
  ((p.1.1,(p.1.2.1.val,p.1.2.2)),p.2)

theorem includePrintedPhaseCoordinates_eq_extChart (p : PendulumPrintedPhaseCoordinates) :
    (extChartAt JF p : PendulumPrintedPhaseCoordinates → PendulumVaryingModel) =
      includePrintedPhaseCoordinates := by
  funext x
  change (chartAt PendulumVaryingModel p) x = _
  change (((chartAt ℝ p.1.1) x.1.1,((chartAt ℝ p.1.2.1) x.1.2.1,
    (chartAt ℝ p.1.2.2) x.1.2.2)),(chartAt ℝ p.2) x.2) = _
  rw [chartAt_self_eq,chartAt_self_eq,chartAt_self_eq,TopologicalSpace.Opens.chartAt_eq,chartAt_self_eq]
  rfl

theorem includePrintedPhaseCoordinates_smooth :
    ContMDiff JF JF ∞ includePrintedPhaseCoordinates := by
  intro p
  rw [← includePrintedPhaseCoordinates_eq_extChart p]
  exact contMDiffAt_extChartAt (I := JF)

theorem includePrintedPhaseCoordinates_mfderiv (p : PendulumPrintedPhaseCoordinates) :
    mfderiv JF JF includePrintedPhaseCoordinates p = ContinuousLinearMap.id ℝ PendulumVaryingModel := by
  rw [← includePrintedPhaseCoordinates_eq_extChart p]
  exact mfderiv_extChartAt_self

def printedPhaseToVarying (p : PendulumPrintedPhaseCoordinates) : PendulumVaryingCoordinates :=
  ((p.1.1,(pendulumInclinationHeight p.1.2.1,-p.1.2.2/Real.sin p.1.2.1.val)),p.2)

theorem printedPhaseToVarying_smooth :
    ContMDiff JF JF ∞ printedPhaseToVarying := by
  rw [pendulumVaryingModel_withCorners,pendulumAngularModel_withCorners]
  let θ : PendulumPrintedPhaseCoordinates → ℝ := fun p => p.1.1
  let φ : PendulumPrintedPhaseCoordinates → PendulumInclinationDomain := fun p => p.1.2.1
  let η : PendulumPrintedPhaseCoordinates → ℝ := fun p => p.1.2.2
  have hθ : ContMDiff ((JT).prod JR) JR ∞ θ := contMDiff_fst.comp contMDiff_fst
  have hφ : ContMDiff ((JT).prod JR) JR ∞ φ := (contMDiff_fst.comp contMDiff_snd).comp contMDiff_fst
  have hη : ContMDiff ((JT).prod JR) JR ∞ η := (contMDiff_snd.comp contMDiff_snd).comp contMDiff_fst
  have hS : ContMDiff ((JT).prod JR) JR ∞ (fun p => Real.sin (φ p).val) :=
    Real.contDiff_sin.contMDiff.comp (contMDiff_subtype_val.comp hφ)
  have hK : ContMDiff ((JT).prod JR) JR ∞ (fun p => -(η p)/Real.sin (φ p).val) :=
    hη.neg.div₀ hS (fun p => (pendulumInclination_sin_pos (φ p)).ne')
  exact (hθ.prodMk ((pendulumInclinationHeight_smooth.comp hφ).prodMk hK)).prodMk contMDiff_snd

def actualPrintedPolarPhase (p : PendulumPrintedPhaseCoordinates) : Phase :=
  varyingMomentumAngle 1 (printedPhaseToVarying p)

theorem actualPrintedPolarPhase_is_actual (p : PendulumPrintedPhaseCoordinates) :
    actualPrintedPolarPhase p = actualPolarPhase p.1.2.1 (Circle.exp p.1.1) p.1.2.2 p.2 := by
  simp [actualPrintedPolarPhase,printedPhaseToVarying,varyingMomentumAngle,angularMeridianPhase,actualPolarPhase]

theorem actualPrintedPolarPhase_smooth :
    ContMDiff JF IP ∞ actualPrintedPolarPhase :=
  (varyingMomentumAngle_smooth_native 1).comp printedPhaseToVarying_smooth

theorem actualPrintedPolarPhase_proj (p : PendulumPrintedPhaseCoordinates) :
    (actualPrintedPolarPhase p).proj = actualPolarSphereBase p.1.2.1 p.1.1 := by
  rw [actualPrintedPolarPhase_is_actual]
  rfl

theorem actualPrintedPolarPhase_slit_injective :
    InjOn actualPrintedPolarPhase {p | p.1.1 ∈ Ioo 0 (2*Real.pi)} := by
  intro p hp q hq h
  have hb := congrArg (fun p : Phase => p.proj) h
  rw [actualPrintedPolarPhase_proj,actualPrintedPolarPhase_proj] at hb
  have hb' : (p.1.2.1,p.1.1) = (q.1.2.1,q.1.1) := actualPolarSphereBase_slit_injective hp hq hb
  have hφ := congrArg (fun r : PendulumPrintedAngles => r.1) hb'
  have hθ := congrArg (fun r : PendulumPrintedAngles => r.2) hb'
  change p.1.2.1 = q.1.2.1 at hφ
  change p.1.1 = q.1.1 at hθ
  have hf : actualPolarPhase p.1.2.1 (Circle.exp p.1.1) p.1.2.2 p.2 =
    actualPolarPhase p.1.2.1 (Circle.exp p.1.1) q.1.2.2 q.2 := by
    simpa only [actualPrintedPolarPhase_is_actual,← hφ,← hθ] using h
  let V := actualPolarVelocity p.1.2.1 (Circle.exp p.1.1)
  have he (v : ℝ × ℝ) : p.1.2.2*v.1+p.2*v.2 = q.1.2.2*v.1+q.2*v.2 := by
    have hE := congrArg (fun x : Phase => (show DualModel from x.snd) (V v)) hf
    change (actualPolarPhase p.1.2.1 (Circle.exp p.1.1) p.1.2.2 p.2).snd
        (actualPolarVelocity p.1.2.1 (Circle.exp p.1.1) v) =
      (actualPolarPhase p.1.2.1 (Circle.exp p.1.1) q.1.2.2 q.2).snd
        (actualPolarVelocity p.1.2.1 (Circle.exp p.1.1) v) at hE
    rwa [actualPolarPhase_evaluates_printed_momenta,actualPolarPhase_evaluates_printed_momenta] at hE
  have hη : p.1.2.2 = q.1.2.2 := by simpa using he (1,0)
  have hξ : p.2 = q.2 := by simpa using he (0,1)
  exact Prod.ext (Prod.ext hθ (Prod.ext hφ hη)) hξ

#print axioms includePrintedPhaseCoordinates_mfderiv
#print axioms printedPhaseToVarying_smooth
#print axioms actualPrintedPolarPhase_smooth
#print axioms actualPrintedPolarPhase_slit_injective
end CannasHarness.Smooth.Ch24HW18
