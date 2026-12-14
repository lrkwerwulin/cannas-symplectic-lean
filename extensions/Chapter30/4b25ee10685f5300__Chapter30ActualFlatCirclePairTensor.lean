import CannasHarness.Chapter30ActualFlatInvariantCircleCovector
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The genuine angular determinant in the native product chart.
This file proves its exact orientation, pointwise nondegeneracy
and dimension-two closure. Smoothness is a separate local check. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle

local notation "EC" => StockCircleModel
local notation "E₂" => (EC×EC)
local notation "T₂" => (Circle×Circle)

abbrev actualFlatNativeCirclePairChartedSpace : ChartedSpace E₂ T₂ :=
  prodChartedSpace EC Circle EC Circle

attribute [local instance] actualFlatNativeCirclePairChartedSpace

def actualFlatCircleLinearCovector (p : Circle) : EC→L[ℝ]ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=EC) (F:=ℝ) (0:Fin 1)).symm
    (actualFlatPeriodOneCircleCovector p)

theorem actual_flat_circle_linear_covector_apply (p : Circle) (v : EC) :
    actualFlatCircleLinearCovector p v=Form.eval₁ actualFlatPeriodOneCircleCovector p v := by
  change actualFlatPeriodOneCircleCovector p (fun _=>v)=
    actualFlatPeriodOneCircleCovector p ![v]
  congr 1
  funext i
  fin_cases i
  rfl

theorem actual_flat_circle_linear_covector_surj (p : Circle) :
    Surjective (actualFlatCircleLinearCovector p) := by
  intro s
  refine ⟨s • actualFlatCircleOrbitJet p,?_⟩
  rw [map_smul,actual_flat_circle_linear_covector_apply,
    actual_flat_period_one_circle_covector_on_generator,smul_eq_mul,mul_one]

def actualFlatCircleCoframe (p : Circle) : EC ≃L[ℝ] ℝ :=
  (LinearEquiv.ofBijective (actualFlatCircleLinearCovector p).toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [StockCircleModel])).mpr
       (actual_flat_circle_linear_covector_surj p),
     actual_flat_circle_linear_covector_surj p⟩).toContinuousLinearEquiv

def actualFlatCirclePairCoframe (p : T₂) : E₂ ≃L[ℝ] (ℝ×ℝ) :=
  (actualFlatCircleCoframe p.1).prodCongr (actualFlatCircleCoframe p.2)

def actualFlatStandardPlaneRows : (ℝ×ℝ)→L[ℝ](Fin 2→ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ,ContinuousLinearMap.snd ℝ ℝ ℝ]

def actualFlatStandardPlaneDet :
    (ℝ×ℝ) [⋀^Fin 2]→L[ℝ]ℝ := by
  have hd : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ => A.det) := by
    simp_rw [Matrix.det_fin_two]
    fun_prop
  let d : ((Fin 2→ℝ) [⋀^Fin 2]→L[ℝ]ℝ) := { Matrix.detRowAlternating with cont := hd }
  exact d.compContinuousLinearMap actualFlatStandardPlaneRows

theorem actual_flat_standard_plane_det_apply (u v : ℝ×ℝ) :
    actualFlatStandardPlaneDet ![u,v]=u.1*v.2-u.2*v.1 := by
  change Matrix.det (actualFlatStandardPlaneRows ∘ (![u,v]:Fin 2→ℝ×ℝ))=_
  rw [Matrix.det_fin_two]
  rfl

def actualFlatCirclePairForm : Form E₂ T₂ 2 :=
  fun p=>actualFlatStandardPlaneDet.compContinuousLinearMap
    (actualFlatCirclePairCoframe p).toContinuousLinearMap

theorem actual_flat_circle_pair_form_eval (p : T₂) (u v : E₂) :
    let T := actualFlatCirclePairCoframe p
    Form.eval₂ actualFlatCirclePairForm p u v=(T u).1*(T v).2-(T u).2*(T v).1 := by
  let T := actualFlatCirclePairCoframe p
  change actualFlatStandardPlaneDet (T ∘ ![u,v])=_
  have hEq : (⇑T ∘ (![u,v]:Fin 2→E₂))=(![T u,T v]:Fin 2→ℝ×ℝ) := by
    funext i
    fin_cases i <;> rfl
  rw [hEq,actual_flat_standard_plane_det_apply]

theorem actual_flat_circle_pair_form_nondegenerate : actualFlatCirclePairForm.IsNondegenerate := by
  intro p v h
  let T := actualFlatCirclePairCoframe p
  have hZ (a : ℝ×ℝ) : (T v).1*a.2-(T v).2*a.1=0 := by
    have h' := (actual_flat_circle_pair_form_eval p v (T.symm a)).symm.trans (h (T.symm a))
    change (T v).1*(T (T.symm a)).2-(T v).2*(T (T.symm a)).1=0 at h'
    simpa only [T.apply_symm_apply] using h'
  apply T.injective
  rw [map_zero]
  exact Prod.ext (by simpa using hZ (0,1)) (by simpa using hZ (1,0))

theorem actual_flat_circle_pair_form_closed : actualFlatCirclePairForm.IsClosed := by
  intro p y _
  apply ContinuousAlternatingMap.ext
  intro v
  change (extDerivWithin (Form.inChart actualFlatCirclePairForm p) (chartAt E₂ p).target y).toAlternatingMap v=0
  apply AlternatingMap.map_linearDependent
  intro hv
  have h := hv.fintype_card_le_finrank
  norm_num [StockCircleModel,Module.finrank_prod] at h

#print axioms actual_flat_circle_linear_covector_apply
#print axioms actual_flat_standard_plane_det_apply
#print axioms actual_flat_circle_pair_form_eval
#print axioms actual_flat_circle_pair_form_nondegenerate
#print axioms actual_flat_circle_pair_form_closed
end CannasHarness.Smooth.Ch30NativeChern
