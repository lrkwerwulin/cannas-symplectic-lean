import CannasHarness.Chapter14ActualHW10ComplexAtlasScalars
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000
noncomputable section

open scoped ContDiff Manifold Topology
open Filter Set Function VectorField
namespace CannasHarness.Smooth.HW10Actual

universe u w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
variable [IsScalarTower ℝ ℂ E]

def scalarIField {X : Type*} (V : X→E) : X→E := fun y => Complex.I • V y

theorem flatConstantComplexNijenhuis_zero (V W : E→E) (p : E) :
    lieBracket ℝ (scalarIField V) (scalarIField W) p -
      Complex.I • lieBracket ℝ V (scalarIField W) p -
      Complex.I • lieBracket ℝ (scalarIField V) W p -
      lieBracket ℝ V W p=0 := by
  have hV : fderiv ℝ (scalarIField V) = Complex.I • fderiv ℝ V :=
    fderiv_const_smul_field Complex.I
  have hW : fderiv ℝ (scalarIField W) = Complex.I • fderiv ℝ W :=
    fderiv_const_smul_field Complex.I
  simp only [lieBracket,hV,hW,Pi.smul_apply,smul_apply,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul]
  abel

variable {M : Type w} [TopologicalSpace M] [ChartedSpace E M]

/-- Real tangent components in the preferred actual complex chart carry
canonical multiplication by i. -/
def canonicalComplexTangentRotate (V : M→E) : M→E := scalarIField V

def nativeRealBracket (V W : M→E) (p : M) : E := mlieBracket 𝓘(ℝ,E) V W p

def canonicalComplexNijenhuis (V W : M→E) (p : M) : E :=
  nativeRealBracket (canonicalComplexTangentRotate V) (canonicalComplexTangentRotate W) p -
    Complex.I • nativeRealBracket V (canonicalComplexTangentRotate W) p -
    Complex.I • nativeRealBracket (canonicalComplexTangentRotate V) W p -
    nativeRealBracket V W p

def chartVectorField (p : M) (V : M→E) : E→E :=
  mpullbackWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) p).symm V (range 𝓘(ℝ,E))

variable [IsManifold 𝓘(ℂ,E) ∞ M]

theorem chartVectorField_derivative_on_target (p : M) (V : M→E) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ,E) p).target) :
    letI : IsManifold 𝓘(ℝ,E) ∞ M := actualComplexAtlas_realManifold
    chartVectorField p V y=
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) p)
        ((extChartAt 𝓘(ℝ,E) p).symm y) (V ((extChartAt 𝓘(ℝ,E) p).symm y)) := by
  letI : IsManifold 𝓘(ℝ,E) ∞ M := actualComplexAtlas_realManifold
  have h₁ := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ,E)) hy
  have h₂ := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ,E)) hy
  rw [chartVectorField,mpullbackWithin_apply,ContinuousLinearMap.inverse_eq h₁ h₂]
  rfl

theorem extendedComplexChart_preserves_mulI (p q : M)
    (hq : q ∈ (extChartAt 𝓘(ℝ,E) p).source) (v : E) :
    let D : E→L[ℝ]E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) p) q
    D (Complex.I • v)=Complex.I • D v := by
  let D : E→L[ℝ]E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) p) q
  change D (Complex.I • v)=Complex.I • D v
  have he : (extChartAt 𝓘(ℝ,E) p : M→E)=(chartAt E p : M→E) := by
    simp only [extChartAt_coe,modelWithCornersSelf_coe,id_comp]
  have hd : D=(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p : M→E) q : E→L[ℝ]E) := by
    unfold D
    rw [he]
  rw [hd]
  exact actualComplexChart_preserves_mulI p q (by simpa only [extChartAt_source] using hq) v

theorem chartVectorField_rotated_eventually (p : M) (V : M→E) :
    chartVectorField p (canonicalComplexTangentRotate V) =ᶠ[𝓝 (extChartAt 𝓘(ℝ,E) p p)]
      scalarIField (chartVectorField p V) := by
  letI : IsManifold 𝓘(ℝ,E) ∞ M := actualComplexAtlas_realManifold
  let e := extChartAt 𝓘(ℝ,E) p
  have hn : e.target∈𝓝 (e p) := extChartAt_target_mem_nhds (I := 𝓘(ℝ,E)) p
  filter_upwards [hn] with y hy
  rw [show scalarIField (chartVectorField p V) y=Complex.I • chartVectorField p V y from rfl]
  rw [chartVectorField_derivative_on_target p (canonicalComplexTangentRotate V) hy,
    chartVectorField_derivative_on_target p V hy]
  exact extendedComplexChart_preserves_mulI p (e.symm y) (e.map_target hy) (V (e.symm y))

/-- The actual canonical real tangent endomorphism expressed in this chart.
The two derivatives are the native derivative and the native inverse-chart derivative. -/
def canonicalTangentEndInChart (p : M) (y : E) : E→L[ℝ]E :=
  let e := extChartAt 𝓘(ℝ,E) p
  let D : E→L[ℝ]E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e (e.symm y)
  let F : E→L[ℝ]E := mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (range 𝓘(ℝ,E)) y
  D.comp ((Complex.I • ContinuousLinearMap.id ℝ E).comp F)

theorem canonicalTangentEndInChart_constant (p : M) {y : E}
    (hy : y∈(extChartAt 𝓘(ℝ,E) p).target) :
    canonicalTangentEndInChart p y=Complex.I • ContinuousLinearMap.id ℝ E := by
  letI : IsManifold 𝓘(ℝ,E) ∞ M := actualComplexAtlas_realManifold
  let e := extChartAt 𝓘(ℝ,E) p
  let D : E→L[ℝ]E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e (e.symm y)
  let F : E→L[ℝ]E := mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (range 𝓘(ℝ,E)) y
  have hcomp : D.comp F=ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ,E)) hy
  apply ContinuousLinearMap.ext
  intro v
  have hI : D (Complex.I • F v)=Complex.I • D (F v) :=
    extendedComplexChart_preserves_mulI p (e.symm y) (e.map_target hy) (F v)
  have h : D (F v)=v := DFunLike.congr_fun hcomp v
  change D (Complex.I • F v)=Complex.I • v
  rw [hI,h]

theorem canonicalTangentEndInChart_contDiffOn (p : M) :
    ContDiffOn ℝ ∞ (canonicalTangentEndInChart p) (extChartAt 𝓘(ℝ,E) p).target :=
  (contDiff_const : ContDiff ℝ ∞ (fun _ : E =>
    Complex.I • ContinuousLinearMap.id ℝ E)).contDiffOn.congr
    (fun _ hy => canonicalTangentEndInChart_constant p hy)

theorem nativeRealBracket_at_chart_center (p : M) (V W : M→E) :
    nativeRealBracket V W p =
      lieBracket ℝ (chartVectorField p V) (chartVectorField p W) (extChartAt 𝓘(ℝ,E) p p) := by
  letI : IsManifold 𝓘(ℝ,E) ∞ M := actualComplexAtlas_realManifold
  have hU : range (𝓘(ℝ,E))=univ := by rw [modelWithCornersSelf_coe,range_id]
  unfold nativeRealBracket
  rw [←mlieBracketWithin_univ,mlieBracketWithin_apply,mfderiv_extChartAt_self]
  change (ContinuousLinearMap.id ℝ E).inverse
    (lieBracketWithin ℝ (chartVectorField p V) (chartVectorField p W)
      ((extChartAt 𝓘(ℝ,E) p).symm ⁻¹' univ ∩ range 𝓘(ℝ,E))
      (extChartAt 𝓘(ℝ,E) p p))=_
  rw [ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply,preimage_univ,univ_inter,hU,
    lieBracketWithin_univ]

/-- Homework 10.2(c): the native global Nijenhuis expression of the
canonical structure of a complex manifold is zero at each point. -/
theorem canonicalComplexNijenhuis_zero (V W : M→E) (p : M) :
    canonicalComplexNijenhuis V W p=0 := by
  let q := extChartAt 𝓘(ℝ,E) p p
  let U := chartVectorField p V
  let Y := chartVectorField p W
  have hV := chartVectorField_rotated_eventually p V
  have hW := chartVectorField_rotated_eventually p W
  have hVV : U=ᶠ[𝓝 q]U := Filter.EventuallyEq.rfl
  have hWW : Y=ᶠ[𝓝 q]Y := Filter.EventuallyEq.rfl
  unfold canonicalComplexNijenhuis
  simp only [nativeRealBracket_at_chart_center]
  change lieBracket ℝ (chartVectorField p (canonicalComplexTangentRotate V))
    (chartVectorField p (canonicalComplexTangentRotate W)) q -
      Complex.I • lieBracket ℝ U (chartVectorField p (canonicalComplexTangentRotate W)) q -
      Complex.I • lieBracket ℝ (chartVectorField p (canonicalComplexTangentRotate V)) Y q -
      lieBracket ℝ U Y q=0
  rw [hV.lieBracket_vectorField_eq hW,hVV.lieBracket_vectorField_eq hW,
    hV.lieBracket_vectorField_eq hWW]
  exact flatConstantComplexNijenhuis_zero U Y q

#print axioms flatConstantComplexNijenhuis_zero
#print axioms chartVectorField_rotated_eventually
#print axioms nativeRealBracket_at_chart_center
#print axioms canonicalTangentEndInChart_contDiffOn
#print axioms canonicalComplexNijenhuis_zero
end CannasHarness.Smooth.HW10Actual
