import CannasHarness.Chapter06LiteralQuotientLinearSplitting
import CannasHarness.Chapter06ActualTangentChartDerivative
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! Smooth fixed-complement charts on the literal tangent quotient.
All complements are derived from the actual derivative. Patch changes
use the derivatives of the actual ambient tangent chart transitions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology Manifold Bundle Module
open scoped ContDiff Manifold
namespace CannasHarness.Ch06NormalQuotient
variable {E F X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℝ,F) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Y]
local notation "IX" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,E)
local notation "Q" => QuotientModel E F

/-- A native immersion is specified by its actual smooth map and
injective manifold derivative, not by charts or a normal atlas. -/
structure NativeImmersion (i : X→Y) : Prop where
  smooth : ContMDiff IX IY ∞ i
  tangent_injective : ∀ x, Injective (mfderiv IX IY i x)

def tangentImage (i : X→Y) (x : X) : Submodule ℝ (TangentSpace IY (i x)) :=
  (mfderiv IX IY i x).toLinearMap.range

abbrev ActualNormalFiber (i : X→Y) (x : X) :=
  (TangentSpace IY (i x)) ⧸ tangentImage (F:=F) (E:=E) i x

variable {i : X→Y} (h : NativeImmersion (F:=F) (E:=E) i)

def derivativeInChosenCharts (i : X→Y) (p x : X) : F→L[ℝ] E :=
  actualChartDerivative (F:=F) (E:=E) i p (i p) x

omit [FiniteDimensional ℝ E] in
include h in
theorem chosenChartDerivative_center_injective (p : X) :
    Injective (derivativeInChosenCharts (F:=F) (E:=E) i p p) := by
  let C := actualTangentChart p p (mem_chart_source F p)
  intro u v huv
  have h₁ := chartDerivative_intertwines_actual i h.smooth p (i p)
    (derivativeChartPatch_center (F:=F) (E:=E) i p) (C.symm u)
  have h₂ := chartDerivative_intertwines_actual i h.smooth p (i p)
    (derivativeChartPatch_center (F:=F) (E:=E) i p) (C.symm v)
  change derivativeInChosenCharts (F:=F) (E:=E) i p p (C (C.symm u))=_ at h₁
  change derivativeInChosenCharts (F:=F) (E:=E) i p p (C (C.symm v))=_ at h₂
  rw [ContinuousLinearEquiv.apply_symm_apply] at h₁ h₂
  have he := h₁.symm.trans (huv.trans h₂)
  exact C.symm.injective ((h.tangent_injective p)
    ((actualTangentChart (i p) (i p) (mem_chart_source E (i p))).injective he))

def chosenSplit (p : X) : LinearSplit (derivativeInChosenCharts (F:=F) (E:=E) i p p) :=
  leftInverseForInjective _ (chosenChartDerivative_center_injective h p)

def normalQuotientPatch (p : X) : Set X :=
  derivativeChartPatch (F:=F) (E:=E) i p (i p) ∩
    (fun x => (chosenSplit h p).P.comp (derivativeInChosenCharts (F:=F) (E:=E) i p x)) ⁻¹'
      {A : F→L[ℝ]F | IsUnit A}

theorem normalQuotientPatch_center (p : X) : p∈normalQuotientPatch h p := by
  refine ⟨derivativeChartPatch_center (F:=F) (E:=E) i p,?_⟩
  change IsUnit ((chosenSplit h p).P.comp (derivativeInChosenCharts (F:=F) (E:=E) i p p))
  rw [(chosenSplit h p).left]
  exact isUnit_one

variable [FiniteDimensional ℝ F] in
theorem normalQuotientPatch_open (p : X) : IsOpen (normalQuotientPatch h p) := by
  let D := derivativeChartPatch (F:=F) (E:=E) i p (i p)
  have hD : ContMDiffOn IX 𝓘(ℝ,F→L[ℝ]E) ∞ (derivativeInChosenCharts (F:=F) (E:=E) i p) D :=
    actualChartDerivative_smooth h.smooth p (i p)
  have H : ContMDiffOn IX 𝓘(ℝ,F→L[ℝ]F) ∞
      (fun x => (chosenSplit h p).P.comp (derivativeInChosenCharts (F:=F) (E:=E) i p x)) D :=
    contMDiffOn_const.clm_comp hD
  exact H.continuousOn.isOpen_inter_preimage (derivativeChartPatch_open (F:=F) (E:=E) h.smooth.continuous p (i p))
    Units.isOpen

theorem normalQuotientPatch_invertible (p : X) {x : X} (hx : x∈normalQuotientPatch h p) :
    ((chosenSplit h p).P.comp (derivativeInChosenCharts (F:=F) (E:=E) i p x)).IsInvertible := by
  have H : IsUnit ((chosenSplit h p).P.comp (derivativeInChosenCharts (F:=F) (E:=E) i p x)) := hx.2
  obtain ⟨u,hu⟩ := H
  exact ⟨ContinuousLinearEquiv.ofUnit u,hu⟩

def fixedNormalProjection (p x : X) : E→L[ℝ] Q :=
  (chosenSplit h p).out (derivativeInChosenCharts (F:=F) (E:=E) i p x)

def fixedNormalInclusion (p : X) : Q→L[ℝ] E :=
  (chosenSplit h p).inc

variable [FiniteDimensional ℝ F] in
theorem fixedNormalProjection_smooth (p : X) :
    ContMDiffOn IX 𝓘(ℝ,E→L[ℝ]Q) ∞ (fixedNormalProjection h p) (normalQuotientPatch h p) := by
  let s := chosenSplit h p
  let D := derivativeInChosenCharts (F:=F) (E:=E) i p
  let U := normalQuotientPatch h p
  have hD₀ := actualChartDerivative_smooth h.smooth p (i p)
  have hD : ContMDiffOn IX 𝓘(ℝ,F→L[ℝ]E) ∞ D U := hD₀.mono inter_subset_left
  have hPD : ContMDiffOn IX 𝓘(ℝ,F→L[ℝ]F) ∞ (fun x => s.P.comp (D x)) U :=
    contMDiffOn_const.clm_comp hD
  have hInv : ContMDiffOn IX 𝓘(ℝ,F→L[ℝ]F) ∞ (fun x => (s.P.comp (D x)).inverse) U := by
    intro x hx
    have hi : (s.P.comp (D x)).IsInvertible := normalQuotientPatch_invertible h p hx
    have hJ : ContDiffAt ℝ ∞ (fun A : F→L[ℝ]F => A.inverse) (s.P.comp (D x)) :=
      hi.contDiffAt_map_inverse
    change ContMDiffWithinAt IX 𝓘(ℝ,F→L[ℝ]F) ∞
      ((fun A : F→L[ℝ]F => A.inverse) ∘ (fun z : X => s.P.comp (D z))) U x
    exact hJ.contMDiffAt.comp_contMDiffWithinAt x (hPD x hx)
  have hcomp : ContMDiffOn IX 𝓘(ℝ,E→L[ℝ]E) ∞
      (fun x => (D x).comp ((s.P.comp (D x)).inverse.comp s.P)) U :=
    hD.clm_comp (hInv.clm_comp contMDiffOn_const)
  have hSub : ContDiff ℝ ∞ (fun L : E→L[ℝ]E => ContinuousLinearMap.id ℝ E-L) :=
    contDiff_const.sub contDiff_id
  have hr : ContMDiffOn IX 𝓘(ℝ,E→L[ℝ]E) ∞ (fun x => s.residual (D x)) U :=
    hSub.contMDiff.comp_contMDiffOn hcomp
  exact contMDiffOn_const.clm_comp (contMDiffOn_const.clm_comp hr)

def fixedAmbientFrame (p x : X) (hx : x∈normalQuotientPatch h p) :
    TangentSpace IY (i x) ≃L[ℝ] E :=
  actualTangentChart (i p) (i x) hx.1.2

def normalRepresentative (p x : X) (hx : x∈normalQuotientPatch h p) :
    Q→L[ℝ] TangentSpace IY (i x) :=
  (fixedAmbientFrame h p x hx).symm.toContinuousLinearMap.comp (fixedNormalInclusion h p)

def normalCoordinateLinear (p x : X) (hx : x∈normalQuotientPatch h p) :
    TangentSpace IY (i x)→L[ℝ] Q :=
  (fixedNormalProjection h p x).comp (fixedAmbientFrame h p x hx).toContinuousLinearMap

private theorem actualFrame_mem_range_iff (p x : X) (hx : x∈normalQuotientPatch h p)
    (v : TangentSpace IY (i x)) :
    fixedAmbientFrame h p x hx v ∈ (derivativeInChosenCharts (F:=F) (E:=E) i p x).toLinearMap.range
       ↔ v∈tangentImage (F:=F) (E:=E) i x := by
  let T := fixedAmbientFrame h p x hx
  let C := actualTangentChart p x hx.1.1
  let L := mfderiv IX IY i x
  let D := derivativeInChosenCharts (F:=F) (E:=E) i p x
  have hI (a : TangentSpace IX x) : D (C a)=T (L a) :=
    chartDerivative_intertwines_actual i h.smooth p (i p) hx.1 a
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨C.symm u,T.injective ?_⟩
    change T (L (C.symm u))=T v
    rw [← hI,ContinuousLinearEquiv.apply_symm_apply]
    exact hu
  · rintro ⟨u,hu⟩
    refine ⟨C u,?_⟩
    change D (C u)=T v
    exact (hI u).trans (congrArg T hu)

theorem normalCoordinate_ker (p x : X) (hx : x∈normalQuotientPatch h p) :
    (normalCoordinateLinear h p x hx).toLinearMap.ker=tangentImage (F:=F) (E:=E) i x := by
  ext v
  let s := chosenSplit h p
  let D := derivativeInChosenCharts (F:=F) (E:=E) i p x
  have he := s.out_ker (normalQuotientPatch_invertible h p hx)
  change s.out D (fixedAmbientFrame h p x hx v)=0 ↔ _
  change fixedAmbientFrame h p x hx v ∈ (s.out D).toLinearMap.ker ↔ _
  rw [he]
  exact actualFrame_mem_range_iff h p x hx v

theorem normalCoordinate_representative (p x : X) (hx : x∈normalQuotientPatch h p) (a : Q) :
    normalCoordinateLinear h p x hx (normalRepresentative h p x hx a)=a := by
  change (chosenSplit h p).out (derivativeInChosenCharts (F:=F) (E:=E) i p x)
    (fixedAmbientFrame h p x hx ((fixedAmbientFrame h p x hx).symm
      ((chosenSplit h p).inc a)))=a
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (chosenSplit h p).out_inc (normalQuotientPatch_invertible h p hx) a

def normalCoordinateOut (p x : X) (hx : x∈normalQuotientPatch h p) :
    ActualNormalFiber (F:=F) (E:=E) i x→L[ℝ]Q :=
  (tangentImage (F:=F) (E:=E) i x).liftQL (normalCoordinateLinear h p x hx)
    (le_of_eq (normalCoordinate_ker h p x hx).symm)

def normalCoordinateIn (p x : X) (hx : x∈normalQuotientPatch h p) :
    Q→L[ℝ]ActualNormalFiber (F:=F) (E:=E) i x :=
  (tangentImage (F:=F) (E:=E) i x).mkQL.comp (normalRepresentative h p x hx)

theorem normalCoordinateOut_mk (p x : X) (hx : x∈normalQuotientPatch h p)
    (v : TangentSpace IY (i x)) :
    normalCoordinateOut h p x hx (Submodule.Quotient.mk v)=normalCoordinateLinear h p x hx v :=
  Submodule.liftQ_apply _ _ _

theorem normalCoordinateIn_mk (p x : X) (hx : x∈normalQuotientPatch h p) (a : Q) :
    normalCoordinateIn h p x hx a=Submodule.Quotient.mk (normalRepresentative h p x hx a) := rfl

theorem normalCoordinateOut_In (p x : X) (hx : x∈normalQuotientPatch h p) (a : Q) :
    normalCoordinateOut h p x hx (normalCoordinateIn h p x hx a)=a := by
  rw [normalCoordinateIn_mk,normalCoordinateOut_mk,normalCoordinate_representative]

theorem normalCoordinateIn_Out (p x : X) (hx : x∈normalQuotientPatch h p)
    (a : ActualNormalFiber (F:=F) (E:=E) i x) :
    normalCoordinateIn h p x hx (normalCoordinateOut h p x hx a)=a := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rw [normalCoordinateOut_mk,normalCoordinateIn_mk]
  apply (Submodule.Quotient.eq _).2
  rw [← normalCoordinate_ker h p x hx,LinearMap.mem_ker]
  change (normalCoordinateLinear h p x hx)
    (normalRepresentative h p x hx (normalCoordinateLinear h p x hx v)-v)=0
  rw [map_sub,normalCoordinate_representative,sub_self]

/-- A native linear homeomorphism on the original quotient by the
range of the actual manifold derivative. -/
def actualNormalFiberChart (p x : X) (hx : x∈normalQuotientPatch h p) :
    ActualNormalFiber (F:=F) (E:=E) i x ≃L[ℝ] Q :=
  ContinuousLinearEquiv.equivOfInverse (normalCoordinateOut h p x hx) (normalCoordinateIn h p x hx)
    (normalCoordinateIn_Out h p x hx) (normalCoordinateOut_In h p x hx)

theorem actualNormalFiberChart_mk (p x : X) (hx : x∈normalQuotientPatch h p) (v : TangentSpace IY (i x)) :
    actualNormalFiberChart h p x hx (Submodule.Quotient.mk v)=normalCoordinateLinear h p x hx v :=
  normalCoordinateOut_mk h p x hx v

theorem actualNormalFiberChart_symm (p x : X) (hx : x∈normalQuotientPatch h p) (a : Q) :
    (actualNormalFiberChart h p x hx).symm a=Submodule.Quotient.mk (normalRepresentative h p x hx a) :=
  normalCoordinateIn_mk h p x hx a

def normalQuotientTransition (p q x : X) : Q→L[ℝ] Q :=
  (fixedNormalProjection h q x).comp
    ((actualChartDerivative (F:=E) (E:=E) (id : Y→Y) (i p) (i q) (i x)).comp (fixedNormalInclusion h p))

variable [FiniteDimensional ℝ F] in
theorem normalQuotientTransition_smooth (p q : X) :
    ContMDiffOn IX 𝓘(ℝ,Q→L[ℝ]Q) ∞ (normalQuotientTransition h p q)
      (normalQuotientPatch h p ∩ normalQuotientPatch h q) := by
  have hd0 := actualChartDerivative_smooth (F:=E) (E:=E) (f:=(id : Y→Y)) contMDiff_id (i p) (i q)
  have hd : ContMDiffOn IX 𝓘(ℝ,E→L[ℝ]E) ∞
      (fun x => actualChartDerivative (F:=E) (E:=E) (id : Y→Y) (i p) (i q) (i x))
      (normalQuotientPatch h p ∩ normalQuotientPatch h q) :=
    hd0.comp h.smooth.contMDiffOn (fun x hx=>⟨hx.1.1.2,hx.2.1.2⟩)
  exact ((fixedNormalProjection_smooth h q).mono inter_subset_right).clm_comp
    (hd.clm_comp contMDiffOn_const)

theorem normalQuotientTransition_apply (p q x : X)
    (hx : x∈normalQuotientPatch h p ∩ normalQuotientPatch h q) (a : Q) :
    normalQuotientTransition h p q x a =
      actualNormalFiberChart h q x hx.2 ((actualNormalFiberChart h p x hx.1).symm a) := by
  rw [actualNormalFiberChart_symm,actualNormalFiberChart_mk]
  change fixedNormalProjection h q x
      (actualChartDerivative (F:=E) (E:=E) (id : Y→Y) (i p) (i q) (i x) (fixedNormalInclusion h p a))=_
  rw [chartDerivative_id_transition (i p) (i q) hx.1.1.2 hx.2.1.2]
  rfl

#print axioms normalQuotientPatch_open
#print axioms actualNormalFiberChart
#print axioms normalQuotientTransition_smooth
#print axioms normalQuotientTransition_apply
end CannasHarness.Ch06NormalQuotient
