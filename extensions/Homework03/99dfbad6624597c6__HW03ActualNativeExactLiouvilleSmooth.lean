import CannasHarness.HW03ActualNativeExactLiouvilleField
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! Actual original-chart coefficients of both tensors, and genuine
smoothness of the signed contraction field in those charts. The
input expresses smoothness of the given tensors, not of a chosen
solution or of the inverse field. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Bundle
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.HW03ActualExactLiouville

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "D" => (E →L[ℝ] ℝ)
local notation "A1" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "A2" => (E [⋀^Fin 2]→L[ℝ] ℝ)
local notation "IE" => 𝓘(ℝ,E)

def bookContractionLinear : A2 →L[ℝ] (E →L[ℝ] D) :=
  let U := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ E A1 D U).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)).toContinuousLinearMap

theorem bookSignedContraction_contDiffOn [FiniteDimensional ℝ E]
    (U : Set E) (B : E → A2) (a : E → D)
    (hB : ContDiffOn ℝ ∞ B U) (ha : ContDiffOn ℝ ∞ a U)
    (hN : ∀ y ∈ U, BookNondegenerate (B y)) :
    ContDiffOn ℝ ∞ (fun y => bookLiouvilleVector (B y) (a y)) U := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L : A2 →L[ℝ] (E →L[ℝ] D) := bookContractionLinear (E := E)
  have hL : ContDiff ℝ ∞ (L : A2 → (E →L[ℝ] D)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := A2) (F := E →L[ℝ] D) L
  have hc : ContDiffOn ℝ ∞ (fun y => bookContraction (B y)) U := by
    change ContDiffOn ℝ ∞ ((L : A2 → (E →L[ℝ] D)) ∘ B) U
    exact hL.comp_contDiffOn hB
  have hi : ContDiffOn ℝ ∞ (fun y => (bookContraction (B y)).inverse) U := by
    intro y hy
    exact ((bookContraction_invertible (B y) (hN y hy)).contDiffAt_map_inverse).comp_contDiffWithinAt y
      (hc y hy)
  exact hi.clm_apply ha.neg

variable [TopologicalSpace M] [ChartedSpace E M]

def bookChartAlpha (alpha : M → D) (a : M) (y : E) : D :=
  let e := chartAt E a
  (alpha (e.symm y)).comp (mfderiv IE IE e.symm y)

def bookChartOmega (omega : M → A2) (a : M) (y : E) : A2 :=
  let e := chartAt E a
  (omega (e.symm y)).compContinuousLinearMap (mfderiv IE IE e.symm y)

def bookReadout (V : (x : M) → TangentSpace IE x) (a : M) (y : E) : E :=
  let e := chartAt E a
  mfderiv IE IE e (e.symm y) (V (e.symm y))

/-- These are the actual inverse-chart coefficients of the original
primitive and nondegenerate form. The negative exterior identity
takes its actual fixed-slot Fréchet derivative before antisymmetrizing. -/
structure BookExactSymplecticData where
  omega : M → A2
  alpha : M → D
  nondegenerate : ∀ x, BookNondegenerate (omega x)
  omega_smooth : ∀ a, ContDiffOn ℝ ∞ (bookChartOmega omega a) (chartAt E a).target
  alpha_smooth : ∀ a, ContDiffOn ℝ ∞ (bookChartAlpha alpha a) (chartAt E a).target
  negative_exterior : ∀ a (y : E), y ∈ (chartAt E a).target → ∀ u v : E,
    bookChartOmega omega a y ![u,v] =
      fderiv ℝ (fun z => bookChartAlpha alpha a z u) y v -
        fderiv ℝ (fun z => bookChartAlpha alpha a z v) y u

theorem bookChartOmega_apply (omega : M → A2) (a : M) (y u v : E) :
    bookChartOmega omega a y ![u,v] =
      omega ((chartAt E a).symm y)
        ![mfderiv IE IE (chartAt E a).symm y u,mfderiv IE IE (chartAt E a).symm y v] := by
  apply congrArg (omega ((chartAt E a).symm y))
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem bookChartOmega_nondegenerate (omega : M → A2)
    (hω : ∀ x, BookNondegenerate (omega x)) (a : M) {y : E}
    (hy : y ∈ (chartAt E a).target) : BookNondegenerate (bookChartOmega omega a y) := by
  let e := chartAt E a
  let he : e.MDifferentiable IE IE := mdifferentiable_chart (I := IE) a
  let S := he.symm.mfderiv hy
  intro v hv
  apply S.injective
  have hh : S v = 0 := by
    apply hω (e.symm y)
    intro w
    obtain ⟨u,hu⟩ := S.surjective w
    have H := hv u
    rw [bookChartOmega_apply] at H
    change omega (e.symm y) ![S v,S u] = 0 at H
    rwa [hu] at H
  exact hh.trans (map_zero S).symm

theorem bookReadout_liouville_signed [FiniteDimensional ℝ E]
    (omega : M → A2) (alpha : M → D) (hω : ∀ x, BookNondegenerate (omega x))
    (a : M) {y : E} (hy : y ∈ (chartAt E a).target) :
    bookReadout (bookNativeLiouville omega alpha) a y =
      bookLiouvilleVector (bookChartOmega omega a y) (bookChartAlpha alpha a y) := by
  apply bookLiouvilleVector_unique _ (bookChartOmega_nondegenerate omega hω a hy)
  intro u
  let e := chartAt E a
  let p := e.symm y
  let he : e.MDifferentiable IE IE := mdifferentiable_chart (I := IE) a
  have hp : p ∈ e.source := e.map_target hy
  let V := bookNativeLiouville omega alpha p
  have h := he.symm_comp_deriv hp
  have hI : mfderiv IE IE e.symm y (mfderiv IE IE e p V) = V := by
    rw [show y = e p from (e.right_inv hy).symm]
    exact congrArg (fun L : E →L[ℝ] E => L V) h
  rw [bookChartOmega_apply]
  change omega p ![mfderiv IE IE e.symm y (mfderiv IE IE e p V),mfderiv IE IE e.symm y u] =
    -alpha p (mfderiv IE IE e.symm y u)
  rw [hI]
  exact bookLiouvilleVector_contraction _ (hω p) _ _

theorem bookReadout_liouville_contDiffOn [FiniteDimensional ℝ E]
    (S : BookExactSymplecticData (E := E) (M := M)) (a : M) :
    ContDiffOn ℝ ∞ (bookReadout (bookNativeLiouville S.omega S.alpha) a) (chartAt E a).target :=
  (bookSignedContraction_contDiffOn (chartAt E a).target _ _ (S.omega_smooth a) (S.alpha_smooth a)
    (fun _ hy => bookChartOmega_nondegenerate S.omega S.nondegenerate a hy)).congr
      (fun _ hy => bookReadout_liouville_signed S.omega S.alpha S.nondegenerate a hy)

/-- Smoothness of the actual tangent-bundle section, using the same
original tangent trivialization whose fiber coordinate is the genuine
derivative of its base chart. -/
theorem bookNativeLiouville_section_smooth [FiniteDimensional ℝ E]
    (S : BookExactSymplecticData (E := E) (M := M)) :
    ContMDiff IE (𝓘(ℝ,E).tangent) ∞
      (fun x => (⟨x,bookNativeLiouville S.omega S.alpha x⟩ : TangentBundle IE M)) := by
  let σ := fun x => (⟨x,bookNativeLiouville S.omega S.alpha x⟩ : TangentBundle IE M)
  intro a
  let e := chartAt E a
  let τ := trivializationAt E (TangentSpace IE) a
  have ha : a ∈ e.source := mem_chart_source E a
  have hm : MapsTo σ e.source τ.source := by
    intro x hx
    change σ x ∈ (trivializationAt E (TangentSpace IE) a).source
    rw [TangentBundle.trivializationAt_source]
    exact hx
  have hR : ContMDiffOn IE IE ∞ (bookReadout (bookNativeLiouville S.omega S.alpha) a ∘ e)
      e.source := (contMDiffOn_iff_contDiffOn.mpr (bookReadout_liouville_contDiffOn S a)).comp
        (contMDiffOn_chart (H := E) (x := a)) e.mapsTo
  have hcoords : ContMDiffOn IE IE ∞ (fun x => (τ (σ x)).2) e.source := by
    refine hR.congr ?_
    intro x hx
    let v : E := bookNativeLiouville S.omega S.alpha x
    have he : MDifferentiableAt IE IE e x :=
      (mdifferentiable_chart (I := IE) a).mdifferentiableAt hx
    change (trivializationAt E (TangentSpace IE) a
      (⟨x,v⟩ : TangentBundle IE M)).2 = bookReadout (bookNativeLiouville S.omega S.alpha) a (e x)
    unfold bookReadout
    change (trivializationAt E (TangentSpace IE) a
      (⟨x,v⟩ : TangentBundle IE M)).2 =
        mfderiv IE IE e (e.symm (e x)) (bookNativeLiouville S.omega S.alpha (e.symm (e x)))
    rw [e.left_inv hx]
    unfold mfderiv
    rw [if_pos he,TangentBundle.trivializationAt_apply]
    simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
      Function.id_comp,extChartAt_coe,modelWithCornersSelf_coe]
    rfl
  exact (((Bundle.Trivialization.contMDiffOn_iff (e := τ) hm).mpr
    ⟨contMDiff_id.contMDiffOn,hcoords⟩).contMDiffAt (e.open_source.mem_nhds ha))

#print axioms bookNativeLiouville_section_smooth
#print axioms bookSignedContraction_contDiffOn
#print axioms bookChartOmega_nondegenerate
#print axioms bookReadout_liouville_signed
#print axioms bookReadout_liouville_contDiffOn
end CannasHarness.Smooth.HW03ActualExactLiouville
