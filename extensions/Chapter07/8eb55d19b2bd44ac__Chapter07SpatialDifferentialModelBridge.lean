import CannasHarness.Chapter07ActualNativeEdgeCocycleDescent
import CannasHarness.Chapter07ActualParametricScalarPrimitive
import CannasHarness.Chapter16LocalExteriorCalculus

/-! Exact model identification for native scalar differentials used by
the ambient retraction route. The previous manifold proof is reused,
not replaced by a separate abstract derivative. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function ContinuousAlternatingMap
open scoped ContDiff Manifold

namespace CannasHarness.Chapter07SpatialDifferentialModelBridge
open CannasHarness.Smooth CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Smooth.Ch07ActualManifoldOverlapCoboundary
open CannasHarness.Smooth.Ch07ActualManifoldScalarDifferential
open Chapter07ActualParametricScalarPrimitive
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "A₁" => (E [⋀^Fin 1]→L[ℝ] ℝ)

omit [NormedSpace ℝ E] in
theorem scalarInChart_model (F : ℝ×E→ℝ) (p : E) :
    scalarInChart F p=F := by
  unfold scalarInChart
  simp only [chartAt_self_eq,OpenPartialHomeomorph.refl_symm]
  rfl

omit [NormedSpace ℝ E] in
theorem chartPatch_model (U : Set E) (p : E) : chartPatch U p=U := by
  unfold chartPatch
  simp only [chartAt_self_eq,OpenPartialHomeomorph.refl_symm]
  exact univ_inter _

theorem scalarSmoothOn_model_iff (F : ℝ×E→ℝ) (s : Set ℝ) (U : Set E) :
    ScalarSmoothOn (E := E) F s U ↔ ContDiffOn ℝ ∞ F (s×ˢU) := by
  unfold ScalarSmoothOn
  simp only [scalarInChart_model,chartPatch_model]
  exact ⟨fun h=>h 0,fun h _=>h⟩

theorem formFamilySmoothOn_model_iff (A : ℝ→Form E E 1) (s : Set ℝ) (U : Set E) :
    FormFamilySmoothOn A s U ↔ ContDiffOn ℝ ∞ (fun p : ℝ×E=>show A₁ from A p.1 p.2) (s×ˢU) := by
  unfold FormFamilySmoothOn
  simp only [inChart_model,chartPatch_model]
  exact ⟨fun h=>h 0,fun h _=>h⟩

theorem asOne_asCovector (a : A₁) : asOne (asCovector a)=a := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [asOne_eval,asCovector_eval]
  congr 1
  funext j
  fin_cases j
  rfl

theorem modelSpatialDifferential_eq (F : ℝ×E→ℝ) (t : ℝ) (x : E) :
    (show A₁ from spatialDifferential (E := E) F t x)=asOne (fderiv ℝ (fun y=>F (t,y)) x) := by
  unfold spatialDifferential
  rw [mfderiv_eq_fderiv]

theorem modelSpatialDifferential_smooth {F : ℝ×E→ℝ} {s : Set ℝ} {U : Set E}
    (hF : ContDiffOn ℝ ∞ F (s×ˢU)) (hs : UniqueDiffOn ℝ s) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (fun p : ℝ×E=>show A₁ from spatialDifferential (E := E) F p.1 p.2) (s×ˢU) :=
  (formFamilySmoothOn_model_iff _ s U).mp
    (spatialDifferential_familySmooth ((scalarSmoothOn_model_iff F s U).mpr hF) hs hU)

theorem modelSpatialDifferential_closed {F : ℝ×E→ℝ} {s : Set ℝ} {U : Set E}
    (hF : ContDiffOn ℝ ∞ F (s×ˢU)) (hU : IsOpen U) (t : ℝ) (ht : t∈s) (x : E) (hx : x∈U) :
    extDeriv (fun y=>show A₁ from spatialDifferential (E := E) F t y) x=0 := by
  have hX : x∈chartPatch U x := (chartPatch_model U x).symm ▸ hx
  have h := spatialDifferential_extDerivWithin_zero ((scalarSmoothOn_model_iff F s U).mpr hF)
    hU t ht x hX
  simpa only [inChart_model,chartAt_self_eq,OpenPartialHomeomorph.refl_target,extDerivWithin_univ] using h

#print axioms scalarSmoothOn_model_iff
#print axioms modelSpatialDifferential_eq
#print axioms modelSpatialDifferential_smooth
#print axioms modelSpatialDifferential_closed
end CannasHarness.Chapter07SpatialDifferentialModelBridge

