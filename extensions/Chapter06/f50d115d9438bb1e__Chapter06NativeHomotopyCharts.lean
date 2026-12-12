import CannasHarness.Chapter06FlatTimeContraction
import CannasHarness.Chapter06LocalFormTransport
import CannasHarness.Chapter06CylinderIntegralScoped

/-! Genuine chart expressions for the native relative homotopy operator.
The original manifold-valued map and locally smooth input form are used
on their actual domains. Full global primitive assembly is separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Smooth.Ch06NativeHomotopyCharts
open Ch06CylinderCalculus Ch06LocalFormTransport Ch16LocalExteriorCalculus
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {k : ℕ}

def chartPatch (p : M) (U : Set M) : Set E :=
  (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' U

def chartHomotopy (H : M×ℝ → M) (p : M) (z : ℝ×E) : M :=
  H ((chartAt E p).symm z.2,z.1)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chartPatch_open (p : M) {U : Set M} (hU : IsOpen U) : IsOpen (chartPatch (E := E) p U) :=
  (chartAt E p).isOpen_inter_preimage_symm hU

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chartPatch_base (p : M) {U : Set M} (hp : p∈U) :
    chartAt E p p∈chartPatch (E := E) p U := by
  refine ⟨(chartAt E p).map_source (mem_chart_source E p),?_⟩
  change (chartAt E p).symm (chartAt E p p)∈U
  rwa [(chartAt E p).left_inv (mem_chart_source E p)]

omit [FiniteDimensional ℝ E] in
/-- The actual charted M-valued homotopy is jointly smooth for ALL real
time in every restricted true open spatial patch. -/
theorem chartHomotopy_smoothOn (H : M×ℝ → M) (p : M) {U : Set M}
    (hH : ContMDiffOn (ModelWithCorners.prod IE IR) IE ∞ H (U ×ˢ univ)) :
    ContMDiffOn 𝓘(ℝ,ℝ×E) IE ∞ (chartHomotopy (E := E) H p) (univ ×ˢ chartPatch (E := E) p U) := by
  have hInv : ContMDiffOn 𝓘(ℝ,ℝ×E) IE ∞
      (fun z : ℝ×E => (chartAt E p).symm z.2) (univ ×ˢ chartPatch (E := E) p U) :=
    contMDiffOn_chart_symm.comp (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contMDiff.contMDiffOn (fun _ h => h.2.1)
  have hJ := hInv.prodMk ((ContinuousLinearMap.fst ℝ ℝ E).contDiff.contMDiff.contMDiffOn :
    ContMDiffOn 𝓘(ℝ,ℝ×E) IR ∞ Prod.fst (univ ×ˢ chartPatch (E := E) p U))
  exact hH.comp hJ (fun _ h => ⟨h.2.2,mem_univ _⟩)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chartHomotopy_image (H : M×ℝ → M) (p : M) {U : Set M}
    (hStay : ∀ x∈U, ∀ t : ℝ, H (x,t)∈U) :
    MapsTo (chartHomotopy (E := E) H p) (univ ×ˢ chartPatch (E := E) p U) U :=
  fun z hz => hStay _ hz.2.2 z.1

def chartPullback (H : M×ℝ → M) (w : Form E M (k+1)) (p : M) :
    ℝ×E → (ℝ×E) [⋀^Fin (k+1)]→L[ℝ] ℝ :=
  Form.pullback (E := ℝ×E) (F := E) (chartHomotopy (E := E) H p) w

theorem chartPullback_smoothOn (H : M×ℝ → M) (w : Form E M (k+1))
    {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn (ModelWithCorners.prod IE IR) IE ∞ H (U ×ˢ univ))
    (hStay : ∀ x∈U, ∀ t : ℝ, H (x,t)∈U)
    (hw : Form.IsSmoothOn w U) (p : M) :
    ContDiffOn ℝ ∞ (chartPullback H w p) (univ ×ˢ chartPatch (E := E) p U) :=
  model_pullback_smoothOn (chartHomotopy (E := E) H p) (isOpen_univ.prod (chartPatch_open p hU))
    (chartHomotopy_smoothOn H p hH) w hU hw (chartHomotopy_image H p hStay)

omit [FiniteDimensional ℝ E] in
theorem chartPullback_closed (H : M×ℝ → M) (w : Form E M (k+1))
    {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn (ModelWithCorners.prod IE IR) IE ∞ H (U ×ˢ univ))
    (hStay : ∀ x∈U, ∀ t : ℝ, H (x,t)∈U)
    (hw : Form.IsSmoothOn w U)
    (hc : ∀ x∈U, w.exteriorDerivative x=0)
    (p : M) (t : ℝ) {y : E} (hy : y∈chartPatch (E := E) p U) :
    extDeriv (chartPullback H w p) (t,y)=0 := by
  have h := exterior_pullback_local (chartHomotopy (E := E) H p)
    (isOpen_univ.prod (chartPatch_open p hU)) (chartHomotopy_smoothOn H p hH)
    w hU hw (chartHomotopy_image H p hStay) (t,y) ⟨mem_univ _,hy⟩
  rw [exteriorDerivative_model,hc _ (chartHomotopy_image H p hStay ⟨mem_univ _,hy⟩)] at h
  exact h.trans (by ext vs; rfl)

def chartPrimitive (H : M×ℝ → M) (w : Form E M (k+1)) (p : M) (y : E) :
    E [⋀^Fin k]→L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, cylinderVertical (chartPullback H w p) t y

private def verticalRestriction (k : ℕ) :
    ((ℝ×E) [⋀^Fin (k+1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)).comp
    ((ContinuousLinearMap.apply ℝ ((ℝ×E) [⋀^Fin k]→L[ℝ] ℝ) ((1,0) : ℝ×E)).comp
      ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap)

theorem chartPrimitive_smoothOn (H : M×ℝ → M) (w : Form E M (k+1))
    {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn (ModelWithCorners.prod IE IR) IE ∞ H (U ×ˢ univ))
    (hStay : ∀ x∈U, ∀ t : ℝ, H (x,t)∈U)
    (hw : Form.IsSmoothOn w U) (p : M) :
    ContDiffOn ℝ ∞ (chartPrimitive H w p) (chartPatch (E := E) p U) := by
  have hC : ContDiff ℝ ∞ (verticalRestriction (E := E) k) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (ℝ×E) [⋀^Fin (k+1)]→L[ℝ] ℝ)
      (F := E [⋀^Fin k]→L[ℝ] ℝ) (verticalRestriction k)
  exact cylinderParametricIntegral_contDiffOn (chartPatch_open p hU)
    ((verticalRestriction k) ∘ chartPullback H w p)
    (hC.comp_contDiffOn (chartPullback_smoothOn H w hU hH hStay hw p)) 0 1

/-- Genuine local endpoint homotopy identity, from actual closedness
of the native input form and actual C∞ parameter integration. -/
theorem chartPrimitive_exterior (H : M×ℝ → M) (w : Form E M (k+1))
    {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn (ModelWithCorners.prod IE IR) IE ∞ H (U ×ˢ univ))
    (hStay : ∀ x∈U, ∀ t : ℝ, H (x,t)∈U)
    (hw : Form.IsSmoothOn w U) (hc : ∀ x∈U, w.exteriorDerivative x=0)
    (p : M) {y : E} (hy : y∈chartPatch (E := E) p U) :
    extDeriv (chartPrimitive H w p) y=
      cylinderHorizontal (chartPullback H w p) 1 y-
      cylinderHorizontal (chartPullback H w p) 0 y :=
  cylinder_closed_local_endpoint_difference (chartPatch_open p hU) (chartPullback H w p)
    (chartPullback_smoothOn H w hU hH hStay hw p) 0 1 hy
    (fun t => chartPullback_closed H w hU hH hStay hw hc p t hy)

/-- Coordinate-independent candidate: integrate the actual time insertion
of the native pullback to M×R, restricting the remaining tangents to M. -/
def nativeIntegrand (H : M×ℝ → M) (w : Form E M (k+1)) (p : M) (t : ℝ) :
    E [⋀^Fin k]→L[ℝ] ℝ :=
  let L : (E×ℝ) →L[ℝ] E := mfderiv (ModelWithCorners.prod IE IR) IE H (p,t)
  ((show E [⋀^Fin (k+1)]→L[ℝ] ℝ from w (H (p,t))).curryLeft (L (0,1))).compContinuousLinearMap
      (L.comp (ContinuousLinearMap.inl ℝ E ℝ))

def nativePrimitive (H : M×ℝ → M) (w : Form E M (k+1)) : Form E M k :=
  fun p => show E [⋀^Fin k]→L[ℝ] ℝ from ∫ t in (0 : ℝ)..1, nativeIntegrand H w p t

#print axioms chartPullback_smoothOn
#print axioms chartPullback_closed
#print axioms chartPrimitive_smoothOn
#print axioms chartPrimitive_exterior
end CannasHarness.Smooth.Ch06NativeHomotopyCharts
