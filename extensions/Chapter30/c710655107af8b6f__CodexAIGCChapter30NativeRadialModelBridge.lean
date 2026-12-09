import CannasHarness.CodexAIGCChapter30NativeRadialGlobalPack

/-! Local matching of the true zero-extended correction follows from the
cutoff formula and primitive alone, by native differential naturality. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter TopologicalSpace MeasureTheory Module
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.CompactEuclideanStokes
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCutoffStokes

section Ambient
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem nativeCutoffCorrection_eq_wedgeExtend {k : ℕ} (U : Opens M)
    (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ) (β : Form E U k) :
    nativeCutoffCorrection U χ β =
      nativeWedgeOne (nativeCutoffDifferential (E := E) χ) (nativeOpenFormExtend U β) := by
  funext p
  by_cases hp : p ∈ U
  · let q : U := ⟨p,hp⟩
    have h := nativeOpenFormExtend_apply U
      (nativeWedgeOne (nativeCutoffDifferential (χ ∘ (Subtype.val : U → M))) β) q
    change nativeCutoffCorrection U χ β p = _ at h
    rw [h]
    have hB : nativeOpenFormExtend U β p = β q := nativeOpenFormExtend_apply U β q
    have hD : nativeCutoffDifferential (E := E) (χ ∘ (Subtype.val : U → M)) q =
        nativeCutoffDifferential (E := E) χ p := by
      rw [← nativeCutoffDifferential_pullback U χ hχ,nativeOpenPullback_eval]
    let B : NativeAlt E k := β q
    let A : NativeAlt E 1 := nativeCutoffDifferential (E := E) χ p
    let D : NativeAlt E 1 := nativeCutoffDifferential (E := E) (χ ∘ (Subtype.val : U → M)) q
    let B' : NativeAlt E k := nativeOpenFormExtend U β p
    have H : D = A := hD
    have HB : B' = B := hB
    change wedgeCovector (nativeOneCovector D) B = wedgeCovector (nativeOneCovector A) B'
    rw [H,HB]
  · have h := nativeOpenFormExtend_off U
      (nativeWedgeOne (nativeCutoffDifferential (χ ∘ (Subtype.val : U → M))) β) hp
    change nativeCutoffCorrection U χ β p = 0 at h
    rw [h]
    let A : NativeAlt E 1 := nativeCutoffDifferential (E := E) χ p
    let B : NativeAlt E k := nativeOpenFormExtend U β p
    have hB : B = 0 := nativeOpenFormExtend_off U β hp
    change (0 : NativeAlt E (k+1)) = wedgeCovector (nativeOneCovector A) B
    rw [hB]
    ext v
    simp [wedgeCovector_apply]

theorem nativeCutoffCorrection_inChart_wedge {k : ℕ} (U : Opens M)
    (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ) (β : Form E U k)
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    Form.inChart (nativeCutoffCorrection U χ β) p y =
      wedgeCovector (fderiv ℝ (χ ∘ (chartAt E p).symm) y)
        (Form.inChart (nativeOpenFormExtend U β) p y) := by
  rw [nativeCutoffCorrection_eq_wedgeExtend U χ hχ, nativeInChart_wedgeOne]
  simp only [nativeCutoffDifferential_chartCovector χ hχ p hy]

end Ambient

/-- The zero-extended one-form model in the compact integral's actual
positive coordinates. This is the primitive, not yet the correction. -/
def nativeCartesianChartPrimitive {w : ℤ} (θ : NativeCircleConnection (nativeWeightAction w).movingAction)
    (μ : ℂ → ℝ) (y : Coordinates 1) : NativeAlt (Coordinates 1) 1 :=
  (show NativeAlt ℂ 1 from nativeOpenFormExtend (nativeWeightAction w).movingLocus
    (nativeWeightFirstPrimitive w θ μ) (nativePlaneCoordComplex y)).compContinuousLinearMap
    nativePlaneCoordComplex.toContinuousLinearMap

private theorem nativePlane_cutoffCovector (ε : ℝ) (hε : 0 < ε) (z : ℂ) :
    nativeOneCovector (show NativeAlt ℂ 1 from nativeCutoffDifferential (nativeFlatRadialPlane ε) z) =
      fderiv ℝ (nativeFlatRadialPlane ε) z := by
  ext v
  rw [nativeOneCovector_apply]
  change Form.eval₁ (nativeCutoffDifferential (E := ℂ) (nativeFlatRadialPlane ε)) z v = _
  rw [nativeFunctionForm_derivative_eval _ (nativeFlatRadialPlane_smooth hε).contMDiff,
    mfderiv_eq_fderiv]
  rfl

/-- Exact differentiated flat cutoff on the actual punctured complex
model, transported by the positive continuous-linear identification. -/
theorem nativeCartesianChartModel_flat_wedge {ε : ℝ} (hε : 0 < ε)
    (w : ℤ) (θ : NativeCircleConnection (nativeWeightAction w).movingAction)
    (μ : ℂ → ℝ) (y : Coordinates 1) :
    nativeCartesianChartModel
      (nativePlaneRadialCorrection w θ μ (fun r => nativeFlatAnnulusProfile (r/ε))) y =
        wedgeCovector (fderiv ℝ (nativeFlatRadialPlane ε ∘ nativePlaneCoordComplex) y)
          (nativeCartesianChartPrimitive θ μ y) := by
  let U := (nativeWeightAction w).movingLocus
  let L := nativePlaneCoordComplex
  let z := L y
  let f := nativeFlatRadialPlane ε
  let β := nativeWeightFirstPrimitive w θ μ
  have hcomp : fderiv ℝ (f ∘ L) y = (fderiv ℝ f z).comp L.toContinuousLinearMap := by
    exact (((nativeFlatRadialPlane_smooth hε).differentiable (by simp) z).hasFDerivAt.comp y
      L.toContinuousLinearMap.hasFDerivAt).fderiv
  have H : nativeOpenFormExtend U
      (nativePlaneRadialCorrection w θ μ (fun r => nativeFlatAnnulusProfile (r/ε))) =
      nativeWedgeOne (nativeCutoffDifferential (E := ℂ) f) (nativeOpenFormExtend U β) := by
    exact nativeCutoffCorrection_eq_wedgeExtend U f
      (nativeFlatRadialPlane_smooth hε).contMDiff β
  unfold nativeCartesianChartModel nativeCartesianChartPrimitive
  rw [show nativeOpenFormExtend U
      (nativePlaneRadialCorrection w θ μ (fun r => nativeFlatAnnulusProfile (r/ε))) z =
      nativeWedgeOne (nativeCutoffDifferential (E := ℂ) f) (nativeOpenFormExtend U β) z
    from congrFun H z]
  let B : NativeAlt ℂ 1 := nativeOpenFormExtend U β z
  let A : NativeAlt ℂ 1 := nativeCutoffDifferential (E := ℂ) f z
  have hA : nativeOneCovector A = fderiv ℝ f z := nativePlane_cutoffCovector ε hε z
  change ContinuousAlternatingMap.compContinuousLinearMap
      (wedgeCovector (nativeOneCovector A) B) L.toContinuousLinearMap =
    wedgeCovector (fderiv ℝ (f ∘ L) y) (B.compContinuousLinearMap L.toContinuousLinearMap)
  rw [wedgeCovector_comp, hA, hcomp]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
  [IsManifold 𝓘(ℝ,Coordinates 1) ∞ M]

/-- A genuine local primitive comparison determines the cutoff correction.
In particular the matching of differentiated annulus tensors is no
longer an extra hypothesis if the primitive and cutoff match. -/
theorem nativeFlatRadialCorrection_inChart_match {ε : ℝ} (hε : 0 < ε)
    (U : Opens M) (β : Form (Coordinates 1) U 1)
    (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,Coordinates 1) 𝓘(ℝ,ℝ) ∞ χ)
    (p : M) (V : Opens M) {y : Coordinates 1} (hy : y ∈ (chartAt (Coordinates 1) p).target)
    (hyV : (chartAt (Coordinates 1) p).symm y ∈ V)
    (hcut : ∀ x ∈ V, χ x = nativeFlatRadialPlane ε (nativePlaneChartCoord p x))
    (w : ℤ) (θ : NativeCircleConnection (nativeWeightAction w).movingAction) (μ : ℂ → ℝ)
    (hβ : Form.inChart (nativeOpenFormExtend U β) p y = nativeCartesianChartPrimitive θ μ y) :
    Form.inChart (nativeCutoffCorrection U χ β) p y =
      nativeCartesianChartModel
        (nativePlaneRadialCorrection w θ μ (fun r => nativeFlatAnnulusProfile (r/ε))) y := by
  let e := chartAt (Coordinates 1) p
  have he : (χ ∘ e.symm) =ᶠ[𝓝 y] nativeFlatRadialPlane ε ∘ nativePlaneCoordComplex := by
    filter_upwards [e.open_target.mem_nhds hy,
      (e.continuousAt_symm hy).eventually (V.isOpen.mem_nhds hyV)] with x hx hxV
    change χ (e.symm x) = nativeFlatRadialPlane ε (nativePlaneCoordComplex x)
    rw [hcut _ hxV]
    change nativeFlatRadialPlane ε (nativePlaneCoordComplex (e (e.symm x))) = _
    rw [e.right_inv hx]
  rw [nativeCutoffCorrection_inChart_wedge U χ hχ β p hy, he.fderiv_eq, hβ,
    nativeCartesianChartModel_flat_wedge hε]

end CannasHarness.Smooth.NativeCutoffStokes
