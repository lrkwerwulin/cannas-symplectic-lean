import CannasHarness.Chapter30ActualRegularLevelKernelCurves
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Smooth enhancement of the actual native local left inverse of an
immersion, needed for true smooth maps into the original level when
later identifying the inverse moment tube. All main chart, projection
and inverse-function inputs are constructed; no ambient smooth
left inverse is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

noncomputable section
open Set Function Filter Topology ChartedSpace Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {F E Z M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A genuinely C-infinity native left inverse around an actual immersion
point, derived by projecting its derivative to a left inverse and
performing the genuine inverse function theorem in the native charts. -/
theorem actual_native_immersion_has_smooth_left_inverse_germ (i : Z → M)
    (hi : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i) (z : Z)
    (hDI : Injective (show F →L[ℝ] E from mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i z)) :
    ∃ r : M → Z, r (i z)=z ∧ ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ r (i z) ∧
      ∀ᶠ z' in 𝓝 z, r (i z')=z' := by
  let p := i z
  let φ := extChartAt 𝓘(ℝ,F) z
  let τ := extChartAt 𝓘(ℝ,E) p
  let u := φ z
  let D : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i z
  let L : E →L[ℝ] F := D.toLinearMap.leftInverse.toContinuousLinearMap
  have hLD : L.comp D=ContinuousLinearMap.id ℝ F :=
    ContinuousLinearMap.ext (fun v => D.toLinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr hDI) v)
  have hz : z∈φ.source := mem_extChartAt_source z
  have hZ : u∈φ.target := φ.map_source hz
  have hφ : φ.symm u=z := φ.left_inv hz
  have hα : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ φ.symm u :=
    (contMDiffOn_extChartAt_symm z u hZ).contMDiffAt ((isOpen_extChartAt_target z).mem_nhds hZ)
  have hβ : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i (φ.symm u) := hi.contMDiffAt
  have hγ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ τ p :=
    contMDiffAt_extChartAt (I := 𝓘(ℝ,E)) (x := p)
  have hγ' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ τ (i (φ.symm u)) := by
    rw [hφ]
    exact hγ
  let P : F → F := L ∘ τ ∘ i ∘ φ.symm
  have hP : ContDiffAt ℝ ∞ P u :=
    (L.contMDiff.contMDiffAt.comp u (hγ'.comp u (hβ.comp u hα))).contDiffAt
  have hαD : HasMFDerivAt 𝓘(ℝ,F) 𝓘(ℝ,F) φ.symm u (ContinuousLinearMap.id ℝ F) :=
    actual_inverse_extChart_hasMFDerivAt_center z
  have hβD : HasMFDerivAt 𝓘(ℝ,F) 𝓘(ℝ,E) i (φ.symm u) D := by
    rw [hφ]
    exact (hi.mdifferentiableAt (by simp)).hasMFDerivAt
  have hγD : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,E) τ p (ContinuousLinearMap.id ℝ E) :=
    (mfderiv_extChartAt_self (I := 𝓘(ℝ,E)) (x := p)) ▸ (hγ.mdifferentiableAt (by simp)).hasMFDerivAt
  have hγD' : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,E) τ (i (φ.symm u)) (ContinuousLinearMap.id ℝ E) := by
    rw [hφ]
    exact hγD
  have hRaw : HasFDerivAt P (L.comp ((ContinuousLinearMap.id ℝ E).comp
      (D.comp (ContinuousLinearMap.id ℝ F)))) u :=
    (L.hasFDerivAt.hasMFDerivAt.comp u (hγD'.comp u (hβD.comp u hαD))).hasFDerivAt
  let I := ContinuousLinearEquiv.refl ℝ F
  have hDI' : HasFDerivAt P I.toContinuousLinearMap u := by
    have hEq : I.toContinuousLinearMap=ContinuousLinearMap.id ℝ F :=
      ContinuousLinearMap.ext (fun _ => rfl)
    simpa only [ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp,hLD,hEq] using hRaw
  have hStrict := hP.hasStrictFDerivAt' hDI' (by simp)
  let a := hStrict.toOpenPartialHomeomorph P
  have hU : u∈a.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hPu : P u=L (τ p) := congrArg (fun x : Z => L (τ (i x))) hφ
  have hAu : a.symm (L (τ p))=u := hPu ▸ a.left_inv hU
  let r : M → Z := φ.symm ∘ a.symm ∘ L ∘ τ
  have hr : r p=z := by
    change φ.symm (a.symm (L (τ p)))=z
    rw [hAu,hφ]
  have hA₀ : ContDiffAt ℝ ∞ a.symm (P u) := hP.to_localInverse hDI' (by simp)
  have hA : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ a.symm (L (τ p)) := hPu ▸ hA₀.contMDiffAt
  have hα' : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ φ.symm (a.symm (L (τ p))) := by
    rw [hAu]
    exact hα
  have hrD : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ r p :=
    hα'.comp p (hA.comp p (L.contMDiff.contMDiffAt.comp p hγ))
  refine ⟨r,hr,hrD,?_⟩
  have hφCont : ContinuousAt φ z := continuousAt_extChartAt (I:=𝓘(ℝ,F)) z
  have hNear : ∀ᶠ z' in 𝓝 z, φ z'∈a.source :=
    hφCont (a.open_source.mem_nhds hU)
  filter_upwards [(isOpen_extChartAt_source z).mem_nhds hz,hNear] with z' hz' hUz'
  change φ.symm (a.symm (L (τ (i z'))))=z'
  have hEq : a (φ z')=L (τ (i z')) := by
    change L (τ (i (φ.symm (φ z')))) = L (τ (i z'))
    rw [φ.left_inv hz']
  rw [← hEq,a.left_inv hUz',φ.left_inv hz']

#print axioms actual_native_immersion_has_smooth_left_inverse_germ
end CannasHarness.Smooth.Ch30ActualCircleCoupling
