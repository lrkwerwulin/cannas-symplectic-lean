import CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry

/-! Actual smooth full-stabilizer curves acting on the genuine slice.
A real open time window is constructed; operator-norm regularity and
literal native slice jets are derived from unchanged original action.
No smooth atlas for H or supplied infinitesimal matching is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualKernelSliceCurve
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
variable {ψ : SmoothAction D G E M} {p : M} (F : ActualOrbitLocalFactorization ψ p)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)

/-- The genuine open time window where the actual kernel curve is
smooth; no claim at the fallback seam outside this set. -/
def actualKernelCurveTimeWindow (b : K) : Set ℝ :=
  {t | t • b ∈ actualKernelPatchWindow F}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- A real open neighborhood of zero is actually constructed. -/
theorem actualKernelCurveTimeWindow_open (b : K) : IsOpen (actualKernelCurveTimeWindow F b) :=
  (actualKernelPatchWindow_open F).preimage (continuous_id.smul continuous_const)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- The genuine time interval contains the native base time. -/
theorem actualKernelCurveTimeWindow_zero (b : K) : (0 : ℝ) ∈ actualKernelCurveTimeWindow F b := by
  change (0 : ℝ) • b ∈ actualKernelPatchWindow F
  rw [zero_smul]
  exact actualKernelPatchWindow_zero F

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Actual ambient-G C∞ on the whole constructed real window. -/
theorem actualKernelCurve_smoothOn_window (b : K) :
    ContMDiffOn 𝓘(ℝ,ℝ) ID ∞ (fun t ↦ (actualKernelStabilizerCurve F b t).val)
      (actualKernelCurveTimeWindow F b) := by
  let L : ℝ →L[ℝ] K := (ContinuousLinearMap.id ℝ ℝ).smulRight b
  have hL : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,K) ∞ L := L.contDiff.contMDiff
  exact (actualKernelStabilizerPatch_smoothOn F).comp hL.contMDiffOn (fun _ ht ↦ ht)

variable (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)

/-- True operator-norm smoothness of the restricted ACTUAL full-H
action along every ambient-smooth real family. Corestriction is proved
using a constructed projection, not a smooth-H assumption. -/
theorem actualSliceFamily_smoothOn (a : ℝ → ↥(ψ.stabilizer p)) (U : Set ℝ)
    (ha : ContMDiffOn 𝓘(ℝ,ℝ) ID ∞ (fun t ↦ (a t).val) U) :
    ContDiffOn ℝ ∞ (fun t ↦ actualSliceIsotropy W hW (a t)) U := by
  obtain ⟨V,hV⟩ := W.exists_isCompl
  let Q : E →L[ℝ] W := (W.projectionOnto V hV).toContinuousLinearMap
  have hR := actual_isotropy_family_smoothOn ψ p a U ha
  have hSmooth : ContDiffOn ℝ ∞ (fun t ↦ Q.comp
      ((stabilizerRepresentation ψ p (a t)).toContinuousLinearMap.comp W.subtypeL)) U :=
    contDiffOn_const.clm_comp (hR.clm_comp contDiffOn_const)
  apply hSmooth.congr
  intro t _
  ext w
  have hQ : Q (stabilizerRepresentation ψ p (a t) w.val) =
      (⟨stabilizerRepresentation ψ p (a t) w.val,hW (a t) w⟩ : W) :=
    Submodule.projectionOnto_apply_left _ ⟨stabilizerRepresentation ψ p (a t) w.val,hW (a t) w⟩
  exact congrArg Subtype.val hQ.symm

/-- Literal native slice curve determined by the ACTUAL subgroup
curve and the unchanged native representation. -/
def actualKernelSliceCurve (b : K) (w : W) (t : ℝ) : W :=
  actualSliceIsotropy W hW (actualKernelStabilizerCurve F b t) w

/-- The actual W-valued curve is genuinely C∞ on the real window. -/
theorem actualKernelSliceCurve_smoothOn (b : K) (w : W) :
    ContDiffOn ℝ ∞ (actualKernelSliceCurve F W hW b w) (actualKernelCurveTimeWindow F b) :=
  (actualSliceFamily_smoothOn W hW _ _ (actualKernelCurve_smoothOn_window F b)).clm_apply contDiffOn_const

/-- Exact native curve jet on the actual slice. The derivative equals
the genuinely differentiated original operator, not a supplied action
or an abstract Lie-algebra representation. -/
theorem actualKernelSliceCurve_native_jet (b : K) (w : W) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,W) (actualKernelSliceCurve F W hW b w) 0 (1 : ℝ) =
      actualInfinitesimalSlice F W hW b w := by
  obtain ⟨V,hV⟩ := W.exists_isCompl
  let Q : E →L[ℝ] W := (W.projectionOnto V hV).toContinuousLinearMap
  let R : ℝ → E →L[ℝ] E := fun t ↦
    (stabilizerRepresentation ψ p (actualKernelStabilizerCurve F b t)).toContinuousLinearMap
  have hR := actual_isotropy_family_smoothOn ψ p (actualKernelStabilizerCurve F b)
    (actualKernelCurveTimeWindow F b) (actualKernelCurve_smoothOn_window F b)
  have hRD : DifferentiableAt ℝ R 0 :=
    ((hR 0 (actualKernelCurveTimeWindow_zero F b)).contDiffAt
      ((actualKernelCurveTimeWindow_open F b).mem_nhds (actualKernelCurveTimeWindow_zero F b))).differentiableAt (by simp)
  have hE := (ContinuousLinearMap.apply ℝ E w.val).hasFDerivAt.comp 0 hRD.hasFDerivAt
  have hQ := Q.hasFDerivAt.comp 0 hE
  have hFun : (fun t ↦ Q (R t w.val)) = actualKernelSliceCurve F W hW b w := by
    funext t
    exact Submodule.projectionOnto_apply_left _
      ⟨stabilizerRepresentation ψ p (actualKernelStabilizerCurve F b t) w.val,
        hW (actualKernelStabilizerCurve F b t) w⟩
  have hJet := hQ.fderiv
  change fderiv ℝ (fun t ↦ Q (R t w.val)) 0 =
    Q.comp ((ContinuousLinearMap.apply ℝ E w.val).comp (fderiv ℝ R 0)) at hJet
  rw [hFun] at hJet
  have hVal := congrArg (fun L : ℝ →L[ℝ] W ↦ L (1 : ℝ)) hJet
  change fderiv ℝ (actualKernelSliceCurve F W hW b w) 0 (1 : ℝ) =
    Q (fderiv ℝ R 0 (1 : ℝ) w.val) at hVal
  have hRJet : fderiv ℝ R 0 (1 : ℝ) = actualKernelIsotropyDerivative F b :=
    actualKernelIsotropyDerivative_actual_curve F b
  rw [hRJet] at hVal
  have hLeft : Q (actualKernelIsotropyDerivative F b w.val) = actualInfinitesimalSlice F W hW b w :=
    Submodule.projectionOnto_apply_left _ (actualInfinitesimalSlice F W hW b w)
  rw [hLeft] at hVal
  rw [mfderiv_eq_fderiv]
  exact hVal

end CannasHarness.Chapter28ActualKernelSliceCurve
