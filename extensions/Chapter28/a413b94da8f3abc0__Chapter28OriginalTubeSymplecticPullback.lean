import CannasHarness.Chapter28RawWholeZeroOrbitComparison

/-! The ACTUAL original native form pulled to the unchanged quotient is
itself symplectic. Its native differential is derived from the actual
tube diffeomorphism and true open inclusion, not supplied as a match. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalTubeSymplecticPullback
open CannasHarness.Smooth
open CannasHarness.Chapter28NativePullbackSmooth
open CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas

section OpenInclusion
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
/-- Native open-submanifold inclusion has literal identity differential
in the original charted tangent model. -/
theorem nativeOpenInclusion_jet (U : TopologicalSpace.Opens M) (x : U) :
    (mfderiv IE IE (Subtype.val : U → M) x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  have hv := (contMDiff_subtype_val (I := IE) (n := ∞) (U := U)).mdifferentiableAt (by simp) (x := x)
  have hc := mdifferentiableAt_extChartAt (I := IE) (mem_chart_source E x.val)
  have hComp := mfderiv_comp x hc hv
  have hFun : (extChartAt IE x.val) ∘ (Subtype.val : U → M) = extChartAt IE x := by
    funext y
    rfl
  have hS := mfderiv_extChartAt_self (I := IE) (x := x)
  have hT := mfderiv_extChartAt_self (I := IE) (x := x.val)
  apply ContinuousLinearMap.ext
  intro u
  have hCompV := congrArg (fun A : E →L[ℝ] E ↦ A u) hComp
  have hFunV := congrArg (fun f : U → E ↦ mfderiv IE IE f x u) hFun
  have hSV := congrArg (fun A : E →L[ℝ] E ↦ A u) hS
  have hTV := congrArg (fun A : E →L[ℝ] E ↦ A (mfderiv IE IE (Subtype.val : U → M) x u)) hT
  exact hTV.symm.trans (hCompV.symm.trans (hFunV.trans hSV))
end OpenInclusion

section PullbackRadical
variable {E V M Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q] [ChartedSpace V Q]
/-- Native pullback nondegeneracy from actual bijective differentials;
no nondegenerate pullback tensor is supplied. -/
theorem native_pullback_nondegenerate (f : Q → M) (eta : Form E M 2)
    (hEta : Form.IsNondegenerate eta)
    (hD : ∀ q : Q, Function.Bijective (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) f q : V →L[ℝ] E)) :
    Form.IsNondegenerate (Form.pullback (E := V) (F := E) f eta) := by
  intro q u hu
  let A : V →L[ℝ] E := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) f q
  have hZero : A u = 0 := by
    apply hEta (f q) (A u)
    intro v
    obtain ⟨w,hw⟩ := (hD q).2 v
    have h := hu w
    have ht : A ∘ ![u,w] = ![A u,v] := by
      funext i
      fin_cases i
      · rfl
      · exact hw
    exact (congrArg (eta (f q)) ht).symm.trans h
  apply (hD q).1
  exact hZero.trans (map_zero A).symm
end PullbackRadical

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N} (T : ActualTopologicalAssociatedTube ψ p C)
local notation "IE" => 𝓘(ℝ,E)
local instance quotientCharts : ChartedSpace E (TubeQuotient T) := tubeChartedSpace T
local instance quotientManifold : IsManifold IE ∞ (TubeQuotient T) := tube_isManifold T

omit [FiniteDimensional ℝ E] in
/-- Actual original map derivative equals the actual tube-diffeomorphism
jet, since genuine open inclusion contributes identity. -/
theorem originalTubeMap_native_jet (q : TubeQuotient T) :
    (mfderiv IE IE (originalTubeMap T) q : E →L[ℝ] E) =
      (mfderiv IE IE (actualTubeDiffeomorph T) q : E →L[ℝ] E) := by
  have hV := (contMDiff_subtype_val (I := IE) (n := ∞) (U := tubeOpen T)).mdifferentiableAt (by simp) (x := actualTubeDiffeomorph T q)
  have hE := (actualTubeDiffeomorph T).contMDiff_toFun.mdifferentiableAt (by simp) (x := q)
  have h := mfderiv_comp q hV hE
  have hId := nativeOpenInclusion_jet (E := E) (tubeOpen T) (actualTubeDiffeomorph T q)
  apply ContinuousLinearMap.ext
  intro u
  have hV0 := congrArg (fun A : E →L[ℝ] E ↦ A u) h
  have hI0 := congrArg (fun A : E →L[ℝ] E ↦ A (mfderiv IE IE (actualTubeDiffeomorph T) q u)) hId
  exact hV0.trans hI0

omit [FiniteDimensional ℝ E] in
/-- The true original map has actual bijective differential everywhere. -/
theorem originalTubeMap_native_bijective (q : TubeQuotient T) :
    Function.Bijective (mfderiv IE IE (originalTubeMap T) q : E →L[ℝ] E) := by
  let A : E ≃L[ℝ] E := (actualTubeDiffeomorph T).mfderivToContinuousLinearEquiv (by simp) q
  have he : (mfderiv IE IE (originalTubeMap T) q : E →L[ℝ] E) = A.toContinuousLinearMap :=
    originalTubeMap_native_jet T q
  exact he ▸ A.bijective

/-- The genuinely pulled original symplectic form on the SAME quotient. -/
def originalQuotientSymplecticForm (eta : SymplecticForm E M) : SymplecticForm E (TubeQuotient T) where
  form := Form.pullback (E := E) (F := E) (originalTubeMap T) eta.form
  isSymplectic := ⟨native_pullback_smooth (originalTubeMap T) (originalTubeMap_smooth T) eta.form eta.isSymplectic.1,
    native_pullback_closed (originalTubeMap T) (originalTubeMap_smooth T) eta.form eta.isSymplectic.1 eta.isSymplectic.2.1,
    native_pullback_nondegenerate (originalTubeMap T) eta.form eta.isSymplectic.2.2 (originalTubeMap_native_bijective T)⟩

/-- Literal original pullback; no separately chosen form is substituted. -/
theorem originalQuotientSymplecticForm_actual (eta : SymplecticForm E M) :
    (originalQuotientSymplecticForm T eta).form = Form.pullback (E := E) (F := E) (originalTubeMap T) eta.form := rfl

end CannasHarness.Chapter28OriginalTubeSymplecticPullback
