import CannasHarness.Chapter28FlatActualOrbitHomotopy

/-! Exact original-action invariance of the separately named flattened
native integral. The proof uses actual joint native time/space columns,
not a flow generator or a false original-timing equality. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold Interval
namespace CannasHarness.Chapter28FlatOrbitIntegralInvariance
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06NativeHomotopyCharts
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28RadialActionNativeDerivatives
open CannasHarness.Chapter28ActualRelativeCandidateInvariance
open CannasHarness.Chapter28FlatActualOrbitHomotopy
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (T : ActualTopologicalAssociatedTube ψ p C)

section NativeColumns
variable (H : TubeQuotient T × ℝ → TubeQuotient T)

def nativeTimeColumn (q : TubeQuotient T) (t : ℝ) : E := by
  letI := tubeChartedSpace T
  exact (mfderiv ((𝓘(ℝ,E)).prod IR) I H (q,t) : (E × ℝ) →L[ℝ] E) (0,1)

def nativeSpaceColumn (q : TubeQuotient T) (t : ℝ) : E →L[ℝ] E := by
  letI := tubeChartedSpace T
  exact (mfderiv ((𝓘(ℝ,E)).prod IR) I H (q,t) : (E × ℝ) →L[ℝ] E).comp (ContinuousLinearMap.inl ℝ E ℝ)

/-- The full native temporal column is the genuine time-curve derivative. -/
theorem nativeTimeColumn_slice
    (hH : letI := tubeChartedSpace T; ContMDiff ((𝓘(ℝ,E)).prod IR) I ∞ H)
    (q : TubeQuotient T) (t : ℝ) :
    letI := tubeChartedSpace T
    nativeTimeColumn T H q t = (mfderiv IR I (fun s : ℝ ↦ H (q,s)) t : ℝ →L[ℝ] E) (1 : ℝ) := by
  letI := tubeChartedSpace T
  have hj : MDifferentiableAt IR ((𝓘(ℝ,E)).prod IR) (fun s : ℝ ↦ (q,s)) t :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hd := mfderiv_comp t (hH.mdifferentiableAt (by simp)) hj
  rw [mfderiv_prod_right] at hd
  have h := congrArg (fun A : ℝ →L[ℝ] E ↦ A (1 : ℝ)) hd
  exact h.symm

/-- The full native spatial block is the actual fixed-time derivative. -/
theorem nativeSpaceColumn_slice
    (hH : letI := tubeChartedSpace T; ContMDiff ((𝓘(ℝ,E)).prod IR) I ∞ H)
    (q : TubeQuotient T) (t : ℝ) :
    letI := tubeChartedSpace T
    nativeSpaceColumn T H q t = (mfderiv I I (fun x : TubeQuotient T ↦ H (x,t)) q : E →L[ℝ] E) := by
  letI := tubeChartedSpace T
  have hj : MDifferentiableAt I ((𝓘(ℝ,E)).prod IR) (fun x : TubeQuotient T ↦ (x,t)) q :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hd := mfderiv_comp q (hH.mdifferentiableAt (by simp)) hj
  rw [mfderiv_prod_left] at hd
  exact hd.symm


/-- Native time-column equivariance for an actual noninvertible homotopy. -/
theorem nativeTimeColumn_equivariant
    (hH : letI := tubeChartedSpace T; ContMDiff ((𝓘(ℝ,E)).prod IR) I ∞ H)
    (hEquiv : ∀ (a : G) (q : TubeQuotient T) (t : ℝ),
      H (quotientAction T a q,t) = quotientAction T a (H (q,t)))
    (a : G) (q : TubeQuotient T) (t : ℝ) :
    nativeTimeColumn T H (quotientAction T a q) t =
      nativeActionDifferential T a (H (q,t)) (nativeTimeColumn T H q t) := by
  letI := tubeChartedSpace T
  let A := nativeQuotientActionDiffeomorph T a
  let f : ℝ → TubeQuotient T := fun s ↦ H (q,s)
  have hf : ContMDiff IR I ∞ f := hH.comp (contMDiff_const.prodMk contMDiff_id)
  have he : (fun s : ℝ ↦ H (quotientAction T a q,s)) = A.toEquiv ∘ f := funext (hEquiv a q)
  have hd := mfderiv_comp t (A.contMDiff_toFun.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [← he] at hd
  have hv := congrArg (fun B : ℝ →L[ℝ] E ↦ B (1 : ℝ)) hd
  have ha := nativeTimeColumn_slice T H hH (quotientAction T a q) t
  have hq := nativeTimeColumn_slice T H hH q t
  exact ha.trans (hv.trans (congrArg (nativeActionDifferential T a (H (q,t))) hq.symm))

/-- Native spatial-column equivariance under the original fixed G action. -/
theorem nativeSpaceColumn_equivariant
    (hH : letI := tubeChartedSpace T; ContMDiff ((𝓘(ℝ,E)).prod IR) I ∞ H)
    (hEquiv : ∀ (a : G) (q : TubeQuotient T) (t : ℝ),
      H (quotientAction T a q,t) = quotientAction T a (H (q,t)))
    (a : G) (q : TubeQuotient T) (t : ℝ) (v : E) :
    nativeSpaceColumn T H (quotientAction T a q) t (nativeActionDifferential T a q v) =
      nativeActionDifferential T a (H (q,t)) (nativeSpaceColumn T H q t v) := by
  letI := tubeChartedSpace T
  let A := nativeQuotientActionDiffeomorph T a
  let f : TubeQuotient T → TubeQuotient T := fun x ↦ H (x,t)
  have hf : ContMDiff I I ∞ f := hH.comp (contMDiff_id.prodMk contMDiff_const)
  have he : f ∘ A.toEquiv = A.toEquiv ∘ f := funext (fun q ↦ hEquiv a q t)
  have h1 := mfderiv_comp q (hf.mdifferentiableAt (by simp)) (A.contMDiff_toFun.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp q (A.contMDiff_toFun.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [he] at h1
  have hv := congrArg (fun B : E →L[ℝ] E ↦ B v) (h1.symm.trans h2)
  rw [nativeSpaceColumn_slice T H hH,nativeSpaceColumn_slice T H hH]
  exact hv

/-- Exact native intrinsic integrand evaluation, without chart replacement. -/
theorem nativeIntegrand_eval (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (q : TubeQuotient T) (t : ℝ) (v : E) :
    letI := tubeChartedSpace T
    nativeIntegrand (E := E) H beta q t ![v] =
      beta (H (q,t)) ![nativeTimeColumn T H q t,nativeSpaceColumn T H q t v] := by
  letI := tubeChartedSpace T
  simp only [nativeIntegrand,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Actual native-integrand G invariance; no invariant primitive supplied. -/
theorem nativeIntegrand_action_pullback
    (hH : letI := tubeChartedSpace T; ContMDiff ((𝓘(ℝ,E)).prod IR) I ∞ H)
    (hEquiv : ∀ (a : G) (q : TubeQuotient T) (t : ℝ),
      H (quotientAction T a q,t) = quotientAction T a (H (q,t)))
   
    (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hInv : ∀ (a : G) (q : TubeQuotient T) (u v : E), beta (quotientAction T a q)
      ![nativeActionDifferential T a q u,nativeActionDifferential T a q v] = beta q ![u,v])
    (a : G) (q : TubeQuotient T) (t : ℝ) :
    letI := tubeChartedSpace T
    oneFormPullback (nativeActionDifferential T a q)
      (nativeIntegrand (E := E) H beta (quotientAction T a q) t) = nativeIntegrand H beta q t := by
  letI := tubeChartedSpace T
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [hv,oneFormPullback_eval,nativeIntegrand_eval,nativeIntegrand_eval,hEquiv,
    nativeTimeColumn_equivariant T H hH hEquiv,nativeSpaceColumn_equivariant T H hH hEquiv]
  exact hInv a (H (q,t)) (nativeTimeColumn T H q t) (nativeSpaceColumn T H q t (v 0))

/-- Exact all-degree-one intrinsic integral invariance; not a claim of dα. -/
theorem nativePrimitive_action_pullback
    (hH : letI := tubeChartedSpace T; ContMDiff ((𝓘(ℝ,E)).prod IR) I ∞ H)
    (hEquiv : ∀ (a : G) (q : TubeQuotient T) (t : ℝ),
      H (quotientAction T a q,t) = quotientAction T a (H (q,t)))
   
    (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hInv : ∀ (a : G) (q : TubeQuotient T) (u v : E), beta (quotientAction T a q)
      ![nativeActionDifferential T a q u,nativeActionDifferential T a q v] = beta q ![u,v])
    (a : G) (q : TubeQuotient T) :
    letI := tubeChartedSpace T
    oneFormPullback (nativeActionDifferential T a q)
      (nativePrimitive (E := E) H beta (quotientAction T a q)) = nativePrimitive H beta q := by
  letI := tubeChartedSpace T
  let A := oneFormPullback (nativeActionDifferential T a q)
  have he : (∫ t in (0 : ℝ)..1, A (nativeIntegrand (E := E) H beta (quotientAction T a q) t)) =
      ∫ t in (0 : ℝ)..1, nativeIntegrand H beta q t := by
    apply intervalIntegral.integral_congr
    intro t _
    exact nativeIntegrand_action_pullback T H hH hEquiv beta hInv a q t
  exact (linearEquiv_intervalIntegral_comm A _ 0 1).symm.trans he
end NativeColumns

/-- G invariance of the SEPARATELY NAMED actual flattened integral. -/
theorem flatOrbitIntegral_action_pullback [LieGroup 𝓘(ℝ,D) ∞ G]
    (P : ActualRadialOrbitTube ψ p C)
    (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hInv : ActualActionInvariantTwo P beta) (a : G) (q : TubeQuotient P.tube) :
    oneFormPullback (nativeActionDifferential P.tube a q)
      (flatOrbitIntegral P beta (quotientAction P.tube a q)) = flatOrbitIntegral P beta q := by
  letI := tubeChartedSpace P.tube
  exact nativePrimitive_action_pullback P.tube (flatOrbitHomotopy P) (flatOrbitHomotopy_smooth P)
    (flatOrbitHomotopy_equivariant P) beta hInv a q

end CannasHarness.Chapter28FlatOrbitIntegralInvariance
