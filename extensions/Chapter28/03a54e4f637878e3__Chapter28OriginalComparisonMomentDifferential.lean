import CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian

/-! Actual original/constructed moment differentials match under the
ACHIEVED nonlinear equivariant symplectic comparison, using an ORIGINAL
all-point Hamiltonian equation explicitly. No moment matching is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalComparisonMomentDifferential
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28RawInvariantOrbitMoserData
open CannasHarness.Chapter28ControlledOrbitMoserFlow
open CannasHarness.Chapter28OrbitRelativeSymplecticComparison
open CannasHarness.Chapter28CanonicalOrbitModelMoment
open CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (P : ActualRadialOrbitTube ψ p C)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Q" => TubeQuotient P.tube
local instance actualQuotientCharts : ChartedSpace E Q := tubeChartedSpace P.tube
local instance actualQuotientManifold : IsManifold IE ∞ Q := tube_isManifold P.tube




variable (A : ActualInvariantOrbitMoserData eta hPres S C P)
  (F : ActualControlledOrbitMoserFlow eta hPres S C P A)

/-- TRUE original original-G infinitesimal action, not a selected frame. -/
def actualOriginalGenerator (a : D) (x : M) : E :=
  mfderiv 𝓘(ℝ,D) IE (fun h : G ↦ ψ.action h x) 1 a

theorem actualOrbitComparisonMap_smooth :
    ContMDiff IE IE ∞ (actualOrbitComparisonMap eta hPres S C P A F) :=
  (originalTubeMap_smooth P.tube).comp (F.phi.atTime 1).contMDiff_toFun

/-- Native differentiation of the ACTUAL all-G equivariance gives the
exact original infinitesimal action. No infinitesimal intertwiner is input. -/
theorem actualOrbitComparison_generator (a : D) (q : Q) (hq : q∈F.V) :
    (mfderiv IE IE (actualOrbitComparisonMap eta hPres S C P A F) q : E→L[ℝ]E)
      (canonicalOrbitGenerator (E := E) eta S C P a q)=
        actualOriginalGenerator (E := E) (ψ := ψ) a (actualOrbitComparisonMap eta hPres S C P A F q) := by
  let j := actualOrbitComparisonMap eta hPres S C P A F
  let act : G→Q := fun h ↦ quotientAction P.tube h q
  have hAct : ContMDiff 𝓘(ℝ,D) IE ∞ act := (quotientAction_smooth P.tube).comp (contMDiff_id.prodMk contMDiff_const)
  have hJ := actualOrbitComparisonMap_smooth eta hPres S C P A F
  have hComp := mfderiv_comp (1 : G) (hJ.mdifferentiableAt (x := act 1) (by simp))
    (hAct.mdifferentiableAt (x := 1) (by simp))
  have hVal := congrArg (fun L : D→L[ℝ]E ↦ L a) hComp
  change (mfderiv 𝓘(ℝ,D) IE (j ∘ act) 1 : D→L[ℝ]E) a=
    (mfderiv IE IE j (act 1) : E→L[ℝ]E) (canonicalOrbitGenerator (E := E) eta S C P a q) at hVal
  have hFun : j ∘ act=(fun h : G ↦ ψ.action h (j q)) :=
    funext (fun h ↦ actual_original_orbit_comparison_equivariant eta hPres S C P A F h q hq)
  have hFunVal := congrArg (fun f : G→M ↦ (mfderiv 𝓘(ℝ,D) IE f 1 : D→L[ℝ]E) a) hFun
  have hBase := congrArg (fun x : Q ↦ (mfderiv IE IE j x : E→L[ℝ]E)
    (canonicalOrbitGenerator (E := E) eta S C P a q)) (quotientAction_one P.tube q)
  exact (hVal.trans hBase).symm.trans hFunVal

variable (mu : M→D→L[ℝ]ℝ)
  (hMu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D→L[ℝ]ℝ) ∞ mu)
  (hHam : ∀ (a : D) (x : M) (v : E),
    (show E [⋀^Fin 2]→L[ℝ]ℝ from eta.form x) ![actualOriginalGenerator (E := E) (ψ := ψ) a x,v]=
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun y : M ↦ mu y a) x v)

include hMu hHam in
/-- The ORIGINAL all-neighborhood Hamiltonian equation and proved
nonlinear equivariant symplectic comparison identify actual scalar
moment differentials on the SAME achieved common initial domain. -/
theorem actual_original_model_moment_differential (a : D) (q : Q) (hq : q∈F.V) (v : E) :
    mfderiv IE IR (fun x : Q ↦ mu (actualOrbitComparisonMap eta hPres S C P A F x) a) q v=
      mfderiv IE IR (fun x : Q ↦ canonicalOrbitMomentCore eta S C P x a) q v := by
  let j := actualOrbitComparisonMap eta hPres S C P A F
  let y := j q
  let dj : E→L[ℝ]E := mfderiv IE IE j q
  let gen := canonicalOrbitGenerator (E := E) eta S C P a q
  have hMuA : ContMDiff IE IR ∞ (fun x : M ↦ mu x a) :=
    (ContinuousLinearMap.apply ℝ ℝ a).contDiff.contMDiff.comp hMu
  have hJ := actualOrbitComparisonMap_smooth eta hPres S C P A F
  have hComp := mfderiv_comp q (hMuA.mdifferentiableAt (x := y) (by simp)) (hJ.mdifferentiableAt (x := q) (by simp))
  have hVal := congrArg (fun L : E→L[ℝ]ℝ ↦ L v) hComp
  have hSym := actual_original_orbit_symplectic_comparison eta hPres S C P A F q hq
  have hEval := congrArg (fun B : E [⋀^Fin 2]→L[ℝ]ℝ ↦ B ![gen,v]) hSym
  change (show E [⋀^Fin 2]→L[ℝ]ℝ from eta.form y) (dj ∘ ![gen,v])=
    (show E [⋀^Fin 2]→L[ℝ]ℝ from (orbitModelForm eta hPres S C P).form q) ![gen,v] at hEval
  have hVec : dj ∘ ![gen,v]=![dj gen,dj v] := by funext i; fin_cases i <;> rfl
  have hPair : (show E [⋀^Fin 2]→L[ℝ]ℝ from eta.form y) ![dj gen,dj v]=
      (show E [⋀^Fin 2]→L[ℝ]ℝ from (orbitModelForm eta hPres S C P).form q) ![gen,v] :=
    (congrArg (show E [⋀^Fin 2]→L[ℝ]ℝ from eta.form y) hVec.symm).trans hEval
  have hGen := actualOrbitComparison_generator eta hPres S C P A F a q hq
  have hSlot := congrArg (fun u : E ↦ (show E [⋀^Fin 2]→L[ℝ]ℝ from eta.form y) ![u,dj v]) hGen
  exact hVal.trans ((hHam a y (dj v)).symm.trans (hSlot.symm.trans
    (hPair.trans (canonicalOrbitMomentCore_hamiltonian eta hPres S C P a q v))))

/-- Difference component, with the constant original orbit value NOT
silently differentiated away or assumed to vanish. -/
def actualMomentDifferenceComponent (a : D) (q : Q) : ℝ :=
  mu (actualOrbitComparisonMap eta hPres S C P A F q) a-canonicalOrbitMomentCore eta S C P q a

include hMu in
theorem actualMomentDifferenceComponent_smooth (a : D) :
    ContMDiff IE IR ∞ (actualMomentDifferenceComponent eta hPres S C P A F mu a) :=
  (((ContinuousLinearMap.apply ℝ ℝ a).contDiff.contMDiff.comp hMu).comp
    (actualOrbitComparisonMap_smooth eta hPres S C P A F)).sub
      ((ContinuousLinearMap.apply ℝ ℝ a).contDiff.contMDiff.comp (canonicalOrbitMomentCore_smooth eta hPres S C P))

include hMu hHam in
/-- Its ZERO actual differential is DERIVED, not assumed as an
input that would already encode the desired moment matching. -/
theorem actualMomentDifferenceComponent_derivative_zero (a : D) (q : Q) (hq : q∈F.V) (v : E) :
    mfderiv IE IR (actualMomentDifferenceComponent eta hPres S C P A F mu a) q v=0 := by
  have hL : ContMDiff IE IR ∞ (fun x : Q ↦ mu (actualOrbitComparisonMap eta hPres S C P A F x) a) :=
    ((ContinuousLinearMap.apply ℝ ℝ a).contDiff.contMDiff.comp hMu).comp
      (actualOrbitComparisonMap_smooth eta hPres S C P A F)
  have hR : ContMDiff IE IR ∞ (fun x : Q ↦ canonicalOrbitMomentCore eta S C P x a) :=
    (ContinuousLinearMap.apply ℝ ℝ a).contDiff.contMDiff.comp (canonicalOrbitMomentCore_smooth eta hPres S C P)
  have h := mfderiv_sub (hL.mdifferentiableAt (x := q) (by simp)) (hR.mdifferentiableAt (x := q) (by simp))
  have hv := congrArg (fun L : E→L[ℝ]ℝ ↦ L v) h
  exact hv.trans (sub_eq_zero.mpr (actual_original_model_moment_differential eta hPres S C P A F mu hMu hHam a q hq v))

end CannasHarness.Chapter28OriginalComparisonMomentDifferential
