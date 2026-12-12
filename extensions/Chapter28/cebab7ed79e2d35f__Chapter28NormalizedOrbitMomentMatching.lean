import CannasHarness.Chapter28OriginalComparisonMomentDifferential
import CannasHarness.Chapter28NativeRadialMomentConstancy

/-! ACTUAL normalized original/model moment matching on a genuinely
constructed invariant radially retracting open neighborhood. Constants
are removed along real source paths to the ENTIRE normalized zero orbit,
not by assuming an arbitrary open domain connected. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NormalizedOrbitMomentMatching
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28ActualAssociatedRadialMaps
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualKernelConnection
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28RawInvariantOrbitMoserData
open CannasHarness.Chapter28ControlledOrbitMoserFlow
open CannasHarness.Chapter28OrbitRelativeSymplecticComparison
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalOrbitModelMoment
open CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian
open CannasHarness.Chapter28OriginalComparisonMomentDifferential
open CannasHarness.Chapter28ActualRadialMomentNeighborhood
open CannasHarness.Chapter28NativeRadialMomentConstancy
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


/-- Adding the actual original orbit value changes no native scalar
differential: the normalized model still has the TRUE Hamiltonian equation. -/
theorem canonicalOrbitModelMoment_hamiltonian (m0 : D→L[ℝ]ℝ) (a : D) (q : Q) (v : E) :
    (show E [⋀^Fin 2]→L[ℝ]ℝ from (orbitModelForm eta hPres S C P).form q)
      ![canonicalOrbitGenerator (E := E) eta S C P a q,v]=
        mfderiv IE IR (fun x : Q ↦ canonicalOrbitModelMoment eta S C P m0 x a) q v := by
  have hCore : ContMDiff IE IR ∞ (fun x : Q ↦ canonicalOrbitMomentCore eta S C P x a) :=
    (ContinuousLinearMap.apply ℝ ℝ a).contDiff.contMDiff.comp (canonicalOrbitMomentCore_smooth eta hPres S C P)
  have hAdd := mfderiv_add
    (mdifferentiableAt_const : MDifferentiableAt IE IR (fun _ : Q ↦ m0 a) q)
    (hCore.mdifferentiableAt (x := q) (by simp))
  have hVal := congrArg (fun L : E→L[ℝ]ℝ ↦ L v) hAdd
  have hConst : (mfderiv IE IR (fun _ : Q ↦ m0 a) q : E→L[ℝ]ℝ)=0 := mfderiv_const
  have hCEval := congrArg (fun L : E→L[ℝ]ℝ ↦ L v) hConst
  let dCore : E→L[ℝ]ℝ := mfderiv IE IR (fun x : Q ↦ canonicalOrbitMomentCore eta S C P x a) q
  let dNorm : E→L[ℝ]ℝ := mfderiv IE IR (fun x : Q ↦ canonicalOrbitModelMoment eta S C P m0 x a) q
  let dConst : E→L[ℝ]ℝ := mfderiv IE IR (fun _ : Q ↦ m0 a) q
  change dNorm v=dConst v+dCore v at hVal
  change dConst v=0 at hCEval
  have hNorm := hVal.trans ((congrArg (fun r : ℝ ↦ r+dCore v) hCEval).trans (zero_add _))

  exact (canonicalOrbitMomentCore_hamiltonian eta hPres S C P a q v).trans hNorm.symm

/-- TRUE radially stable invariant comparison source neighborhood. -/
def actualMomentMatchingDomain : Set Q := actualRadialCore P F.V

theorem actualMomentMatchingDomain_open : IsOpen (actualMomentMatchingDomain eta hPres S C P A F) :=
  actualRadialCore_open P F.V F.open_V

theorem actualMomentMatchingDomain_subset : actualMomentMatchingDomain eta hPres S C P A F⊆F.V :=
  actualRadialCore_subset P F.V

theorem actualMomentMatchingDomain_contains_orbit : zeroOrbit P.tube⊆actualMomentMatchingDomain eta hPres S C P A F :=
  actualRadialCore_contains_orbit P F.V F.zero_in_V

theorem actualMomentMatchingDomain_invariant (a : G) (q : Q) :
    quotientAction P.tube a q∈actualMomentMatchingDomain eta hPres S C P A F ↔
      q∈actualMomentMatchingDomain eta hPres S C P A F :=
  actualRadialCore_invariant P F.V F.invariant_V a q

theorem actualMomentMatchingDomain_radial (q : Q) (hq : q∈actualMomentMatchingDomain eta hPres S C P A F)
    (r : ℝ) (hr : r∈Icc (0 : ℝ) 1) :
    radialMap P.tube r q∈actualMomentMatchingDomain eta hPres S C P A F := actualRadialCore_radial P F.V q hq r hr

theorem actualMomentMatchingDomain_path_stays (q : Q) (hq : q∈actualMomentMatchingDomain eta hPres S C P A F) (t : ℝ) :
    actualMomentRadialPath P (q,t)∈actualMomentMatchingDomain eta hPres S C P A F :=
  actualMomentRadialPath_stays P F.V q hq t

variable (mu : M→D→L[ℝ]ℝ)
  (hMu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D→L[ℝ]ℝ) ∞ mu)
  (hHam : ∀ (a : D) (x : M) (v : E),
    (show E [⋀^Fin 2]→L[ℝ]ℝ from eta.form x) ![actualOriginalGenerator (E := E) (ψ := ψ) a x,v]=
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun y : M ↦ mu y a) x v)
  (hOrbitValue : ∀ g : G,mu (ψ.action g p)=mu p)

include hOrbitValue in
/-- Normalization is checked on the ENTIRE actual original orbit using
the actual comparison there. No domain connectedness is inserted. -/
theorem actualMomentDifference_zero_orbit_value (a : D) (q : Q) (hq : q∈zeroOrbit P.tube) :
    actualMomentDifferenceComponent eta hPres S C P A F mu a q=mu p a := by
  have hOrig : mu (actualOrbitComparisonMap eta hPres S C P A F q)=mu p := by
    obtain ⟨g,rfl⟩ := hq
    exact (congrArg mu (actual_original_orbit_comparison_zero_representative eta hPres S C P A F g)).trans (hOrbitValue g)
  have hCore : canonicalOrbitMomentCore eta S C P q=0 := by
    have h := canonicalOrbitModelMoment_zero_orbit eta hPres S C P (0 : D→L[ℝ]ℝ) q hq
    change (0 : D→L[ℝ]ℝ)+canonicalOrbitMomentCore eta S C P q=0 at h
    simpa only [zero_add] using h
  have hO := congrArg (fun ell : D→L[ℝ]ℝ ↦ ell a) hOrig
  have hC := congrArg (fun ell : D→L[ℝ]ℝ ↦ ell a) hCore
  change mu (actualOrbitComparisonMap eta hPres S C P A F q) a-canonicalOrbitMomentCore eta S C P q a=mu p a
  exact (congrArg₂ (fun x y : ℝ ↦ x-y) hO hC).trans (sub_zero _)

include hMu hHam hOrbitValue in
/-- ACTUAL native moment matching. The difference differential is
PROVED from original Hamiltonian data/equivariance/symplectic comparison;
its constants vanish along constructed radial paths to each actual
zero-orbit component, with NO connectedness assumption on F.V. -/
theorem actual_original_model_moment_matching (q : Q)
    (hq : q∈actualMomentMatchingDomain eta hPres S C P A F) :
    mu (actualOrbitComparisonMap eta hPres S C P A F q)=canonicalOrbitModelMoment eta S C P (mu p) q := by
  apply ContinuousLinearMap.ext
  intro a
  have h := native_radial_scalar_constant P F.V F.open_V
    (actualMomentDifferenceComponent eta hPres S C P A F mu a)
    (actualMomentDifferenceComponent_smooth eta hPres S C P A F mu hMu a).contMDiffOn
    (fun x hx v ↦ actualMomentDifferenceComponent_derivative_zero eta hPres S C P A F mu hMu hHam a x hx v) q hq
  have hr : radialMap P.tube 0 q∈zeroOrbit P.tube := by
    have h0 := actualMomentRadialPath_endpoint P q
    rwa [actualMomentRadialPath_one] at h0
  have hNorm := h.trans (actualMomentDifference_zero_orbit_value eta hPres S C P A F mu hOrbitValue a _ hr)
  change mu (actualOrbitComparisonMap eta hPres S C P A F q) a-canonicalOrbitMomentCore eta S C P q a=mu p a at hNorm
  change mu (actualOrbitComparisonMap eta hPres S C P A F q) a=mu p a+canonicalOrbitMomentCore eta S C P q a
  linarith only [hNorm]

include hMu hHam hOrbitValue in
/-- LITERAL original moment formula after the ACTUAL nonlinear map on
true ann-product representatives in the smaller matching domain. -/
theorem actual_original_moment_linear_quadratic_formula (a : D) (g : G)
    (ell : nativeKernelAnnihilator (ψ := ψ) (p := p)) (w : S.W)
    (hs : (ell,w)∈annProductOpen S (canonicalMomentNondegenerate eta (p := p)) C P.tube)
    (hq : annProductProjection S (canonicalMomentNondegenerate eta (p := p)) C P.tube (g,⟨(ell,w),hs⟩)∈
      actualMomentMatchingDomain eta hPres S C P A F) :
    mu (actualOrbitComparisonMap eta hPres S C P A F
      (annProductProjection S (canonicalMomentNondegenerate eta (p := p)) C P.tube (g,⟨(ell,w),hs⟩))) a=
    mu p a+ell.val a+(1/2 : ℝ)*originalFormBilinear eta.form p
      (actualKernelIsotropyDerivative P.uniform.factorization (nativeKernelProjection ψ p a) w.val) w.val :=
  (congrArg (fun nu : D→L[ℝ]ℝ ↦ nu a)
    (actual_original_model_moment_matching eta hPres S C P A F mu hMu hHam hOrbitValue _ hq)).trans
      (canonicalOrbitModelMoment_formula eta hPres S C P (mu p) a g ell w hs)

end CannasHarness.Chapter28NormalizedOrbitMomentMatching
