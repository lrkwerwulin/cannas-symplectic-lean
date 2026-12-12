import CannasHarness.Chapter28ActualZeroSaturationJet

/-! Literal source-side WHOLE AMBIENT original zero-orbit comparison.
This identifies every tangent slot after the actual original saturation
jet, not only tangent vectors to the orbit and not a supplied match. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalSourceZeroComparison
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeContinuousAnnihilatorTransport
open CannasHarness.Chapter28CanonicalNormalFiberTransport
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalTransportedCouplingSource
open CannasHarness.Chapter28ActualCouplingZeroTensor
open CannasHarness.Chapter28CanonicalZeroFrame
open CannasHarness.Chapter28ActualZeroSaturationJet
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (omega : M → LinearMap.BilinForm ℝ E) (S : ActualCanonicalOrbitFiber ψ p (omega p))
  (hn : (omega p).Nondegenerate)
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (T : ActualTopologicalAssociatedTube ψ p C)
local notation "N" => (S.W ⊔ S.T : Submodule ℝ E)
local notation "Fiber" => (nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W
local notation "X" => D×Fiber
local notation "Y" => D×N
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,N)
local instance sourceCharts : ChartedSpace Y (G×normalOpen T) := associatedSourceChartedSpace T

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Correct SAME-normal full source tangent cancellation. -/
theorem canonicalZeroFrame_inverse_transport (g : G) (u : Y) :
    canonicalZeroFrame S hn g ((annProductTangent S hn).symm u) =
      originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g u.1) + u.2.val := by
  change originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g u.1) +
    (canonicalNormalFiberEquiv S hn ((canonicalNormalFiberEquiv S hn).symm u.2)).val = _
  exact congrArg (fun n : N ↦
    originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g u.1) + n.val)
      ((canonicalNormalFiberEquiv S hn).apply_symm_apply u.2)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- The actual inverse source transport preserves the genuine zero point. -/
theorem annAmbientInverse_zero (g : G) :
    annAmbientInverse S hn C T (g,⟨0,T.normal_zero⟩) = (g,0) := by
  apply Prod.ext
  · rfl
  · change (canonicalNormalFiberEquiv S hn).symm (0 : N) = 0
    exact map_zero _

variable (F : ActualOrbitLocalFactorization ψ p) (ha : (omega p).IsAlt)
  (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)

include ha homega in
/-- Actual source model versus the WHOLE original tangent pairing at p,
through SAME canonical source normal, with all momentum/slice terms. -/
theorem canonicalOldCoupling_zero_pairing (g : G) (u v : Y) :
    canonicalOldCouplingTwoForm S hn C T F (g,⟨0,T.normal_zero⟩) ![u,v] =
      omega p
        (originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g u.1) + u.2.val)
        (originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g v.1) + v.2.val) := by
  let z : G×normalOpen T := (g,⟨0,T.normal_zero⟩)
  let J := annProductTangent S hn
  have hForm := congrArg (fun A : Y [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![u,v])
    (canonicalOldCouplingTwoForm_formula S hn C T F z)
  have ht : J.symm.toContinuousLinearMap ∘ ![u,v] = ![J.symm u,J.symm v] := by
    funext i
    fin_cases i <;> rfl
  change canonicalOldCouplingTwoForm S hn C T F z ![u,v] =
    actualProductCouplingTwoForm S.W F (omega p) (annAmbientInverse S hn C T z)
      (J.symm.toContinuousLinearMap ∘ ![u,v]) at hForm
  have hSource : canonicalOldCouplingTwoForm S hn C T F z ![u,v] =
      actualProductCouplingTwoForm S.W F (omega p) (g,0) ![J.symm u,J.symm v] :=
    hForm.trans ((congrArg (actualProductCouplingTwoForm S.W F (omega p) (annAmbientInverse S hn C T z)) ht).trans
      (congrArg (fun q : G×Fiber ↦ actualProductCouplingTwoForm S.W F (omega p) q ![J.symm u,J.symm v])
        (annAmbientInverse_zero omega S hn C T g)))
  have hZero := actualProductCouplingTwoForm_zero_full F S.W S.slice_invariant omega ha homega g (J.symm u) (J.symm v)
  have hPair := canonicalZeroFrame_signed_pairing S hn ha g (J.symm u) (J.symm v)
  exact (hSource.trans (hZero.trans hPair.symm)).trans
    (congrArg₂ (fun a b : E ↦ omega p a b)
      (canonicalZeroFrame_inverse_transport omega S hn g u)
      (canonicalZeroFrame_inverse_transport omega S hn g v))

include ha homega in
/-- ACTUAL original saturation comparison on the ENTIRE source tangent
fiber at EVERY point of the original zero orbit. Nothing is restricted
to vectors tangent to the orbit. -/
theorem canonicalOldCoupling_zero_original (g : G) (u v : Y) :
    canonicalOldCouplingTwoForm S hn C T F (g,⟨0,T.normal_zero⟩) ![u,v] =
      omega (ψ.action g p)
        (mfderiv IP 𝓘(ℝ,E) (actualSaturationMap T) (g,⟨0,T.normal_zero⟩) u)
        (mfderiv IP 𝓘(ℝ,E) (actualSaturationMap T) (g,⟨0,T.normal_zero⟩) v) := by
  have hPair := canonicalOldCoupling_zero_pairing omega S hn C T F ha homega g u v
  have hU := actualSaturationMap_zero_native_jet C T g u
  have hV := actualSaturationMap_zero_native_jet C T g v
  have hPres := homega g
    (originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g u.1) + u.2.val)
    (originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g v.1) + v.2.val)
  exact hPair.trans (hPres.symm.trans (congrArg₂ (fun a b : E ↦ omega (ψ.action g p) a b) hU.symm hV.symm))

end CannasHarness.Chapter28CanonicalSourceZeroComparison
