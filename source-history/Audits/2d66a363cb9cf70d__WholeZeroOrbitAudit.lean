import CannasHarness.Chapter28RawWholeZeroOrbitComparison
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalTransportedCouplingSource
open CannasHarness.Chapter28CanonicalAssociatedSymplecticModel
open CannasHarness.Chapter28ActualCouplingZeroTensor
open CannasHarness.Chapter28CanonicalZeroFrame
open CannasHarness.Chapter28ActualZeroSaturationJet
open CannasHarness.Chapter28CanonicalSourceZeroComparison
open CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawWholeZeroOrbitComparison
attribute [local instance] CannasHarness.Chapter28RawCanonicalAssociatedModel.annSourceCharts

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

example (eta : SymplecticForm E M) (p : M) (u v : E) :
    originalFormBilinear eta.form p u v = eta.form p ![u,v] :=
  originalFormBilinear_apply eta.form p u v

example (eta : SymplecticForm E M) (p : M) : (originalFormBilinear eta.form p).IsAlt :=
  originalFormBilinear_isAlt eta.form p

example (eta : SymplecticForm E M) (p : M) : (originalFormBilinear eta.form p).Nondegenerate :=
  originalFormBilinear_nondegenerate eta.form eta.isSymplectic.2.2 p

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
local instance quotientCharts : ChartedSpace E (TubeQuotient T) := tubeChartedSpace T
local instance quotientManifold : IsManifold 𝓘(ℝ,E) ∞ (TubeQuotient T) := tube_isManifold T
variable (F : ActualOrbitLocalFactorization ψ p) (ha : (omega p).IsAlt)
  (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
  (R : UniformOrbitProduct T)

example : actualProductMomentum F (omega p) S.W 0 = 0 := actualProductMomentum_zero F S.W (omega p)

example (s : Fiber) : fderiv ℝ (actualProductMomentum F (omega p) S.W) 0 s = s.1.val :=
  actualProductMomentum_zero_derivative F S.W S.slice_invariant omega ha homega s

example (g : G) (u v : X) : actualProductCouplingTwoForm S.W F (omega p) (g,0) ![u,v] =
    v.2.1.val (nativeLeftCoframe (D := D) g u.1) - u.2.1.val (nativeLeftCoframe (D := D) g v.1) +
      omega p u.2.2.val v.2.2.val :=
  actualProductCouplingTwoForm_zero_full F S.W S.slice_invariant omega ha homega g u v

example (g : G) (u v : X) : omega p (canonicalZeroFrame S hn g u) (canonicalZeroFrame S hn g v) =
    v.2.1.val (nativeLeftCoframe (D := D) g u.1) - u.2.1.val (nativeLeftCoframe (D := D) g v.1) +
      omega p u.2.2.val v.2.2.val :=
  canonicalZeroFrame_signed_pairing S hn ha g u v

-- Arbitrary n includes momentum/transverse AND W, not just orbit vectors.
example (g : G) (u : D) (n : N) :
    mfderiv IP 𝓘(ℝ,E) (rawSaturation C) (g,0) (u,n) =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
        (originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g u)+n.val) :=
  rawSaturation_zero_native_jet C g u n

example (g : G) (u : Y) : mfderiv IP 𝓘(ℝ,E) (actualSaturationMap T) (g,⟨0,T.normal_zero⟩) u =
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
      (originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g u.1)+u.2.val) :=
  actualSaturationMap_zero_native_jet C T g u

example (g : G) (u v : Y) : canonicalOldCouplingTwoForm S hn C T F (g,⟨0,T.normal_zero⟩) ![u,v] =
    omega (ψ.action g p)
      (mfderiv IP 𝓘(ℝ,E) (actualSaturationMap T) (g,⟨0,T.normal_zero⟩) u)
      (mfderiv IP 𝓘(ℝ,E) (actualSaturationMap T) (g,⟨0,T.normal_zero⟩) v) :=
  canonicalOldCoupling_zero_original omega S hn C T F ha homega g u v

example : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (originalTubeMap T) := originalTubeMap_smooth T

example (z : G×normalOpen T) (u : Y) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T z) (projectionDifferential T z u) =
      mfderiv IP 𝓘(ℝ,E) (actualSaturationMap T) z u :=
  originalTubeMap_native_projection T z u

-- These are unrestricted quotient tangent vectors of FULL original E.
example (g : G) (u v : E) :
    (canonicalAssociatedSymplecticForm S hn C T F omega rfl ha homega R).form
      (tubeProjection T (g,⟨0,T.normal_zero⟩)) ![u,v] =
        omega (ψ.action g p)
          (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T (g,⟨0,T.normal_zero⟩)) u)
          (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T (g,⟨0,T.normal_zero⟩)) v) :=
  canonicalAssociatedSymplecticForm_zero_original omega S hn C T F ha homega R g u v

example (eta : Form E M 2)
    (hEta : ∀ (g : G) (u v : E), eta (ψ.action g p) ![u,v] = omega (ψ.action g p) u v)
    (q : TubeQuotient T) (hq : q ∈ zeroOrbit T) :
    (canonicalAssociatedSymplecticForm S hn C T F omega rfl ha homega R).form q =
      Form.pullback (E := E) (F := E) (originalTubeMap T) eta q :=
  canonicalAssociatedSymplecticForm_zero_native_pullback omega S hn C T F ha homega R eta hEta q hq

-- Strict native original-form entry: matching and original bilinear field are OUTPUT, not assumptions.
example
    (ψ : SmoothAction D G E M) (p : M) (eta : SymplecticForm E M)
    (hPres : ∀ (g : G) (u v : E), eta.form (ψ.action g p)
      ![mfderiv IE IE (ψ.action g) p u,mfderiv IE IE (ψ.action g) p v] = eta.form p ![u,v])
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt IE 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), eta.form p ![mfderiv ID IE (fun g : G ↦ ψ.action g p) 1 a,v] =
      mfderiv IE 𝓘(ℝ,ℝ) (Hμ a) p v) :
    ∃ (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
      (C : ActualStabilizerTransverseChart ψ p
        (mfderiv ID IE (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
      (T : ActualTopologicalAssociatedTube ψ p C) (R : UniformOrbitProduct T),
      letI := tubeChartedSpace T
      letI := tube_isManifold T
      ∃ Ω : SymplecticForm E (TubeQuotient T),
        (Form.pullback (E := D×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W))
          (F := E) (annProductProjection S (originalFormBilinear_nondegenerate eta.form eta.isSymplectic.2.2 p) C T) Ω.form =
            fun z ↦ actualProductCouplingTwoForm S.W R.factorization (originalFormBilinear eta.form p)
              (annProductInclusion S (originalFormBilinear_nondegenerate eta.form eta.isSymplectic.2.2 p) C T z)) ∧
        ∀ (q : TubeQuotient T), q ∈ zeroOrbit T →
          Ω.form q = Form.pullback (E := E) (F := E) (originalTubeMap T) eta.form q :=
  exists_raw_native_whole_zero_orbit_comparison ψ p eta hPres Hμ hdμ hinv hHam
#print axioms CannasHarness.Chapter28ActualCouplingZeroTensor.tensorTwo_full_product_split
#print axioms CannasHarness.Chapter28ActualCouplingZeroTensor.actualProductMomentum_zero
#print axioms CannasHarness.Chapter28ActualCouplingZeroTensor.actualProductMomentum_slice_zero_derivative
#print axioms CannasHarness.Chapter28ActualCouplingZeroTensor.actualProductMomentum_zero_derivative
#print axioms CannasHarness.Chapter28ActualCouplingZeroTensor.actualProductCouplingTwoForm_zero_group
#print axioms CannasHarness.Chapter28ActualCouplingZeroTensor.actualProductCouplingTwoForm_zero_mixed
#print axioms CannasHarness.Chapter28ActualCouplingZeroTensor.actualProductCouplingTwoForm_zero_full
#print axioms CannasHarness.Chapter28ActualZeroSaturationJet.actualOrbit_native_left_coframe
#print axioms CannasHarness.Chapter28ActualZeroSaturationJet.rawSaturation_zero_native_jet
#print axioms CannasHarness.Chapter28ActualZeroSaturationJet.actualSaturationMap_zero_native_jet
#print axioms CannasHarness.Chapter28CanonicalSourceZeroComparison.canonicalZeroFrame_inverse_transport
#print axioms CannasHarness.Chapter28CanonicalSourceZeroComparison.annAmbientInverse_zero
#print axioms CannasHarness.Chapter28CanonicalSourceZeroComparison.canonicalOldCoupling_zero_pairing
#print axioms CannasHarness.Chapter28CanonicalSourceZeroComparison.canonicalOldCoupling_zero_original
#print axioms CannasHarness.Chapter28CanonicalZeroFrame.canonicalZeroFrame_apply
#print axioms CannasHarness.Chapter28CanonicalZeroFrame.canonicalZeroFrame_signed_pairing
#print axioms CannasHarness.Chapter28NativeProductZeroSection.nativeZeroGroup_jet
#print axioms CannasHarness.Chapter28NativeProductZeroSection.nativeGroup_exterior_zero
#print axioms CannasHarness.Chapter28NativeProductZeroSection.nativeProductLeftPotential_exterior_group_zero
#print axioms CannasHarness.Chapter28NativeTwoBilinear.tensorTwoBilinear_apply
#print axioms CannasHarness.Chapter28NativeTwoBilinear.tensorTwoBilinear_isAlt
#print axioms CannasHarness.Chapter28NativeTwoBilinear.originalFormBilinear_apply
#print axioms CannasHarness.Chapter28NativeTwoBilinear.originalFormBilinear_isAlt
#print axioms CannasHarness.Chapter28NativeTwoBilinear.originalFormBilinear_nondegenerate
#print axioms CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison.originalTubeMap_smooth
#print axioms CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison.originalTubeMap_projection
#print axioms CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison.originalTubeMap_native_projection
#print axioms CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison.originalTubeMap_zero
#print axioms CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison.canonicalAssociatedSymplecticForm_zero_original
#print axioms CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison.canonicalAssociatedSymplecticForm_zero_native_pullback
#print axioms CannasHarness.Chapter28RawWholeZeroOrbitComparison.exists_raw_native_whole_zero_orbit_comparison
#print axioms CannasHarness.Chapter28ActualZeroSaturationJet.rawSaturation
#print axioms CannasHarness.Chapter28CanonicalZeroFrame.originalOrbitTangent
#print axioms CannasHarness.Chapter28CanonicalZeroFrame.canonicalZeroFrame
#print axioms CannasHarness.Chapter28NativeTwoBilinear.continuousTwoBilinear
#print axioms CannasHarness.Chapter28NativeTwoBilinear.tensorTwoBilinear
#print axioms CannasHarness.Chapter28NativeTwoBilinear.originalFormBilinear
#print axioms CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison.originalTubeMap
#print axioms CannasHarness.Chapter28ActualCouplingZeroTensor.productCharts
#print axioms CannasHarness.Chapter28ActualZeroSaturationJet.ambientCharts
#print axioms CannasHarness.Chapter28ActualZeroSaturationJet.sourceCharts
#print axioms CannasHarness.Chapter28CanonicalSourceZeroComparison.sourceCharts
#print axioms CannasHarness.Chapter28NativeProductZeroSection.productCharts
#print axioms CannasHarness.Chapter28NativeProductZeroSection.productManifold
#print axioms CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison.quotientCharts
#print axioms CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison.sourceCharts
#print axioms CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison.actualQuotientCharts
#print axioms CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison.actualQuotientManifold
#print axioms CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison.actualSourceCharts
