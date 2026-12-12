import CannasHarness.Chapter28RawActualSliceQuadraticMomentum
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerRetraction
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28NativeStabilizerTangentRealization
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28RawActualSliceQuadraticMomentum

section WeakNativeInput
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  (ψ : SmoothAction D G E M) (p : M)
--1. No compactness, Lie atlas or finite-dimensionality for the necessary native tangent condition.
example (γ : ℝ → ↥(ψ.stabilizer p)) (h0 : γ 0 = 1)
    (hD : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (fun t ↦ (γ t).val) 0) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (fun t ↦ (γ t).val) 0 (1 : ℝ) ∈
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).ker :=
  actual_stabilizer_curve_tangent_in_kernel ψ p γ h0 hD
end WeakNativeInput

section RawNativeKernel
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (p : M)
--2. Raw original action constructs a true curve in actual full H, with exact ambient derivative b.
example (b : D) (hb : b ∈ (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).ker) :
    ∃ γ : ℝ → ↥(ψ.stabilizer p), γ 0 = 1 ∧
      ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ (fun t ↦ (γ t).val) 0 ∧
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (fun t ↦ (γ t).val) 0 (1 : ℝ) = b :=
  exists_raw_actual_stabilizer_kernel_curves (ψ := ψ) (p := p) b hb
--3. Exact equivalence, not only a constructed inclusion of an abstract tangent space.
example (b : D) :
    b ∈ (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).ker ↔
    ∃ γ : ℝ → ↥(ψ.stabilizer p), γ 0 = 1 ∧
      ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ (fun t ↦ (γ t).val) 0 ∧
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (fun t ↦ (γ t).val) 0 (1 : ℝ) = b :=
  native_orbit_kernel_iff_actual_smooth_stabilizer_curve ψ p b
--4. Joint local patch from raw input, with true native inclusion derivative, no supplied local H chart.
example : let K : Submodule ℝ D := (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1 : D →L[ℝ] E).ker
    ∃ (U : Set K) (a : K → ↥(ψ.stabilizer p)), IsOpen U ∧ (0 : K) ∈ U ∧ a 0 = 1 ∧
      ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,D) ∞ (fun v ↦ (a v).val) U ∧
      mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D) (fun v ↦ (a v).val) 0 = K.subtypeL :=
  exists_raw_actual_stabilizer_kernel_patch ψ p

variable (F : ActualOrbitLocalFactorization ψ p)
--5. The readout has exactly the LITERAL orbit kernel.
example : (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,F.parameter) F.readout 1).ker =
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).ker := actualReadout_kernel F
--6. Actual stabilizer correction retracts nearby subgroup members.
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
example (g : G) (hg : g ∈ F.domain) (hfix : ψ.action g p = p) :
    actualStabilizerCorrector F g = g := actualStabilizerCorrector_retracts F g hg hfix
end RawNativeKernel

section ActualCompactSlice
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  (ψ : SmoothAction D G E M) (p : M) (F : ActualOrbitLocalFactorization ψ p)
--7. Joint operator-norm C∞ of the actual representation, not merely continuous pointwise maps.
example : ContDiffOn ℝ ∞ (actualKernelIsotropyOperators F) (actualKernelPatchWindow F) :=
  actualKernelIsotropyOperators_smoothOn F
--8. Literal actual subgroup curve differentiates to the announced true operator.
example (b : nativeOrbitKernel (ψ := ψ) (p := p)) :
    fderiv ℝ (fun t : ℝ ↦ (stabilizerRepresentation ψ p (actualKernelStabilizerCurve F b t)).toContinuousLinearMap)
      0 (1 : ℝ) = actualKernelIsotropyDerivative F b := actualKernelIsotropyDerivative_actual_curve F b
--9. The full original tensor preservation, not infinitesimal preservation, is the input.
example (omega : M → LinearMap.BilinForm ℝ E)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
    (b : nativeOrbitKernel (ψ := ψ) (p := p)) (u v : E) :
    omega p (actualKernelIsotropyDerivative F b u) v + omega p u (actualKernelIsotropyDerivative F b v) = 0 :=
  actualKernelIsotropyDerivative_symplectic F omega homega b u v
--10. The actual chosen invariant slice is preserved by the native derivative.
example (W : Submodule ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
    (b : nativeOrbitKernel (ψ := ψ) (p := p)) (w : W) : actualKernelIsotropyDerivative F b w.val ∈ W :=
  actualKernelIsotropyDerivative_preserves_slice F W hW b w
--11. Positive i_Xω=dH sign, full actual native Fréchet derivative on the actual slice.
example (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
    (W : Submodule ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
    (b : nativeOrbitKernel (ψ := ψ) (p := p)) (w v : W) :
    mfderiv 𝓘(ℝ,W) 𝓘(ℝ,ℝ) (fun x : W ↦ actualSliceQuadraticMomentum F (omega p) W x b) w v =
      omega p (actualKernelIsotropyDerivative F b w.val) v.val :=
  actualSliceQuadraticMomentum_native_hamiltonian F omega ha homega W hW b w v
end ActualCompactSlice

section RawHamiltonian
variable {D₀ E₀ G₀ : Type}
  [NormedAddCommGroup D₀] [NormedSpace ℝ D₀] [FiniteDimensional ℝ D₀]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [Group G₀] [TopologicalSpace G₀] [ChartedSpace D₀ G₀]
  [LieGroup 𝓘(ℝ,D₀) ∞ G₀] [IsTopologicalGroup G₀] [CompactSpace G₀] [IsMulCommutative G₀]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E₀ M₀] [IsManifold 𝓘(ℝ,E₀) ∞ M₀] [T2Space M₀]
--12. Completely raw original Hamiltonian input; W, full-H invariance, actual R and actual A are constructed.
example (ψ : SmoothAction D₀ G₀ E₀ M₀) (p : M₀)
    (omega : M₀ → LinearMap.BilinForm ℝ E₀) (ha : (omega p).IsAlt) (hn : (omega p).Nondegenerate)
    (homega : ∀ (g : G₀) (u v : E₀), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,E₀) 𝓘(ℝ,E₀) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E₀) 𝓘(ℝ,E₀) (ψ.action g) p v) = omega p u v)
    (Hμ : D₀ → M₀ → ℝ) (hdμ : ∀ a, MDifferentiableAt 𝓘(ℝ,E₀) 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G₀), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D₀) (v : E₀), omega p (mfderiv 𝓘(ℝ,D₀) 𝓘(ℝ,E₀) (fun g : G₀ ↦ ψ.action g p) 1 a) v =
      mfderiv 𝓘(ℝ,E₀) 𝓘(ℝ,ℝ) (Hμ a) p v) :
    ∃ (R : ActualOrbitLocalFactorization ψ p) (S : ActualCanonicalOrbitFiber ψ p (omega p)),
      (∀ b : nativeOrbitKernel (ψ := ψ) (p := p),
        actualKernelStabilizerCurve R b 0 = 1 ∧
        ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D₀) ∞ (fun t ↦ (actualKernelStabilizerCurve R b t).val) 0 ∧
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D₀) (fun t ↦ (actualKernelStabilizerCurve R b t).val) 0 (1 : ℝ) = b.val) ∧
      (∀ (b : nativeOrbitKernel (ψ := ψ) (p := p)) (w v : S.W),
        mfderiv 𝓘(ℝ,S.W) 𝓘(ℝ,ℝ) (fun x : S.W ↦ actualSliceQuadraticMomentum R (omega p) S.W x b) w v =
          omega p (actualKernelIsotropyDerivative R b w.val) v.val) ∧
      (∀ b : nativeOrbitKernel (ψ := ψ) (p := p),
        ContDiff ℝ ∞ (fun w : S.W ↦ actualSliceQuadraticMomentum R (omega p) S.W w b)) ∧
      actualSliceQuadraticMomentum R (omega p) S.W 0 = 0 :=
  exists_raw_actual_kernel_slice_quadratic_momentum ψ p omega ha hn homega Hμ hdμ hinv hHam
end RawHamiltonian

#print axioms CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice.nativeBilinContinuous_apply
#print axioms CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice.derivative_preserving_family_symplectic
#print axioms CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice.actualKernelIsotropyDerivative_symplectic
#print axioms CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice.actualKernelIsotropyDerivative_preserves_slice
#print axioms CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice.actualInfinitesimalSlice_actual
#print axioms CannasHarness.Chapter28ActualIsotropyKernelDerivative.actual_isotropy_family_smoothOn
#print axioms CannasHarness.Chapter28ActualIsotropyKernelDerivative.actualKernelIsotropyOperators_smoothOn
#print axioms CannasHarness.Chapter28ActualIsotropyKernelDerivative.actualKernelIsotropyOperators_smoothAt
#print axioms CannasHarness.Chapter28ActualIsotropyKernelDerivative.actualKernelIsotropyOperators_zero
#print axioms CannasHarness.Chapter28ActualIsotropyKernelDerivative.actualKernelIsotropyDerivative_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualIsotropyKernelDerivative.actualKernelIsotropyDerivative_apply_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualIsotropyKernelDerivative.actualKernelIsotropyDerivative_actual_curve
#print axioms CannasHarness.Chapter28ActualOrbitReadoutKernel.actualReadout_smoothAt
#print axioms CannasHarness.Chapter28ActualOrbitReadoutKernel.actualSection_smoothAt
#print axioms CannasHarness.Chapter28ActualOrbitReadoutKernel.actualReadout_kernel
#print axioms CannasHarness.Chapter28ActualSliceQuadraticMomentum.positiveQuadraticMomentum_smooth
#print axioms CannasHarness.Chapter28ActualSliceQuadraticMomentum.positiveQuadraticMomentum_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualSliceQuadraticMomentum.actualSliceQuadraticMomentum_actual
#print axioms CannasHarness.Chapter28ActualSliceQuadraticMomentum.actualSliceQuadraticMomentum_native_hamiltonian
#print axioms CannasHarness.Chapter28ActualSliceQuadraticMomentum.actualSliceQuadraticMomentum_smooth
#print axioms CannasHarness.Chapter28ActualSliceQuadraticMomentum.actualSliceQuadraticMomentum_zero
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.actualKernelPatchWindow_open
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.actualKernelPatchWindow_zero
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.actualKernelStabilizerPatch_formula
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.actualKernelStabilizerPatch_zero
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.actualKernelStabilizerPatch_smoothOn
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.actualKernelStabilizerPatch_smoothAt
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.actualKernelStabilizerPatch_native_jet
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.actualKernelStabilizerCurve_zero
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.actualKernelStabilizerCurve_fixes
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.actualKernelStabilizerCurve_smoothAt
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.actualKernelStabilizerCurve_native_jet
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.exists_raw_actual_stabilizer_kernel_curves
#print axioms CannasHarness.Chapter28ActualStabilizerRetraction.actual_group_mul_unit_jet
#print axioms CannasHarness.Chapter28ActualStabilizerRetraction.actualStabilizerCorrector_one
#print axioms CannasHarness.Chapter28ActualStabilizerRetraction.actualStabilizerCorrector_smoothOn
#print axioms CannasHarness.Chapter28ActualStabilizerRetraction.actualStabilizerCorrector_fixes
#print axioms CannasHarness.Chapter28ActualStabilizerRetraction.actualStabilizerCorrector_retracts
#print axioms CannasHarness.Chapter28ActualStabilizerRetraction.actualStabilizerCorrector_kernel_jet
#print axioms CannasHarness.Chapter28NativeStabilizerTangentRealization.actual_stabilizer_curve_tangent_in_kernel
#print axioms CannasHarness.Chapter28NativeStabilizerTangentRealization.native_orbit_kernel_iff_actual_smooth_stabilizer_curve
#print axioms CannasHarness.Chapter28NativeStabilizerTangentRealization.exists_raw_actual_stabilizer_kernel_patch
#print axioms CannasHarness.Chapter28RawActualSliceQuadraticMomentum.exists_raw_actual_kernel_slice_quadratic_momentum
#print axioms CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice.nativeBilinContinuous
#print axioms CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice.actualInfinitesimalSlice
#print axioms CannasHarness.Chapter28ActualIsotropyKernelDerivative.actualKernelIsotropyOperators
#print axioms CannasHarness.Chapter28ActualIsotropyKernelDerivative.actualKernelIsotropyDerivative
#print axioms CannasHarness.Chapter28ActualOrbitReadoutKernel.nativeOrbitKernel
#print axioms CannasHarness.Chapter28ActualSliceQuadraticMomentum.positiveQuadraticMomentum
#print axioms CannasHarness.Chapter28ActualSliceQuadraticMomentum.actualSliceQuadraticMomentum
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.actualKernelStabilizerPatch
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.actualKernelPatchWindow
#print axioms CannasHarness.Chapter28ActualStabilizerKernelCurves.actualKernelStabilizerCurve
#print axioms CannasHarness.Chapter28ActualStabilizerRetraction.actualStabilizerCorrector
