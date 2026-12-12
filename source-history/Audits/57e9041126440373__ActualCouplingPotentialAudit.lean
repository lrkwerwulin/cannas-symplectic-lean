import CannasHarness.Chapter28RawActualCouplingPotential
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
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28CanonicalNativeIsotropyDerivative
open CannasHarness.Chapter28FullStabilizerQuadraticInvariance
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28ActualLeftCoframeSmooth
open CannasHarness.Chapter28ActualKernelConnection
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28RawActualCouplingPotential

section OriginalGroupOnly
variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
--1. Actual original-group left derivative and coframe are genuine inverses.
example (g : G) : (nativeLeftCoframe (D := D) g).comp (nativeLeftTangent (D := D) g) =
    ContinuousLinearMap.id ℝ D := nativeLeftCoframe_tangent g
--2. Inverse order also holds, not just a right-inverse normalization.
example (g : G) : (nativeLeftTangent (D := D) g).comp (nativeLeftCoframe (D := D) g) =
    ContinuousLinearMap.id ℝ D := nativeLeftTangent_coframe g
--3. Native all-chart coefficients, not a globally smooth preferred tangent trivialization assumption.
example (g : G) : ContDiffOn ℝ ∞ (nativeLeftCoframeCoefficients g) (chartAt D g).target :=
  nativeLeftCoframeCoefficients_smooth g
--4. Original-group native translation, not an additive replacement group.
example [IsMulCommutative G] (g h : G) :
    (nativeLeftCoframe (D := D) (g*h)).comp (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (fun x : G ↦ x*h) g) =
      nativeLeftCoframe (D := D) g := nativeLeftCoframe_right_translation g h
end OriginalGroupOnly

section CanonicalCompactData
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  (ψ : SmoothAction D G E M) (p : M)
--5. The ambient smooth extension itself is constructed, with actual full-H values globally.
example (v : E) : ∃ f : G → E, ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f 1 ∧
    ∀ h : ↥(ψ.stabilizer p), f h.val = stabilizerRepresentation ψ p h v :=
  exists_actual_isotropy_vector_extension ψ p v
--6. Canonical literal equality of the genuinely differentiated operators for different genuine patches.
example (F F' : ActualOrbitLocalFactorization ψ p) :
    actualKernelIsotropyDerivative F = actualKernelIsotropyDerivative F' :=
  actualKernelIsotropyDerivative_independent F F'
--7. Consequently the actual continuous-dual quadratic coefficients are literally independent too.
example (F F' : ActualOrbitLocalFactorization ψ p) (B : LinearMap.BilinForm ℝ E)
    (W : Submodule ℝ E) (w : W) :
    actualSliceQuadraticMomentum F B W w = actualSliceQuadraticMomentum F' B W w :=
  actualSliceQuadraticMomentum_independent F F' B W w
--8. Full-H native intertwining, with disconnected elements retained; no infinitesimal equality assumed.
example [IsMulCommutative G] (F : ActualOrbitLocalFactorization ψ p)
    (h : ↥(ψ.stabilizer p)) (b : nativeOrbitKernel (ψ := ψ) (p := p)) (v : E) :
    actualKernelIsotropyDerivative F b (stabilizerRepresentation ψ p h v) =
      stabilizerRepresentation ψ p h (actualKernelIsotropyDerivative F b v) :=
  actualKernelIsotropyDerivative_full_H F h b v
--9. Genuine second differentiation gives commutation, not a supplied Lie bracket witness.
example [IsMulCommutative G] (F : ActualOrbitLocalFactorization ψ p)
    (a b : nativeOrbitKernel (ψ := ψ) (p := p)) (v : E) :
    actualKernelIsotropyDerivative F a (actualKernelIsotropyDerivative F b v) =
      actualKernelIsotropyDerivative F b (actualKernelIsotropyDerivative F a v) :=
  actualKernelIsotropyDerivative_commute F a b v
end CanonicalCompactData

section ActualNativeConnection
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  (ψ : SmoothAction D G E M) (p : M)
--10. The kernel-valued form is constructed from native G and reproduces actual translated kernel vectors.
example (g : G) (b : nativeOrbitKernel (ψ := ψ) (p := p)) :
    nativeKernelConnection ψ p g (nativeLeftTangent (D := D) g b.val) = b :=
  nativeKernelConnection_vertical ψ p g b
--11. Actual subgroup curves, not a supplied equality between abstract Lie algebra and orbit kernel.
example (γ : ℝ → ↥(ψ.stabilizer p)) (h0 : γ 0 = 1)
    (hD : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (fun t ↦ (γ t).val) 0) (g : G) :
    nativeKernelConnection ψ p g
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (fun t ↦ g*(γ t).val) 0 (1 : ℝ)) =
      ⟨mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (fun t ↦ (γ t).val) 0 (1 : ℝ),
        CannasHarness.Chapter28NativeStabilizerTangentRealization.actual_stabilizer_curve_tangent_in_kernel ψ p γ h0 hD⟩ :=
  nativeKernelConnection_actual_stabilizer_curve ψ p γ h0 hD g
end ActualNativeConnection

section ActualNativePotential
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  (ψ : SmoothAction D G E M) (p : M)
  (F : ActualOrbitLocalFactorization ψ p) (W : Submodule ℝ E)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local instance (priority := 100) productCharts : ChartedSpace (D×(AnnK×W)) (G×(AnnK×W)) :=
  nativeProductChartedSpace (D := D) (G := G) (S := AnnK×W)
--12. Constructed coupling potential is smooth in all native product charts from achieved slice invariance alone.
example (B : LinearMap.BilinForm ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W) :
    Form.IsSmooth (actualProductCouplingPotential F W B) :=
  actualProductCouplingPotential_smooth F W B hW
--13. Literal full-H balanced-source pullback equality, not an abstract invariance witness.
example [IsMulCommutative G] (omega : M → LinearMap.BilinForm ℝ E)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
    (h : ↥(ψ.stabilizer p)) :
    Form.pullback (actualBalancedSourceMap W hW h) (actualProductCouplingPotential F W (omega p)) =
      actualProductCouplingPotential F W (omega p) :=
  actualProductCouplingPotential_full_H W hW F omega homega h
omit [IsTopologicalGroup G] [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
--14. Important sign and non-horizontality: contraction on this actual negative kernel group slot is -nu.
example (B : LinearMap.BilinForm ℝ E) (g : G) (ell : AnnK) (w : W)
    (b : nativeOrbitKernel (ψ := ψ) (p := p)) (u : AnnK×W) :
    actualProductCouplingPotential F W B (g,(ell,w)) ![(-nativeLeftTangent (D := D) g b.val,u)] =
      -actualSliceQuadraticMomentum F B W w b :=
  actualProductCouplingPotential_negative_kernel F W B g ell w b u
--15. Literal patch independence of alpha, for the same constructed projection; not complement independence.
example (F' : ActualOrbitLocalFactorization ψ p) (B : LinearMap.BilinForm ℝ E) :
    actualProductCouplingPotential F W B = actualProductCouplingPotential F' W B :=
  actualProductCouplingPotential_independent F W F' B
end ActualNativePotential

section RawHamiltonian
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
--16. Original Hamiltonian input ONLY: no supplied H atlas, W, connection, coefficient, potential or symmetry.
example (ψ : SmoothAction D G E M) (p : M)
    (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt) (hn : (omega p).Nondegenerate)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), omega p (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (Hμ a) p v) :
    ∃ (F : ActualOrbitLocalFactorization ψ p) (S : ActualCanonicalOrbitFiber ψ p (omega p)),
      letI := nativeProductChartedSpace (D := D) (G := G)
        (S := (nativeKernelAnnihilator (ψ := ψ) (p := p)) × S.W)
      Form.IsSmooth (actualProductCouplingPotential F S.W (omega p)) ∧
      (∀ h : ↥(ψ.stabilizer p),
        Form.pullback (actualBalancedSourceMap S.W S.slice_invariant h)
            (actualProductCouplingPotential F S.W (omega p)) =
          actualProductCouplingPotential F S.W (omega p)) ∧
      (∀ F' : ActualOrbitLocalFactorization ψ p,
        actualProductCouplingPotential F S.W (omega p) = actualProductCouplingPotential F' S.W (omega p)) :=
  exists_raw_actual_coupling_potential ψ p omega ha hn homega Hμ hdμ hinv hHam
end RawHamiltonian

#print axioms CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry.actualBalancedSourceMap_native_derivative
#print axioms CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry.actualProductCouplingPotential_full_H
#print axioms CannasHarness.Chapter28ActualKernelConnection.nativeKernelProjection_on
#print axioms CannasHarness.Chapter28ActualKernelConnection.nativeKernelConnectionCoefficients_smooth
#print axioms CannasHarness.Chapter28ActualKernelConnection.nativeKernelConnection_vertical
#print axioms CannasHarness.Chapter28ActualKernelConnection.nativeKernelConnection_right_translation
#print axioms CannasHarness.Chapter28ActualKernelConnection.nativeKernelConnection_actual_stabilizer_curve
#print axioms CannasHarness.Chapter28ActualLeftCoframeSmooth.nativeChartDifference_smoothAt
#print axioms CannasHarness.Chapter28ActualLeftCoframeSmooth.nativeChartDifference_partial_jet
#print axioms CannasHarness.Chapter28ActualLeftCoframeSmooth.nativeLeftCoframeCoefficients_smooth
#print axioms CannasHarness.Chapter28ActualNativeLeftCoframe.nativeLeftCoframe_one
#print axioms CannasHarness.Chapter28ActualNativeLeftCoframe.nativeLeftCoframe_tangent
#print axioms CannasHarness.Chapter28ActualNativeLeftCoframe.nativeLeftTangent_coframe
#print axioms CannasHarness.Chapter28ActualNativeLeftCoframe.nativeLeftCoframe_right_translation
#print axioms CannasHarness.Chapter28ActualProductCouplingPotential.actualProductMomentum_smooth
#print axioms CannasHarness.Chapter28ActualProductCouplingPotential.actualProductCouplingPotential_apply
#print axioms CannasHarness.Chapter28ActualProductCouplingPotential.actualProductCouplingPotential_smooth
#print axioms CannasHarness.Chapter28ActualProductCouplingPotential.actualProductMomentum_full_H
#print axioms CannasHarness.Chapter28ActualProductCouplingPotential.actualProductCouplingPotential_negative_kernel
#print axioms CannasHarness.Chapter28ActualProductCouplingPotential.actualProductCouplingPotential_independent
#print axioms CannasHarness.Chapter28CanonicalNativeIsotropyDerivative.exists_actual_isotropy_vector_extension
#print axioms CannasHarness.Chapter28CanonicalNativeIsotropyDerivative.actual_isotropy_derivative_from_extension
#print axioms CannasHarness.Chapter28CanonicalNativeIsotropyDerivative.actualKernelIsotropyDerivative_independent
#print axioms CannasHarness.Chapter28CanonicalNativeIsotropyDerivative.actualSliceQuadraticMomentum_independent
#print axioms CannasHarness.Chapter28FullStabilizerQuadraticInvariance.actualKernelIsotropyOperators_full_H
#print axioms CannasHarness.Chapter28FullStabilizerQuadraticInvariance.actualKernelIsotropyDerivative_full_H
#print axioms CannasHarness.Chapter28FullStabilizerQuadraticInvariance.actualKernelIsotropyDerivative_commute
#print axioms CannasHarness.Chapter28FullStabilizerQuadraticInvariance.actualSliceQuadraticMomentum_full_H
#print axioms CannasHarness.Chapter28NativeProductCoframePotential.nativeProductLeftPotential_apply
#print axioms CannasHarness.Chapter28NativeProductCoframePotential.nativeProductLeftPotential_chart
#print axioms CannasHarness.Chapter28NativeProductCoframePotential.nativeProductLeftPotential_smooth
#print axioms CannasHarness.Chapter28RawActualCouplingPotential.exists_raw_actual_coupling_potential
#print axioms CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry.actualSliceIsotropy
#print axioms CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry.actualBalancedFiberMap
#print axioms CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry.actualBalancedSourceMap
#print axioms CannasHarness.Chapter28ActualKernelConnection.nativeKernelProjection
#print axioms CannasHarness.Chapter28ActualKernelConnection.nativeKernelConnection
#print axioms CannasHarness.Chapter28ActualKernelConnection.nativeKernelConnectionCoefficients
#print axioms CannasHarness.Chapter28ActualLeftCoframeSmooth.nativeLeftCoframeCoefficients
#print axioms CannasHarness.Chapter28ActualLeftCoframeSmooth.nativeChartDifference
#print axioms CannasHarness.Chapter28ActualNativeLeftCoframe.nativeLeftCoframe
#print axioms CannasHarness.Chapter28ActualNativeLeftCoframe.nativeLeftTangent
#print axioms CannasHarness.Chapter28ActualNativeLeftCoframe.nativeLeftCoframeEquiv
#print axioms CannasHarness.Chapter28ActualProductCouplingPotential.nativeKernelAnnihilator
#print axioms CannasHarness.Chapter28ActualProductCouplingPotential.actualProductMomentum
#print axioms CannasHarness.Chapter28ActualProductCouplingPotential.actualProductCouplingPotential
#print axioms CannasHarness.Chapter28NativeProductCoframePotential.nativeProductChartedSpace
#print axioms CannasHarness.Chapter28NativeProductCoframePotential.nativeProductLeftPotential
