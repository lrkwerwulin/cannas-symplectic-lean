import CannasHarness.Chapter28RawActualCouplingRadical
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualBalancedKernelTangent
open CannasHarness.Chapter28ProductExteriorParameterSlots
open CannasHarness.Chapter28ActualCouplingParameterSlots
open CannasHarness.Chapter28ActualBalancedKernelRange
open CannasHarness.Chapter28ActualCouplingRadical
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28RawActualCouplingRadical

section NativeOriginalProduct
variable {D S G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local instance (priority := 100) originalProductCharts : ChartedSpace (D×S) (G×S) :=
  nativeProductChartedSpace (D := D) (G := G) (S := S)
--1. The actual normed exterior two-slot rule has both literal signs.
example (A : D×S → (D×S) [⋀^Fin 1]→L[ℝ] ℝ) (y u v : D×S)
    (hA : DifferentiableAt ℝ A y) :
    extDeriv (𝕜 := ℝ) A y ![u,v] = fderiv ℝ (fun x ↦ A x ![v]) y u -
      fderiv ℝ (fun x ↦ A x ![u]) y v := extDeriv_one_apply hA u v
--2. Original native G, no finite-dimensionality/commutativity or supplied coordinate map.
example (m : S → D →L[ℝ] ℝ) (hm : ContDiff ℝ ∞ m) (z : G×S) (u : D×S) (eta : S) :
    (nativeProductLeftPotential m).exteriorDerivative z ![u,(0,eta)] =
      -fderiv ℝ m z.2 eta (nativeLeftCoframe (D := D) z.1 u.1) :=
  nativeProductLeftPotential_exterior_parameter m hm z u eta
end NativeOriginalProduct

section NativeOriginalModels
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  (ψ : SmoothAction D G E M) (p : M) (F : ActualOrbitLocalFactorization ψ p)
  (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "X" => D×Fiber
local instance (priority := 100) originalModelCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
include hW in
--3. Actual polynomial momentum coefficient, not an assumed matching derivative.
example (B : LinearMap.BilinForm ℝ E) (s : Fiber) (zeta : AnnK) :
    fderiv ℝ (actualProductMomentum F B W) s (zeta,0) = zeta.val :=
  actualProductMomentum_covector_derivative F W hW B s zeta
include hW in
--4. Exact native coupling sign, all product points and ambient u.
example (B : LinearMap.BilinForm ℝ E) (ha : B.IsAlt) (z : G×Fiber) (u : X) (zeta : AnnK) :
    actualProductCouplingTwoForm W F B z ![u,(0,(zeta,0))] =
      zeta.val (nativeLeftCoframe (D := D) z.1 u.1) :=
  actualProductCouplingTwoForm_covector F W hW B ha z u zeta
include hW in
--5. Literal original W restriction with no half factor or additional term.
example (B : LinearMap.BilinForm ℝ E) (ha : B.IsAlt) (z : G×Fiber) (a b : Fiber) :
    actualProductCouplingTwoForm W F B z ![(0,a),(0,b)] = B a.2.val b.2.val :=
  actualProductCouplingTwoForm_parameters F W hW B ha z a b
omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G]
  [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
--6. Continuous-dual ann of the LITERAL native K, not a replacement dual space.
example (d : D) : (∀ ell : AnnK, ell.val d = 0) ↔ d ∈ K :=
  nativeKernelAnnihilator_separates (ψ := ψ) (p := p) d
--7. Constructed map of genuine balanced K-curve tangents is injective and has native dim K.
example (z : G×Fiber) : Function.Injective (actualBalancedKernelLinear F W hW z) ∧
    Module.finrank ℝ (actualBalancedKernelLinear F W hW z).range = Module.finrank ℝ K :=
  ⟨actualBalancedKernelLinear_injective F W hW z,actualBalancedKernelLinear_range_finrank F W hW z⟩
variable [IsMulCommutative G]
--8. No supplied normal form, radical equation, smooth H atlas or quotient map.
example (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
    (hn : ((omega p).restrict W).Nondegenerate) (z : G×Fiber) (u : X) :
    (∀ v : X, actualProductCouplingTwoForm W F (omega p) z ![u,v] = 0) ↔
      ∃ b : K, u = actualBalancedKernelTangent F W hW b z :=
  actualProductCouplingTwoForm_radical F W hW omega ha homega hn z u
--9. Same actual radical is the range of its constructed injective continuous-linear map.
example (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
    (hn : ((omega p).restrict W).Nondegenerate) (z : G×Fiber) (u : X) :
    (∀ v : X, actualProductCouplingTwoForm W F (omega p) z ![u,v] = 0) ↔
      u ∈ (actualBalancedKernelLinear F W hW z).range :=
  actualProductCouplingTwoForm_radical_range F W hW omega ha homega hn z u
end NativeOriginalModels

section RawOriginalGeometry
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

--10. STRICT RAW original Hamiltonian geometry only; F/W/radical equality/injectivity/rank are outputs.
example
    (ψ : SmoothAction D G E M) (p : M)
    (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt) (hn : (omega p).Nondegenerate)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v)
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt IE 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), omega p (mfderiv ID IE (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv IE 𝓘(ℝ,ℝ) (Hμ a) p v) :
    ∃ (F : ActualOrbitLocalFactorization ψ p) (S : ActualCanonicalOrbitFiber ψ p (omega p)),
      letI := nativeProductChartedSpace (D := D) (G := G)
        (S := (nativeKernelAnnihilator (ψ := ψ) (p := p)) × S.W)
      ∀ z : G×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W),
        Function.Injective (actualBalancedKernelLinear F S.W S.slice_invariant z) ∧
        Module.finrank ℝ (actualBalancedKernelLinear F S.W S.slice_invariant z).range =
          Module.finrank ℝ (nativeOrbitKernel (ψ := ψ) (p := p)) ∧
        (∀ u : D×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W),
          (∀ v, actualProductCouplingTwoForm S.W F (omega p) z ![u,v] = 0) ↔
            u ∈ (actualBalancedKernelLinear F S.W S.slice_invariant z).range) :=
  exists_raw_actual_coupling_exact_radical ψ p omega ha hn homega Hμ hdμ hinv hHam

end RawOriginalGeometry

#print axioms CannasHarness.Chapter28ActualBalancedKernelRange.actualBalancedKernelLinear
#print axioms CannasHarness.Chapter28ActualBalancedKernelRange.actualBalancedKernelLinear_apply
#print axioms CannasHarness.Chapter28ActualBalancedKernelRange.actualBalancedKernelLinear_injective
#print axioms CannasHarness.Chapter28ActualBalancedKernelRange.actualBalancedKernelLinear_range_finrank
#print axioms CannasHarness.Chapter28ActualBalancedKernelRange.nativeKernelAnnihilator_separates
#print axioms CannasHarness.Chapter28ActualCouplingParameterSlots.actualProductCouplingPotential_exterior_covector
#print axioms CannasHarness.Chapter28ActualCouplingParameterSlots.actualProductCouplingPotential_exterior_parameters
#print axioms CannasHarness.Chapter28ActualCouplingParameterSlots.actualProductCouplingTwoForm_covector
#print axioms CannasHarness.Chapter28ActualCouplingParameterSlots.actualProductCouplingTwoForm_parameters
#print axioms CannasHarness.Chapter28ActualCouplingParameterSlots.actualProductMomentum_covector_derivative
#print axioms CannasHarness.Chapter28ActualCouplingParameterSlots.productCharts
#print axioms CannasHarness.Chapter28ActualCouplingParameterSlots.productManifold
#print axioms CannasHarness.Chapter28ActualCouplingRadical.actualProductCouplingTwoForm_radical
#print axioms CannasHarness.Chapter28ActualCouplingRadical.actualProductCouplingTwoForm_radical_range
#print axioms CannasHarness.Chapter28ActualCouplingRadical.productCharts
#print axioms CannasHarness.Chapter28ProductExteriorParameterSlots.coefficient_parameter_derivative
#print axioms CannasHarness.Chapter28ProductExteriorParameterSlots.extDeriv_one_apply
#print axioms CannasHarness.Chapter28ProductExteriorParameterSlots.nativeProductLeftPotential_exterior_chart_parameter
#print axioms CannasHarness.Chapter28ProductExteriorParameterSlots.nativeProductLeftPotential_exterior_parameter
#print axioms CannasHarness.Chapter28ProductExteriorParameterSlots.productCharts
#print axioms CannasHarness.Chapter28ProductExteriorParameterSlots.productManifold
#print axioms CannasHarness.Chapter28RawActualCouplingRadical.exists_raw_actual_coupling_exact_radical
