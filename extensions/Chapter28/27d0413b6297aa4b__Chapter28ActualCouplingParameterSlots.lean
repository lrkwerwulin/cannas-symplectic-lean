import CannasHarness.Chapter28ProductExteriorParameterSlots
import CannasHarness.Chapter28RawActualBalancedBasicCoupling

/-! Exact mixed momentum and pure-parameter slots of the ACTUAL
closed product coupling. Original G, native K, literal ann K and W
are unchanged; no model form or radical identity is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualCouplingParameterSlots
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ProductExteriorParameterSlots
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (F : ActualOrbitLocalFactorization ψ p) (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "X" => D×Fiber
local notation "IX" => 𝓘(ℝ,X)
local instance (priority := 100) productCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
local instance productManifold : IsManifold IX ∞ (G×Fiber) := by
  have h : IsManifold ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber)) ∞ (G×Fiber) := inferInstance
  convert! h using 1
  exact modelWithCornersSelf_prod

include hW

/-- The actual coefficient's native parameter derivative in the
literal covector direction is exactly that covector. -/
theorem actualProductMomentum_covector_derivative (B : LinearMap.BilinForm ℝ E)
    (s : Fiber) (zeta : AnnK) :
    fderiv ℝ (actualProductMomentum F B W) s (zeta,0) = zeta.val := by
  have hm := actualProductMomentum_smooth F B W hW
  have hComp := ((hm.differentiable (by simp)).differentiableAt).hasFDerivAt.comp s.1
    (hasFDerivAt_prodMk_left s.1 s.2)
  have hAff : HasFDerivAt (fun ell : AnnK ↦ actualProductMomentum F B W (ell,s.2))
      ((AnnK).subtypeL) s.1 := by
    change HasFDerivAt (fun ell : AnnK ↦ ell.val +
      (CannasHarness.Chapter28ActualSliceQuadraticMomentum.actualSliceQuadraticMomentum F B W s.2).comp
        (CannasHarness.Chapter28ActualKernelConnection.nativeKernelProjection ψ p)) (AnnK).subtypeL s.1
    have hSub : HasFDerivAt (fun ell : AnnK ↦ ell.val) (AnnK).subtypeL s.1 := by
      have h := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := AnnK) (F := D →L[ℝ] ℝ) (x := s.1)
        (AnnK).subtypeL
      exact h
    have hAdd := HasFDerivAt.add_const (𝕜 := ℝ) (E := AnnK) (F := D →L[ℝ] ℝ)
      ((CannasHarness.Chapter28ActualSliceQuadraticMomentum.actualSliceQuadraticMomentum F B W s.2).comp
        (CannasHarness.Chapter28ActualKernelConnection.nativeKernelProjection ψ p)) hSub
    exact hAdd
  have hJ : (fderiv ℝ (actualProductMomentum F B W) s).comp
      (ContinuousLinearMap.inl ℝ AnnK W) = (AnnK).subtypeL := by
    exact hComp.fderiv.symm.trans hAff.fderiv
  exact congrArg (fun L : AnnK →L[ℝ] (D →L[ℝ] ℝ) ↦ L zeta) hJ

/-- Exact native exterior slot of alpha along an actual covector
variation; no mixed-term or symplectic-model matching is assumed. -/
theorem actualProductCouplingPotential_exterior_covector (B : LinearMap.BilinForm ℝ E)
    (z : G×Fiber) (u : X) (zeta : AnnK) :
    (actualProductCouplingPotential F W B).exteriorDerivative z ![u,(0,(zeta,0))] =
      -zeta.val (nativeLeftCoframe (D := D) z.1 u.1) := by
  have h := nativeProductLeftPotential_exterior_parameter (G := G) (actualProductMomentum F B W)
    (actualProductMomentum_smooth F B W hW) z u (zeta,0)
  rw [actualProductMomentum_covector_derivative F W hW B z.2 zeta] at h
  exact h

/-- Actual exterior alpha vanishes on two pure parameter slots, even
though alpha itself has nontrivial group/slice dependence. -/
theorem actualProductCouplingPotential_exterior_parameters (B : LinearMap.BilinForm ℝ E)
    (z : G×Fiber) (a b : Fiber) :
    (actualProductCouplingPotential F W B).exteriorDerivative z ![(0,a),(0,b)] = 0 := by
  have h := nativeProductLeftPotential_exterior_parameter (G := G) (actualProductMomentum F B W)
    (actualProductMomentum_smooth F B W hW) z (0,a) b
  have hZ : (nativeProductLeftPotential (actualProductMomentum F B W)).exteriorDerivative z ![(0,a),(0,b)] = 0 := by
    simpa only [map_zero,neg_zero] using h
  exact hZ

/-- Actual coupling mixed slot with the Hamiltonian convention fixed:
Omega(u,(0,zeta,0))=+zeta(theta_g u_G). -/
theorem actualProductCouplingTwoForm_covector (B : LinearMap.BilinForm ℝ E) (ha : B.IsAlt)
    (z : G×Fiber) (u : X) (zeta : AnnK) :
    actualProductCouplingTwoForm W F B z ![u,(0,(zeta,0))] =
      zeta.val (nativeLeftCoframe (D := D) z.1 u.1) := by
  have h := actualProductCouplingTwoForm_formula W F B hW
  have hV := congrArg (fun A : Form X (G×Fiber) 2 ↦ A z ![u,(0,(zeta,0))]) h
  change actualProductCouplingTwoForm W F B z ![u,(0,(zeta,0))] =
    actualProductSliceTwoForm (ψ := ψ) (p := p) W B z ![u,(0,(zeta,0))] -
      (actualProductCouplingPotential F W B).exteriorDerivative z ![u,(0,(zeta,0))] at hV
  rw [actualProductSliceTwoForm_apply W B ha,
    actualProductCouplingPotential_exterior_covector F W hW B] at hV
  simpa using hV

/-- True restriction of the constructed coupling to any two pure
parameter directions: precisely the original tensor on W, no factor. -/
theorem actualProductCouplingTwoForm_parameters (B : LinearMap.BilinForm ℝ E) (ha : B.IsAlt)
    (z : G×Fiber) (a b : Fiber) :
    actualProductCouplingTwoForm W F B z ![(0,a),(0,b)] = B a.2.val b.2.val := by
  have h := actualProductCouplingTwoForm_formula W F B hW
  have hV := congrArg (fun A : Form X (G×Fiber) 2 ↦ A z ![(0,a),(0,b)]) h
  change actualProductCouplingTwoForm W F B z ![(0,a),(0,b)] =
    actualProductSliceTwoForm (ψ := ψ) (p := p) W B z ![(0,a),(0,b)] -
      (actualProductCouplingPotential F W B).exteriorDerivative z ![(0,a),(0,b)] at hV
  rw [actualProductSliceTwoForm_apply W B ha,
    actualProductCouplingPotential_exterior_parameters F W hW B] at hV
  simpa using hV

end CannasHarness.Chapter28ActualCouplingParameterSlots
