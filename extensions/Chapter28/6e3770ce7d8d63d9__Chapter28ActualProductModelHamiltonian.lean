import CannasHarness.Chapter28NativeGroupCurveIsotopy

/-! Actual original-group model generator, LINEAR+QUADRATIC momentum
and full source-neighborhood Hamiltonian equation. Both coefficient
and differential are derived; no Hamiltonian model witness is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualProductModelHamiltonian
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06NativeCartan
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28ActualKernelConnection
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28NativeParameterLiouville
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualCouplingLeftG
open CannasHarness.Chapter28NativeGlobalTangentCurve
open CannasHarness.Chapter28NativeGroupCurveIsotopy
open CannasHarness.Chapter28NativeInvariantPotentialHamiltonian
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (F : ActualOrbitLocalFactorization ψ p) (W : Submodule ℝ E) (B : LinearMap.BilinForm ℝ E)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "X" => D×Fiber
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IX" => 𝓘(ℝ,X)
local instance productCharts : ChartedSpace X (G×Fiber) := nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
local instance productManifold : IsManifold IX ∞ (G×Fiber) := by
  have h : IsManifold ((ID).prod 𝓘(ℝ,Fiber)) ∞ (G×Fiber) := inferInstance
  convert! h using 1
  exact modelWithCornersSelf_prod

/-- The TRUE infinitesimal LEFT original-G action at the product point. -/
def actualProductGenerator (a : D) (z : G×Fiber) : X :=
  (mfderiv ID ID (fun h : G ↦ h*z.1) 1 a,0)

/-- Actual concrete scalar component, with original positive convention. -/
def actualProductHamiltonian (a : D) (z : G×Fiber) : ℝ := actualProductMomentum F B W z.2 a

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- EXACT original linear+quadratic formula, not an abstract moment type. -/
theorem actualProductHamiltonian_formula (a : D) (g : G) (ell : AnnK) (w : W) :
    actualProductHamiltonian F W B a (g,(ell,w))=
      ell.val a+(1/2 : ℝ)*B
        (actualKernelIsotropyDerivative F (nativeKernelProjection ψ p a) w.val) w.val := rfl

omit [IsMulCommutative G] in
/-- Native C-infinity of the literal component on the actual G-product. -/
theorem actualProductHamiltonian_smooth
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W),
      CannasHarness.Chapter28ActualStabilizerHaarCoordinate.stabilizerRepresentation ψ p h w.val∈W)
    (a : D) : ContMDiff IX IR ∞ (actualProductHamiltonian F W B a) := by
  have hEval : ContDiff ℝ ∞ (fun s : Fiber ↦ actualProductMomentum F B W s a) :=
    (ContinuousLinearMap.apply ℝ ℝ a).contDiff.comp (actualProductMomentum_smooth F B W hW)
  have h : ContMDiff ((ID).prod 𝓘(ℝ,Fiber)) IR ∞ (actualProductHamiltonian F W B a) :=
    hEval.contMDiff.comp contMDiff_snd
  convert! h using 1
  exact modelWithCornersSelf_prod

/-- Full source-neighborhood native Hamiltonian equation, from the
actual invariant signed primitive and ACTUALLY constructed group curve.
No exponential, generator flow, Cartan equality or model differential
identity is an input. Sign: i_(a#)Omega=d(linear+quadratic)_a. -/
theorem actualProductHamiltonian_equation
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W),
      CannasHarness.Chapter28ActualStabilizerHaarCoordinate.stabilizerRepresentation ψ p h w.val∈W)
    (a : D) (z : G×Fiber) (v : X) :
    actualProductCouplingTwoForm W F B z ![actualProductGenerator W a z,v]=
      mfderiv IX IR (actualProductHamiltonian F W B a) z v := by
  obtain ⟨gamma,hg,h0,hJet⟩ := exists_native_global_tangent_curve (1 : G) a
  let rho := nativeProductCurveIsotopy (S := Fiber) gamma hg h0
  let beta := actualProductCouplingPrimitive W F B
  have hVelocity (x : G×Fiber) : velocity rho x=actualProductGenerator W a x :=
    nativeProductCurveIsotopy_velocity gamma hg h0 a hJet x
  have hInv (t : ℝ) : Form.pullback (E := X) (F := X) (rho.atTime t) beta=beta :=
    actualProductCouplingPrimitive_left_G F W B (gamma t)
  have hCon (x : G×Fiber) : beta x ![velocity rho x]= -actualProductHamiltonian F W B a x := by
    have hcf := nativeProductCurveIsotopy_coframe (S := Fiber) gamma hg h0 a hJet x
    have hParam : (velocity rho x).2=0 := congrArg Prod.snd (hVelocity x)
    change (1/2 : ℝ)*(CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice.nativeBilinContinuous B)
      (actualProductSliceProjection (ψ := ψ) (p := p) W x.2)
      (actualProductSliceProjection (ψ := ψ) (p := p) W (velocity rho x).2) -
      actualProductMomentum F B W x.2 (nativeLeftCoframe (D := D) x.1 (velocity rho x).1)=
        -actualProductMomentum F B W x.2 a
    rw [hParam,map_zero,map_zero,mul_zero,hcf,zero_sub]
  have h := native_invariant_potential_hamiltonian rho beta
    (actualProductCouplingPrimitive_smooth W F B hW) hInv (actualProductHamiltonian F W B a)
    ((actualProductHamiltonian_smooth F W B hW a).mdifferentiable (by simp)) hCon z v
  exact (congrArg (fun u : X ↦ actualProductCouplingTwoForm W F B z ![u,v]) (hVelocity z)).symm.trans h

end CannasHarness.Chapter28ActualProductModelHamiltonian
