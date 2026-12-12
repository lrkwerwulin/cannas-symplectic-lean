import CannasHarness.Chapter28ActualProductCouplingTwoForm

/-! Genuine native full-H symmetry of the constructed signed coupling
source form, including disconnected stabilizer elements. The proof
uses the actual balanced map and true exterior naturality. Basicness,
radical and quotient transport remain separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualCouplingTwoFormSymmetry
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28ActualProductCouplingTwoForm
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {p : M} (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "IS" => 𝓘(ℝ,Fiber)
local notation "X" => D×Fiber
local notation "IX" => 𝓘(ℝ,X)
local instance (priority := 100) productCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
local instance productManifold : IsManifold IX ∞ (G×Fiber) := by
  have h : IsManifold ((ID).prod IS) ∞ (G×Fiber) := inferInstance
  convert! h using 1
  exact modelWithCornersSelf_prod

/-- Actual balanced-source map is genuinely smooth on the unchanged
native product for every full-H element, without an H Lie atlas. -/
theorem actualBalancedSourceMap_smooth (h : ↥(ψ.stabilizer p)) :
    ContMDiff IX IX ∞ (actualBalancedSourceMap W hW h) := by
  have hG : ContMDiff ID ID ∞ (fun g : G ↦ g*h.val⁻¹) := contMDiff_id.mul contMDiff_const
  have hFD : ContDiff ℝ ∞ (actualBalancedFiberMap W hW h) := by
    convert! ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Fiber) (F := Fiber) (n := ∞)
      (actualBalancedFiberMap W hW h) using 1
  have hF : ContMDiff IS IS ∞ (actualBalancedFiberMap W hW h) := hFD.contMDiff
  have hMap := hG.prodMap hF
  convert! hMap using 1
  · exact modelWithCornersSelf_prod
  · exact modelWithCornersSelf_prod

/-- Actual original tensor preservation gives literal native full-H
pullback symmetry of kappa. No equivariance/primitive witness supplied. -/
theorem actualProductSliceLiouville_full_H [FiniteDimensional ℝ E]
    (omega : M → LinearMap.BilinForm ℝ E)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v)
    (h : ↥(ψ.stabilizer p)) :
    Form.pullback (actualBalancedSourceMap W hW h) (actualProductSliceLiouville (ψ := ψ) (p := p) W (omega p)) =
      actualProductSliceLiouville (ψ := ψ) (p := p) W (omega p) := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro vs
  change (1/2 : ℝ)*omega p (stabilizerRepresentation ψ p h z.2.2.val)
    (((mfderiv IX IX (actualBalancedSourceMap W hW h) z (vs 0)).2.2).val) =
      (1/2 : ℝ)*omega p z.2.2.val (vs 0).2.2.val
  have hd := congrArg (fun L : X →L[ℝ] X ↦ ((L (vs 0)).2.2).val)
    (actualBalancedSourceMap_native_derivative W hW h z)
  change ((mfderiv IX IX (actualBalancedSourceMap W hW h) z (vs 0)).2.2).val =
    stabilizerRepresentation ψ p h (vs 0).2.2.val at hd
  rw [hd]
  have hB := homega h.val z.2.2.val (vs 0).2.2.val
  rw [h.property] at hB
  exact congrArg (fun r : ℝ ↦ (1/2 : ℝ)*r) hB

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Literal native balanced-full-H symmetry of the actual primitive
kappa-alpha; includes all disconnected stabilizer components. -/
theorem actualProductCouplingPrimitive_full_H (F : ActualOrbitLocalFactorization ψ p)
    (omega : M → LinearMap.BilinForm ℝ E)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v)
    (h : ↥(ψ.stabilizer p)) :
    Form.pullback (actualBalancedSourceMap W hW h) (actualProductCouplingPrimitive W F (omega p)) =
      actualProductCouplingPrimitive W F (omega p) := by
  have hK := actualProductSliceLiouville_full_H (ψ := ψ) (p := p) W hW omega homega h
  have hA := actualProductCouplingPotential_full_H W hW F omega homega h
  funext z
  apply ContinuousAlternatingMap.ext
  intro vs
  change Form.pullback (actualBalancedSourceMap W hW h) (actualProductSliceLiouville (ψ := ψ) (p := p) W (omega p)) z vs -
    Form.pullback (actualBalancedSourceMap W hW h) (actualProductCouplingPotential F W (omega p)) z vs =
    actualProductSliceLiouville (ψ := ψ) (p := p) W (omega p) z vs - actualProductCouplingPotential F W (omega p) z vs
  rw [hK,hA]

/-- Genuine native full-H invariance of the actually constructed closed
source form, from true exterior naturality. This is not horizontality. -/
theorem actualProductCouplingTwoForm_full_H (F : ActualOrbitLocalFactorization ψ p)
    (omega : M → LinearMap.BilinForm ℝ E)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v)
    (h : ↥(ψ.stabilizer p)) :
    Form.pullback (actualBalancedSourceMap W hW h) (actualProductCouplingTwoForm W F (omega p)) =
      actualProductCouplingTwoForm W F (omega p) := by
  have hP := actualProductCouplingPrimitive_full_H W hW F omega homega h
  have hSmooth := actualProductCouplingPrimitive_smooth W F (omega p) hW
  funext z
  have hNat := exteriorDerivative_pullback_onOpen (E := X) (F := X) (M := G×Fiber) (N := G×Fiber) (actualBalancedSourceMap W hW h) isOpen_univ
    (actualBalancedSourceMap_smooth W hW h).contMDiffOn (actualProductCouplingPrimitive W F (omega p))
    hSmooth z (mem_univ z)
  rw [hP] at hNat
  exact hNat.symm

end CannasHarness.Chapter28ActualCouplingTwoFormSymmetry
