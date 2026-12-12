import CannasHarness.Chapter28ActualProductCouplingPotential

/-! Literal native balanced-source pullback invariance of the ACTUAL
constructed minimal-coupling potential on original G × (ann K × W).
This is full-H symmetry, NOT horizontality of alpha and NOT already a
basic symplectic two-form. The sign contraction remains -nu. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M}
local notation "Λ" => nativeKernelAnnihilator (ψ := ψ) (p := p)
variable (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
local notation "Fiber" => Λ×W
local notation "X" => D×Fiber
local notation "IX" => 𝓘(ℝ,X)
local notation "IS" => 𝓘(ℝ,Fiber)
local instance (priority := 100) productCharts : ChartedSpace (D×(Λ×W)) (G×(Λ×W)) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Λ×W)

/-- ACTUAL native isotropy operator restricted to the achieved invariant
slice; no independent abstract linear action is supplied. -/
def actualSliceIsotropy (h : ↥(ψ.stabilizer p)) : W →L[ℝ] W :=
  { toLinearMap := (stabilizerRepresentation ψ p h).toLinearMap.restrict
      (fun w hw ↦ hW h ⟨w,hw⟩)
    cont := by
      exact (stabilizerRepresentation ψ p h).continuous.comp W.subtypeL.continuous |>.subtype_mk _ }

/-- Literal momentum/slice factor of the actual balanced action. -/
def actualBalancedFiberMap (h : ↥(ψ.stabilizer p)) : Fiber →L[ℝ] Fiber :=
  (ContinuousLinearMap.id ℝ Λ).prodMap (actualSliceIsotropy W hW h)

/-- Original balanced source map (g,ell,w) ↦ (g h^(-1),ell,rho(h)w)
using the actual full stabilizer and unchanged original group. -/
def actualBalancedSourceMap (h : ↥(ψ.stabilizer p)) (z : G×Fiber) : G×Fiber :=
  (z.1*h.val⁻¹,actualBalancedFiberMap W hW h z.2)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsTopologicalGroup G]
  [CompactSpace G] [IsMulCommutative G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- The exact native derivative of this actual source action; no
subgroup differentiability or source derivative matching is assumed. -/
theorem actualBalancedSourceMap_native_derivative (h : ↥(ψ.stabilizer p)) (z : G×Fiber) :
    (mfderiv IX IX (actualBalancedSourceMap W hW h) z : X →L[ℝ] X) =
      (mfderiv ID ID (fun g : G ↦ g*h.val⁻¹) z.1).prodMap (actualBalancedFiberMap W hW h) := by
  have hG : MDifferentiableAt ID ID (fun g : G ↦ g*h.val⁻¹) z.1 :=
    (contMDiff_id.mul contMDiff_const : ContMDiff ID ID ∞ (fun g : G ↦ g*h.val⁻¹)).mdifferentiableAt (by simp)
  have hSD : DifferentiableAt ℝ (actualBalancedFiberMap W hW h) z.2 := by
    convert! ContinuousLinearMap.differentiableAt (𝕜 := ℝ) (E := Fiber) (F := Fiber)
      (actualBalancedFiberMap W hW h) (x := z.2) using 1
  have hS : MDifferentiableAt IS IS (actualBalancedFiberMap W hW h) z.2 := hSD.mdifferentiableAt
  have hD := mfderiv_prodMap hG hS
  change (mfderiv IX IX (actualBalancedSourceMap W hW h) z : X →L[ℝ] X) =
    (mfderiv ID ID (fun g : G ↦ g*h.val⁻¹) z.1).prodMap
      (mfderiv IS IS (actualBalancedFiberMap W hW h) z.2) at hD
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at hD
  exact hD

/-- LITERAL native pullback invariance of the actually constructed
one-form under each element of full actual H, including disconnected
components. This is symmetry of alpha, not the false claim alpha is
horizontal or that an associated symplectic form already exists. -/
theorem actualProductCouplingPotential_full_H
    (F : ActualOrbitLocalFactorization ψ p)
    (omega : M → LinearMap.BilinForm ℝ E)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v)
    (h : ↥(ψ.stabilizer p)) :
    Form.pullback (actualBalancedSourceMap W hW h) (actualProductCouplingPotential F W (omega p)) =
      actualProductCouplingPotential F W (omega p) := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro vs
  change actualProductMomentum F (omega p) W (actualBalancedFiberMap W hW h z.2)
    (nativeLeftCoframe (D := D) (z.1*h.val⁻¹)
      ((mfderiv IX IX (actualBalancedSourceMap W hW h) z (vs 0)).1)) =
    actualProductMomentum F (omega p) W z.2 (nativeLeftCoframe (D := D) z.1 (vs 0).1)
  have hM : actualProductMomentum F (omega p) W (actualBalancedFiberMap W hW h z.2) =
      actualProductMomentum F (omega p) W z.2 :=
    actualProductMomentum_full_H F W omega homega hW h z.2.1 z.2.2
  rw [hM]
  have hD := actualBalancedSourceMap_native_derivative W hW h z
  have hDValue := congrArg (fun L : X →L[ℝ] X ↦ (L (vs 0)).1) hD
  change (mfderiv IX IX (actualBalancedSourceMap W hW h) z (vs 0)).1 =
    mfderiv ID ID (fun g : G ↦ g*h.val⁻¹) z.1 (vs 0).1 at hDValue
  rw [hDValue]
  have hC := congrArg (fun L : D →L[ℝ] D ↦ L (vs 0).1)
    (nativeLeftCoframe_right_translation (D := D) z.1 h.val⁻¹)
  exact congrArg (actualProductMomentum F (omega p) W z.2) hC

end CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
