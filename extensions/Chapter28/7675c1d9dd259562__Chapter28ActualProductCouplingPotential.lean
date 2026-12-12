import CannasHarness.Chapter28ActualKernelConnection
import CannasHarness.Chapter28NativeProductCoframePotential

/-! Concrete signed minimal-coupling POTENTIAL on ORIGINAL
G × (ann(ker d orbit) × W). The native kernel projection, genuine
original-group coframe and quadratic coefficients are constructed.
This is not yet a descended closed nondegenerate model two-form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28CanonicalNativeIsotropyDerivative
open CannasHarness.Chapter28FullStabilizerQuadraticInvariance
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28ActualKernelConnection
open CannasHarness.Chapter28NativeProductCoframePotential
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M}
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)

/-- Literal continuous-dual annihilator of the original native orbit
kernel. No abstract equal-dimensional momentum factor is supplied. -/
def nativeKernelAnnihilator : Submodule ℝ (D →L[ℝ] ℝ) where
  carrier := {ell | ∀ b : K, ell b.val = 0}
  zero_mem' := fun _ ↦ rfl
  add_mem' := by
    intro a c ha hc b
    change a b.val + c b.val = 0
    rw [ha b,hc b,zero_add]
  smul_mem' := by
    intro r a ha b
    change r * a b.val = 0
    rw [ha b,mul_zero]

local notation "Λ" => nativeKernelAnnihilator (ψ := ψ) (p := p)
variable (F : ActualOrbitLocalFactorization ψ p)

/-- Actual total coefficient lambda+nu composed with the actually
constructed native kernel projection, keeping the positive moment sign. -/
def actualProductMomentum (B : LinearMap.BilinForm ℝ E) (W : Submodule ℝ E)
    (s : Λ × W) : D →L[ℝ] ℝ :=
  s.1.val + (actualSliceQuadraticMomentum F B W s.2).comp (nativeKernelProjection ψ p)

/-- True polynomial/operator-norm smoothness of the constructed total
coefficient; no smooth momentum field is a premise. -/
theorem actualProductMomentum_smooth (B : LinearMap.BilinForm ℝ E) (W : Submodule ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W) :
    ContDiff ℝ ∞ (actualProductMomentum F B W) := by
  apply contDiff_clm_apply_iff.mpr
  intro d
  let L : (Λ × W) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ d).comp
    ((Λ).subtypeL.comp (ContinuousLinearMap.fst ℝ Λ W))
  have hLc : ContDiff ℝ ∞ L := by
    convert! ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Λ × W) (F := ℝ) (n := ∞) L using 1
  have hL : ContDiff ℝ ∞ (fun s : Λ × W ↦ s.1.val d) := by
    have hEq : (fun s : Λ × W ↦ s.1.val d) = L := rfl
    rw [hEq]
    exact hLc
  have hN : ContDiff ℝ ∞ (fun s : Λ × W ↦ actualSliceQuadraticMomentum F B W s.2 (nativeKernelProjection ψ p d)) :=
    (actualSliceQuadraticMomentum_smooth F B W hW (nativeKernelProjection ψ p d)).comp contDiff_snd
  exact hL.add hN

variable (W : Submodule ℝ E)
local instance (priority := 100) productCharts : ChartedSpace (D×(Λ×W)) (G×(Λ×W)) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Λ×W)

/-- ACTUAL native minimal-coupling one-form alpha=<lambda+nu,theta>
on original G times its literal momentum/slice factors. -/
def actualProductCouplingPotential (B : LinearMap.BilinForm ℝ E) :
    Form (D×(Λ×W)) (G×(Λ×W)) 1 := nativeProductLeftPotential (actualProductMomentum F B W)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Exact native evaluation formula with the actual original-group
coframe and literal original native kernel projection. -/
theorem actualProductCouplingPotential_apply (B : LinearMap.BilinForm ℝ E)
    (g : G) (ell : Λ) (w : W) (u : D×(Λ×W)) :
    actualProductCouplingPotential F W B (g,(ell,w)) ![u] =
      ell.val (nativeLeftCoframe (D := D) g u.1) +
        actualSliceQuadraticMomentum F B W w (nativeKernelConnection ψ p g u.1) := rfl

/-- Genuine all-chart C∞ of this constructed native product one-form. -/
theorem actualProductCouplingPotential_smooth (B : LinearMap.BilinForm ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W) :
    Form.IsSmooth (actualProductCouplingPotential F W B) :=
  nativeProductLeftPotential_smooth (actualProductMomentum F B W) (actualProductMomentum_smooth F B W hW)

/-- Its coefficient is invariant under the ACTUAL full stabilizer,
not just its identity component; the quadratic equality is derived. -/
theorem actualProductMomentum_full_H [IsMulCommutative G]
    (omega : M → LinearMap.BilinForm ℝ E)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
    (h : ↥(ψ.stabilizer p)) (ell : Λ) (w : W) :
    actualProductMomentum F (omega p) W (ell,⟨stabilizerRepresentation ψ p h w.val,hW h w⟩) =
      actualProductMomentum F (omega p) W (ell,w) := by
  unfold actualProductMomentum
  rw [actualSliceQuadraticMomentum_full_H F omega homega W hW h w]

omit [IsTopologicalGroup G] [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- The positive potential is NOT horizontal: its exact contraction on
the negative translated kernel vector is -nu_b. This records the sign
needed for omega_W-d alpha and does not assume a vertical identity. -/
theorem actualProductCouplingPotential_negative_kernel
    (B : LinearMap.BilinForm ℝ E) (g : G) (ell : Λ) (w : W) (b : K) (u : Λ×W) :
    actualProductCouplingPotential F W B (g,(ell,w)) ![(-nativeLeftTangent (D := D) g b.val,u)] =
      -actualSliceQuadraticMomentum F B W w b := by
  rw [actualProductCouplingPotential_apply]
  have hT := congrArg (fun L : D →L[ℝ] D ↦ L b.val) (nativeLeftCoframe_tangent (D := D) g)
  change nativeLeftCoframe (D := D) g (nativeLeftTangent (D := D) g b.val) = b.val at hT
  change ell.val (nativeLeftCoframe (D := D) g (-nativeLeftTangent (D := D) g b.val)) +
    actualSliceQuadraticMomentum F B W w
      (nativeKernelProjection ψ p (nativeLeftCoframe (D := D) g (-nativeLeftTangent (D := D) g b.val))) = _
  simp only [map_neg,hT,ell.property b,neg_zero,nativeKernelProjection_on,zero_add]

/-- The actual product potential is independent of the genuine
readout/kernel-patch choice; the explicit chosen connection is fixed. -/
theorem actualProductCouplingPotential_independent (F' : ActualOrbitLocalFactorization ψ p)
    (B : LinearMap.BilinForm ℝ E) :
    actualProductCouplingPotential F W B = actualProductCouplingPotential F' W B := by
  have hM : actualProductMomentum F B W = actualProductMomentum F' B W := by
    funext s
    unfold actualProductMomentum
    rw [actualSliceQuadraticMomentum_independent F F' B W s.2]
  unfold actualProductCouplingPotential
  rw [hM]

end CannasHarness.Chapter28ActualProductCouplingPotential
