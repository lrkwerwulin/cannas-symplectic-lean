import CannasHarness.Chapter29ActualZeroNativeOrbitCurves
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Fixed genuine coordinate rotations, hence each original native
normal-kernel element, act by actual diffeomorphisms of the SAME
literal zero-level manifold. Not joint smoothness of the kernel group. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29KernelZeroNativeTangentData
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29PredicateLevelNativeMaps
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
section Generic
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) (s : Finset I)

/-- Literal diagonal multiplication preserves the literal original
moment at every ambient point, for every coordinate-torus element. -/
theorem actualZeroRotation_moment_invariant (g : s→Circle) (z : s→ℂ) :
    actualRestrictedKernelMoment Gamma normal bounds s (g•z)=
      actualRestrictedKernelMoment Gamma normal bounds s z := by
  ext a
  change (∑i,a.val i*(bounds i.val-Complex.normSq ((g i : ℂ)*z i)/2))=_
  simp only [Complex.normSq_mul,Circle.normSq_coe,one_mul]
  rfl

def actualKernelZeroRotation (g : s→Circle)
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds s) :
    ActualOriginalKernelZeroLevel Gamma normal bounds s :=
  ⟨g•z.val,by rw [actualZeroRotation_moment_invariant];exact z.property⟩

theorem actualKernelZeroRotation_value (g : s→Circle)
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds s) :
    (actualKernelZeroRotation Gamma normal bounds s g z).val=g•z.val := rfl

theorem actualKernelZeroRotation_one (z : ActualOriginalKernelZeroLevel Gamma normal bounds s) :
    actualKernelZeroRotation Gamma normal bounds s 1 z=z := by
  apply Subtype.ext
  exact one_smul _ _

theorem actualKernelZeroRotation_mul (g h : s→Circle)
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds s) :
    actualKernelZeroRotation Gamma normal bounds s (g*h) z=
      actualKernelZeroRotation Gamma normal bounds s g (actualKernelZeroRotation Gamma normal bounds s h z) := by
  apply Subtype.ext
  exact mul_smul g h z.val

/-- Actual inverse is multiplication by the inverse original phase,
not an assumed inverse/local equivalence witness. -/
def actualKernelZeroRotationEquiv (g : s→Circle) :
    ActualOriginalKernelZeroLevel Gamma normal bounds s≃ActualOriginalKernelZeroLevel Gamma normal bounds s where
  toFun := actualKernelZeroRotation Gamma normal bounds s g
  invFun := actualKernelZeroRotation Gamma normal bounds s g⁻¹
  left_inv z := by apply Subtype.ext;exact inv_smul_smul g z.val
  right_inv z := by apply Subtype.ext;exact smul_inv_smul g z.val

/-- Actual fixed ambient rotation is smooth by complex coordinate
multiplication; no smooth kernel-group structure has been assumed. -/
theorem actualAmbientRotation_contDiff (g : s→Circle) :
    ContDiff ℝ ∞ (fun z : s→ℂ↦g•z) := by
  apply contDiff_pi.mpr
  intro i
  exact contDiff_const.mul (contDiff_apply ℝ ℂ i)

/-- Smoothness in the exact old regularity-constructed atlas. -/
theorem actualKernelZeroRotation_contMDiff
    (hR : ∀z : s→ℂ,actualRestrictedKernelMoment Gamma normal bounds s z=0→
      Function.Surjective (actualKernelMomentDifferential Gamma normal s z)) (g : s→Circle) :
    let B := actualKernelZeroManifoldOfRegularity Gamma normal bounds s hR
    letI := B.chartedSpace
    ContMDiff 𝓘(ℝ,ActualKernelLevelModel Gamma normal s) 𝓘(ℝ,ActualKernelLevelModel Gamma normal s) ∞
      (actualKernelZeroRotation Gamma normal bounds s g) := by
  letI := (actualKernelZeroManifoldOfRegularity Gamma normal bounds s hR).chartedSpace
  exact predicateLevelMap_contMDiff
    (fun x↦(actualContinuousKernelMoment_zero_iff Gamma normal bounds s x).symm)
    (fun q↦actualKernelMomentDifferential Gamma normal s q.val)
    (actualZeroNativeChartFamily Gamma normal bounds s hR)
    (actualZeroNativeCoordinateFamily Gamma normal bounds s hR)
    𝓘(ℝ,ActualKernelLevelModel Gamma normal s) _
    ((actualAmbientRotation_contDiff s g).contMDiff.comp
      (actualZeroInclusion_contMDiff Gamma normal bounds s hR))

end Generic
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

/-- Each element of the ORIGINAL monomial kernel is a genuine native
C-infinity diffeomorphism on the unchanged original zero atlas. -/
def actualOriginalFixedKernelDiffeomorph
    (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    ActualOriginalKernelZeroLevel Gamma normal bounds S.indices≃ₘ⟮𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices),
      𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices)⟯ActualOriginalKernelZeroLevel Gamma normal bounds S.indices := by
  letI := (actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts).chartedSpace
  exact {
    toEquiv := actualKernelZeroRotationEquiv Gamma normal bounds S.indices g.val
    contMDiff_toFun := actualKernelZeroRotation_contMDiff Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts) g.val
    contMDiff_invFun := actualKernelZeroRotation_contMDiff Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts) g.val⁻¹ }

theorem actualOriginalFixedKernelDiffeomorph_value
    (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker)
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    (actualOriginalFixedKernelDiffeomorph Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts g z).val=
      g.val•z.val := rfl

theorem actualOriginalFixedKernelDiffeomorph_inverse_value
    (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker)
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    ((actualOriginalFixedKernelDiffeomorph Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts g).symm z).val=
      g.val⁻¹•z.val := rfl

end CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
