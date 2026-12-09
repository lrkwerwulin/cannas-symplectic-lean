import CannasHarness.CodexAIGCChapter17NativeComplexDeRhamHarmonicOne
import CannasHarness.CodexAIGCChapter17NativeDolbeaultOneHodgeNumbers

/-! Total-degree-one Hodge decomposition of the literal complex de Rham H¹
on the standard positive compact connected native Kähler four-model. Its
two components are the actual harmonic type projectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch17NativeComplexHodgeDirectSumOne
open Ch17DolbeaultOneProjection Ch17DolbeaultCoefficients Ch17NativeDolbeaultKernelRange
  Ch17NativeDolbeaultSquareZero Ch17NativeDolbeaultHarmonicQuotientOne
  Ch17NativeDolbeaultHarmonicOneZeroComparison Ch17NativeComplexDeRhamHarmonic
  Ch17NativeHarmonicOneFinite Ch17KahlerSurfaceAlgebra
  Ch17NativeScalarPoissonEnergy Ch17HodgeOverlap Ch17EuclideanStokes Ch17VariableHodgeStar
  Ch15GlobalPointwise

local notation "V₄" => L2Coordinates 3
local notation "b₄" => l2Frame 3
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold 𝓘(ℝ,V₄) ∞ M]
  [T2Space M] [CompactSpace M]

private theorem projectOneZero_eq_sub (J : AlmostComplexStructure V₄ M) (A : ComplexForm V₄ M 1) :
    projectOneZero J A = A-projectZeroOne J A := by
  apply eq_sub_iff_add_eq.mpr
  exact (add_comm (projectOneZero J A) (projectZeroOne J A)).trans
    (projectZeroOne_add_projectOneZero J A)

private theorem pureOneZero_forget (J : AlmostComplexStructure V₄ M)
    (g : RiemannianMetric V₄ M) (ha : PositiveAtlas b₄ M) (hm : MetricCoefficientsSmooth b₄ g)
    (A : nativeComplexHarmonicOneZero J g ha hm) :
    A.val ∈ nativeComplexHarmonicOne g ha hm :=
  ⟨A.property.1,A.property.2.2.1,A.property.2.2.2⟩

private theorem pureZeroOne_forget (J : AlmostComplexStructure V₄ M)
    (g : RiemannianMetric V₄ M) (ha : PositiveAtlas b₄ M) (hm : MetricCoefficientsSmooth b₄ g)
    (A : nativeComplexHarmonicZeroOne J g ha hm) :
    A.val ∈ nativeComplexHarmonicOne g ha hm :=
  ⟨A.property.1,A.property.2.2.1,A.property.2.2.2⟩

/-- The installed negative-i type projector preserves actual ordinary harmonicity. -/
theorem nativeHarmonicOne_projectZeroOne_mem
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form) (ha : PositiveAtlas b₄ M)
    (A : nativeComplexHarmonicOne g.metric ha (kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg)) :
    projectZeroOne J A.val ∈
      nativeComplexHarmonicZeroOne J g.metric ha (kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg) := by
  let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
  let H := nativeHarmonicOneSubmodule b₄ g.metric ha hm
  have HR : complexFormReal A.val ∈ H := A.property.2.1
  have HI : complexFormImag A.val ∈ H := A.property.2.2
  have HJ (x : Form V₄ M 1) (hx : x ∈ H) : pullOneManifold J x ∈ H :=
    kahler_Jstar_preserves_harmonic_one b₄ w g J hJ hg ho ha x hx.1 hx.2.1 hx.2.2
  refine ⟨nativeProjectZeroOne_smooth J A.val A.property.1,projectZeroOne_hasBidegree J A.val,?_,?_⟩
  · exact (complexFormReal_projectZeroOne J A.val).symm ▸
      H.smul_mem (2:ℝ)⁻¹ (H.sub_mem HR (HJ _ HI))
  · exact (complexFormImag_projectZeroOne J A.val).symm ▸
      H.smul_mem (2:ℝ)⁻¹ (H.add_mem HI (HJ _ HR))

theorem nativeHarmonicOne_projectOneZero_mem
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form) (ha : PositiveAtlas b₄ M)
    (A : nativeComplexHarmonicOne g.metric ha (kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg)) :
    projectOneZero J A.val ∈
      nativeComplexHarmonicOneZero J g.metric ha (kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg) := by
  let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
  let H := nativeComplexHarmonicOne g.metric ha hm
  have hP : projectZeroOne J A.val ∈ H :=
    pureZeroOne_forget J g.metric ha hm ⟨_,nativeHarmonicOne_projectZeroOne_mem w g J hJ hg ho ha A⟩
  have hQ : projectOneZero J A.val ∈ H := (projectOneZero_eq_sub J A.val).symm ▸ H.sub_mem A.property hP
  exact ⟨hQ.1,projectOneZero_hasBidegree J A.val,hQ.2.1,hQ.2.2⟩

/-- Genuine complex-linear harmonic splitting, with inverse the actual sum. -/
def nativeComplexHarmonicOne_typeProductEquiv
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form) (ha : PositiveAtlas b₄ M) :
    let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
    nativeComplexHarmonicOne g.metric ha hm ≃ₗ[ℂ]
      (nativeComplexHarmonicOneZero J g.metric ha hm × nativeComplexHarmonicZeroOne J g.metric ha hm) := by
  let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
  let H := nativeComplexHarmonicOne g.metric ha hm
  let X := nativeComplexHarmonicOneZero J g.metric ha hm
  let Y := nativeComplexHarmonicZeroOne J g.metric ha hm
  let L (A : H) : X × Y :=
    (⟨_,nativeHarmonicOne_projectOneZero_mem w g J hJ hg ho ha A⟩,
      ⟨_,nativeHarmonicOne_projectZeroOne_mem w g J hJ hg ho ha A⟩)
  let R (P : X × Y) : H := ⟨P.1.val+P.2.val,
    H.add_mem (pureOneZero_forget J g.metric ha hm P.1) (pureZeroOne_forget J g.metric ha hm P.2)⟩
  refine { toFun := L, invFun := R, map_add' := ?_, map_smul' := ?_, left_inv := ?_, right_inv := ?_ }
  · intro A B
    apply Prod.ext
    · apply Subtype.ext
      change projectOneZero J (A.val+B.val) = projectOneZero J A.val + projectOneZero J B.val
      rw [projectOneZero_eq_sub,projectOneZero_eq_sub,projectOneZero_eq_sub,nativeProjectZeroOne_add]
      abel
    · exact Subtype.ext (nativeProjectZeroOne_add J A.val B.val)
  · intro c A
    apply Prod.ext
    · apply Subtype.ext
      change projectOneZero J (c • A.val) = c • projectOneZero J A.val
      rw [projectOneZero_eq_sub,projectOneZero_eq_sub,nativeProjectZeroOne_smul,smul_sub]
    · exact Subtype.ext (nativeProjectZeroOne_smul J c A.val)
  · intro A
    apply Subtype.ext
    exact (add_comm (projectOneZero J A.val) (projectZeroOne J A.val)).trans
      (projectZeroOne_add_projectOneZero J A.val)
  · intro P
    have h : projectZeroOne J (P.1.val+P.2.val) = P.2.val := by
      apply ((isComponent_zeroOne_iff_eq J _ _).mp ?_).symm
      exact (complexForm_twoComponents J (0 : Fin 2) (1 : Fin 2) (by decide)
        P.2.property.2.1 P.1.property.2.1 (add_comm P.1.val P.2.val)).1
    apply Prod.ext
    · apply Subtype.ext
      change projectOneZero J (P.1.val+P.2.val) = P.1.val
      rw [projectOneZero_eq_sub,h,add_sub_cancel_right]
    · exact Subtype.ext h

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

set_option backward.isDefEq.respectTransparency true

/-- The canonical first complex de Rham Hodge decomposition into the actual
two project Dolbeault quotient types. No theorem about higher degrees,
arbitrary model spaces or singular cohomology is used or asserted. -/
def nativeComplexDeRhamOne_hodgeDirectSum
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form) (ha : PositiveAtlas b₄ M) :
    nativeComplexDeRhamOneQuotientType M ≃ₗ[ℂ]
      (DolbeaultCohomology J 1 0 × DolbeaultCohomology J 0 1) := by
  let G : NativeScalarEnergyData M := ⟨g.metric,ha,kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg⟩
  let A := nativeComplexHarmonicOne_equiv_complexDeRhamOne G
  let B := nativeComplexHarmonicOne_typeProductEquiv w g J hJ hg ho ha
  let C := LinearEquiv.prodCongr
    (nativeComplexHarmonicOneZero_equiv_Dolbeault w g J hJ hg ho ha)
    (nativeComplexHarmonicZeroOne_equiv_Dolbeault w g J hJ hg ha ho)
  exact A.symm.trans (B.trans C)

end CannasHarness.Smooth.Ch17NativeComplexHodgeDirectSumOne
