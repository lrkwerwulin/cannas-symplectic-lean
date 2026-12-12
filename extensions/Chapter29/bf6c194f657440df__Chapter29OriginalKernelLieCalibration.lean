import CannasHarness.Chapter29NativeKernelExponential

/-! The genuine native Lie algebra is continuously linearly isomorphic
to the ORIGINAL real normal kernel via the ACTUAL exponential derivative.
Dimension is derived from original pivots/rank-nullity, not assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalKernelLieCalibration
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29ActualNormalKernelOneParameter
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29NativeKernelExponential
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "N0" => OriginalNativeKernel Gamma normal Z0 S.indices
local notation "K0" => LinearMap.ker (actualOriginalRealNormalMap Gamma normal S.indices)
local notation "C0" => ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "HN" => CircleProductModel C0
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "Exp0" => actualOriginalKernelExp Gamma normal Z0 R0 h0 S.indices
local notation "F0" => actualOriginalKernelTorusHomeomorph Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts


include h0 hCompact hq hPrim hCharts in
/-- The ACTUAL original real normal map is surjective, proved because
its original selected columns contain every vector of a genuinely
constructed full period basis, converted in the original D. -/
theorem actualOriginalRealNormalMap_surjective :
    Function.Surjective (actualOriginalRealNormalMap Gamma normal S.indices) := by
  classical
  let G := actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
  let B := actualPeriodBasisRealExtension Gamma Z0 R0 h0 G.basis
  have hB (k : Fin n) : B k∈(actualOriginalRealNormalMap Gamma normal S.indices).range := by
    refine ⟨Pi.single (G.index k) 1,?_⟩
    calc
      _ = (normal (G.index k).val).val := by
        change (∑i : S.indices,(Pi.single (G.index k) (1 : ℝ) : S.indices→ℝ) i • (normal i.val).val)=_
        rw [Finset.sum_eq_single (G.index k)]
        · simp
        · intro b _ hbk
          simp [hbk]
        · intro hn
          exact False.elim (hn (Finset.mem_univ _))
      _ = B k := by
        rw [G.normal_value]
        exact (actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 G.basis k).symm
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [←B.span_eq]
  exact Submodule.span_le.mpr (by rintro x ⟨k,rfl⟩;exact hB k)

include h0 hCompact hq hPrim hCharts in
/-- Equality with the dimension of the ACTUAL native group model;
neither dim N=dim K nor a real splitting is an input hypothesis. -/
theorem actualOriginalNativeLie_finrank :
    Module.finrank ℝ K0=Module.finrank ℝ HN := by
  classical
  let G := actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
  have hSurj := actualOriginalRealNormalMap_surjective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  have hRank := (actualOriginalRealNormalMap Gamma normal S.indices).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSurj,finrank_top,Module.finrank_pi] at hRank
  have hD : Module.finrank ℝ D=n :=
    (actual_integral_basis_card_real_dimension Gamma Z0 R0 G.basis).symm
  have hCard : Fintype.card S.indices=n+Fintype.card C0 := by
    have h := Fintype.card_congr (CannasHarness.Chapter29OriginalKernelPivotData.actualPivotIndexEquiv G.index)
    simpa only [Fintype.card_sum,Fintype.card_fin] using h.symm
  have hHN : Module.finrank ℝ HN=Fintype.card C0 := by
    simp only [CircleProductModel,Module.finrank_pi_fintype,finrank_euclideanSpace_fin,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
  omega

/-- Native Lie algebra equivalence is THE actual exponential derivative
at zero, with original radian calibration and the exact old atlas. -/
def actualOriginalKernelLieEquiv :
    letI := CSN
    K0≃L[ℝ]TangentSpace 𝓘(ℝ,HN) (1 : N0) := by
  letI := CSN
  let L : K0→L[ℝ]HN := actualNativeKernelExpDifferential Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  change K0≃L[ℝ]HN
  exact (L.toLinearMap.linearEquivOfInjective
    (actualNativeKernelExpDifferential_injective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)
    (actualOriginalNativeLie_finrank Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)).toContinuousLinearEquiv

/-- Exact equality with the derivative, not merely some dimension-based
isomorphism of abstract model spaces. -/
theorem actualOriginalKernelLieEquiv_apply (v : K0) :
    letI := CSN
    actualOriginalKernelLieEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v=
      actualNativeKernelExpDifferential Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v := rfl

/-- Inverse normalization says the complex inclusion differential of
ANY genuine native Lie vector is exactly i times its original real
normal-kernel coordinates. -/
theorem actualOriginalKernelLieEquiv_symm_complex (X : HN) :
    letI := CSN
    mfderiv 𝓘(ℝ,HN) 𝓘(ℝ,S.indices→ℂ) (fun g : N0↦fun j↦(g.val j : ℂ)) 1 X=
      fun j↦Complex.I*((actualOriginalKernelLieEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).symm X).val j := by
  letI := CSN
  let e := actualOriginalKernelLieEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  have h := actualNativeKernelExpDifferential_complex Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts (e.symm X)
  change mfderiv 𝓘(ℝ,HN) 𝓘(ℝ,S.indices→ℂ) (fun g : N0↦fun j↦(g.val j : ℂ)) 1 (e (e.symm X))=_ at h
  rw [e.apply_symm_apply] at h
  exact h

end CannasHarness.Chapter29OriginalKernelLieCalibration
