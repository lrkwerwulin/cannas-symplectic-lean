import CannasHarness.Chapter18ActualCompactBandSectionClosedRadial
import CannasHarness.Chapter18ActualCompactBandNormalizedActionCoordinates

/-! Resolve the actual radial primitive in the true normalized action
coframe by differentiating the inverse of the actual local action
diffeomorphism. The resulting smooth functions are actual real phases. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice
variable {n : ℕ}
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)
local notation "A₁" => (Y [⋀^Fin 1]→L[ℝ]ℝ)

private def actualPhasePrimitiveCovector : A₁→L[ℝ](Y→L[ℝ]ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0:Fin 1) : (Y→L[ℝ]ℝ) ≃ₗᵢ[ℝ] A₁).symm.toLinearIsometry.toContinuousLinearMap

private theorem actualPhasePrimitiveCovector_apply (A : A₁) (u : Y) :
    actualPhasePrimitiveCovector A u = A ![u] := by
  change A (fun _ : Fin 1 => u) = A ![u]
  apply congrArg A
  funext j
  fin_cases j
  rfl

def actualPhaseTranslationFromActionChart (e : PartialDiffeomorph IY IY Y Y ∞)
    (A : Y→A₁) (b : Y) : Y :=
  fun i => A b ![fderiv ℝ e.invFun (e b) (standardPeriodCoordinateVector i)]

theorem actualPhaseTranslationFromActionChart_smoothOn (e : PartialDiffeomorph IY IY Y Y ∞)
    (A : Y→A₁) {V : Set Y} (hVS : V⊆e.source) (hA : ContDiffOn ℝ ∞ A V) :
    ContDiffOn ℝ ∞ (actualPhaseTranslationFromActionChart e A) V := by
  have hf : ContDiffOn ℝ ∞ (e : Y→Y) V := (contMDiffOn_iff_contDiffOn.mp e.contMDiffOn_toFun).mono hVS
  have hg : ContDiffOn ℝ ∞ e.invFun e.target := contMDiffOn_iff_contDiffOn.mp e.contMDiffOn_invFun
  have hD : ContDiffOn ℝ ∞ (fun b => fderiv ℝ e.invFun (e b)) V :=
    (hg.fderiv_of_isOpen e.open_target (by rw [ENat.coe_top_add_one])).comp hf
      (fun b hb => e.map_source (hVS hb))
  have hC : ContDiffOn ℝ ∞ (fun b => actualPhasePrimitiveCovector (A b)) V :=
    (actualPhasePrimitiveCovector (n:=n)).contDiff.comp_contDiffOn hA
  apply contDiffOn_pi.2
  intro i
  have h := hC.clm_apply (hD.clm_apply (contDiffOn_const (c := standardPeriodCoordinateVector i)))
  simpa only [actualPhaseTranslationFromActionChart,actualPhasePrimitiveCovector_apply] using h

private theorem actualPhaseActionChart_inverseDeriv_left
    (e : PartialDiffeomorph IY IY Y Y ∞) (b : Y) (hb : b∈e.source) :
    (fderiv ℝ e.invFun (e b)).comp (fderiv ℝ (e : Y→Y) b) = ContinuousLinearMap.id ℝ Y := by
  have hf : ContDiffOn ℝ ∞ (e : Y→Y) e.source := contMDiffOn_iff_contDiffOn.mp e.contMDiffOn_toFun
  have hg : ContDiffOn ℝ ∞ e.invFun e.target := contMDiffOn_iff_contDiffOn.mp e.contMDiffOn_invFun
  have hfD := ((hf.contDiffAt (e.open_source.mem_nhds hb)).differentiableAt (by simp)).hasFDerivAt
  have hgD := ((hg.contDiffAt (e.open_target.mem_nhds (e.map_source hb))).differentiableAt (by simp)).hasFDerivAt
  have h := (hgD.comp b hfD).fderiv
  have he : e.invFun ∘ (e : Y→Y) =ᶠ[𝓝 b] id :=
    Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hb) (fun _ hx => e.left_inv hx)
  rw [he.fderiv_eq,fderiv_id] at h
  exact h.symm

/-- The primitive is literally the sum of the true phase coefficients
against the coordinate differentials of the true action chart. -/
theorem actualPhaseTranslationFromActionChart_covector_identity
    (e : PartialDiffeomorph IY IY Y Y ∞) (A : Y→A₁) (b : Y) (hb : b∈e.source) (u : Y) :
    A b ![u] = ∑ i : Fin n, actualPhaseTranslationFromActionChart e A b i *
      fderiv ℝ (fun x => e x i) b u := by
  let P := actualPhasePrimitiveCovector (A b)
  let L := fderiv ℝ e.invFun (e b)
  let J := fderiv ℝ (e : Y→Y) b
  have hB := actualPhaseActionChart_inverseDeriv_left e b hb
  have hLu : L (J u)=u := congrArg (fun T : Y→L[ℝ]Y => T u) hB
  have hf : ContDiffOn ℝ ∞ (e : Y→Y) e.source := contMDiffOn_iff_contDiffOn.mp e.contMDiffOn_toFun
  have hF := ((hf.contDiffAt (e.open_source.mem_nhds hb)).differentiableAt (by simp)).hasFDerivAt
  have hCoord (i : Fin n) :
      fderiv ℝ (fun x => e x i) b u=J u i := by
    let π : Y→L[ℝ]ℝ := ContinuousLinearMap.proj i
    exact DFunLike.congr_fun (π.hasFDerivAt.comp b hF).fderiv u
  symm
  calc
    _ = ∑ i : Fin n, (J u) i • P (L (standardPeriodCoordinateVector i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hCoord,smul_eq_mul]
      change A b ![L (standardPeriodCoordinateVector i)] * J u i =
        J u i * actualPhasePrimitiveCovector (A b) (L (standardPeriodCoordinateVector i))
      rw [actualPhasePrimitiveCovector_apply,mul_comm]
    _ = P (L (∑ i : Fin n, (J u) i • standardPeriodCoordinateVector i)) := by
      rw [map_sum,map_sum]
      simp only [map_smul]
    _ = A b ![u] := by
      rw [sum_standardCoordinateVectors,hLu]
      exact actualPhasePrimitiveCovector_apply (A b) u

#print axioms actualPhaseTranslationFromActionChart_smoothOn
#print axioms actualPhaseTranslationFromActionChart_covector_identity
end CannasHarness.Smooth.Ch18JointRegular
