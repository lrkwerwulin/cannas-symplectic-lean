import CannasHarness.Chapter27ActualSmoothRadialHessian
import CannasHarness.Chapter27ActualSymmetricCongruencePolynomial
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch27NonlinearNormal
open CannasHarness.Ch27MorseTaylor Ch27Congruence
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance normalTaylorOperatorGroup {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedAddCommGroup (N →L[ℝ] N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance normalTaylorOperatorSpace {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedSpace ℝ (N →L[ℝ] N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- The TRUE radial tube in actual fixed/normal variables, not a given
star-shaped domain or a supplied continuation of the function. -/
def normalTaylorDomain (U : Set E) (F N : Submodule ℝ E) : Set (F × N) :=
  (fun q : F × N => ((q.1 : E),(q.2 : E))) ⁻¹' radialSegmentDomain U

omit [FiniteDimensional ℝ E] in
theorem normalTaylorDomain_open (U : Set E) (hU : IsOpen U) (F N : Submodule ℝ E) :
    IsOpen (normalTaylorDomain U F N) :=
  (radialSegmentDomain_open U hU).preimage (by fun_prop)

omit [FiniteDimensional ℝ E] in
theorem zero_mem_normalTaylorDomain (U : Set E) (h0 : (0 : E) ∈ U) (F N : Submodule ℝ E) :
    (0 : F × N) ∈ normalTaylorDomain U F N :=
  zero_mem_radialSegmentDomain U 0 h0

/-- Exact inherited normal restriction of a continuous bilinear operator. -/
def restrictNormalBilinear (N : Submodule ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    N →L[ℝ] N →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ N E ℝ).flip N.subtypeL).comp (B.comp N.subtypeL)

/-- Actual original Taylor integral restricted to NORMAL directions.
The true symmetrizer defines it globally; on its actual smooth radial
tube this agrees EXACTLY with the original symmetric Taylor operator. -/
def actualNormalTaylorCoefficient (F N : Submodule ℝ E) (f : E → ℝ) (q : F × N) :
    symmetricBilinears (E := N) :=
  symmetricProjection (restrictNormalBilinear N (actualRadialHessian f ((q.1 : E),(q.2 : E))))

/-- Genuine joint C-infinity of the CONSTRUCTED normal coefficient. -/
theorem actualNormalTaylorCoefficient_contDiffOn (U : Set E) (hU : IsOpen U)
    (F N : Submodule ℝ E) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (actualNormalTaylorCoefficient F N f) (normalTaylorDomain U F N) := by
  have hE : ContDiff ℝ ∞ (fun q : F × N => ((q.1 : E),(q.2 : E))) :=
    (F.subtypeL.contDiff.comp contDiff_fst).prodMk (N.subtypeL.contDiff.comp contDiff_snd)
  have hT : ContDiffOn ℝ ∞ (fun q : F × N => actualRadialHessian f ((q.1 : E),(q.2 : E)))
      (normalTaylorDomain U F N) :=
    (actualRadialHessian_contDiffOn U hU f hf).comp hE.contDiffOn (fun _ h => h)
  have hI : ContDiffOn ℝ ∞ (fun q : F × N =>
      (actualRadialHessian f ((q.1 : E),(q.2 : E))).comp N.subtypeL)
      (normalTaylorDomain U F N) := hT.clm_comp contDiffOn_const
  let L := (ContinuousLinearMap.compL ℝ N E ℝ).flip N.subtypeL
  have hR : ContDiffOn ℝ ∞ (fun q : F × N =>
      L.comp ((actualRadialHessian f ((q.1 : E),(q.2 : E))).comp N.subtypeL))
      (normalTaylorDomain U F N) := contDiffOn_const.clm_comp hI
  exact (symmetricProjection (E := N)).contDiff.contDiffOn.comp hR (fun _ _ => mem_univ _)

/-- Actual operator values, not an abstract quadratic coefficient. -/
theorem actualNormalTaylorCoefficient_apply (U : Set E) (hU : IsOpen U)
    (F N : Submodule ℝ E) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (q : F × N) (hq : q ∈ normalTaylorDomain U F N) (u v : N) :
    (actualNormalTaylorCoefficient F N f q : N →L[ℝ] N →L[ℝ] ℝ) u v =
      actualRadialHessian f ((q.1 : E),(q.2 : E)) (u : E) (v : E) := by
  rw [actualNormalTaylorCoefficient,symmetricProjection_apply]
  change (1/2 : ℝ) *
    (actualRadialHessian f ((q.1 : E),(q.2 : E)) (u : E) (v : E) +
      actualRadialHessian f ((q.1 : E),(q.2 : E)) (v : E) (u : E)) = _
  rw [actualRadialHessian_symmetric U hU f hf _ hq (v : E) (u : E)]
  ring

/-- Exact true function representation at a true original critical base. -/
theorem actualNormalTaylorCoefficient_represents (U : Set E) (hU : IsOpen U)
    (F N : Submodule ℝ E) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (q : F × N) (hq : q ∈ normalTaylorDomain U F N)
    (hc : fderiv ℝ f (q.1 : E) = 0) :
    f ((q.1 : E)+(q.2 : E)) - f (q.1 : E) =
      (actualNormalTaylorCoefficient F N f q : N →L[ℝ] N →L[ℝ] ℝ) q.2 q.2 := by
  rw [actualNormalTaylorCoefficient_apply U hU F N f hf q hq]
  exact actualRadialHessian_critical_represents U hU f hf _ hq hc

/-- Exact1/2 ORIGINAL native normal Hessian normalization at the origin. -/
theorem actualNormalTaylorCoefficient_zero_apply (U : Set E) (hU : IsOpen U)
    (h0 : (0 : E) ∈ U) (F N : Submodule ℝ E) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (u v : N) :
    (actualNormalTaylorCoefficient F N f 0 : N →L[ℝ] N →L[ℝ] ℝ) u v =
      (1/2 : ℝ) * fderiv ℝ (fderiv ℝ f) 0 (u : E) (v : E) := by
  rw [actualNormalTaylorCoefficient_apply U hU F N f hf 0 (zero_mem_normalTaylorDomain U h0 F N)]
  change actualRadialHessian f (0,0) (u : E) (v : E) = _
  rw [actualRadialHessian_zero]
  rfl

#print axioms normalTaylorDomain_open
#print axioms zero_mem_normalTaylorDomain
#print axioms restrictNormalBilinear
#print axioms actualNormalTaylorCoefficient
#print axioms actualNormalTaylorCoefficient_contDiffOn
#print axioms actualNormalTaylorCoefficient_apply
#print axioms actualNormalTaylorCoefficient_represents
#print axioms actualNormalTaylorCoefficient_zero_apply
end CannasHarness.Smooth.Ch27NonlinearNormal
