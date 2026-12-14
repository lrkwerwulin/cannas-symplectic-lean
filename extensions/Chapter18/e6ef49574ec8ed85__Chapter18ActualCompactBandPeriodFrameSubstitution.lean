import CannasHarness.Chapter18ActualCompactBandFullEndpointTensor
import CannasHarness.Chapter18ActualCompactBandNormalizedActionCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The genuine transformation (b,θ) ↦ (b, A(b)θ) for an actual
frame of periods; its derivative includes all derivative-of-frame
terms. At a normalized action differential they cancel, by genuine
symmetry of the exact period covectors, not by making the frame
constant or assuming action-angle symplectic coordinates. -/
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
local notation "IYY" => 𝓘(ℝ,(Fin n→ℝ) × (Fin n→ℝ))

def actualPeriodFrameSubstitution (v : Y → Fin n → Y) (z : Y×Y) : Y×Y :=
  (z.1,periodFrameCLM (v z.1) z.2)

def actualPeriodFrameSubstitutionDerivative (v : Y → Fin n → Y) (z : Y×Y) :
    (Y×Y)→L[ℝ](Y×Y) :=
  (ContinuousLinearMap.fst ℝ Y Y).prod
    (∑ i : Fin n,
      (z.2 i • (fderiv ℝ (fun b => v b i) z.1).comp (ContinuousLinearMap.fst ℝ Y Y)
      + (actualTimeCoordinateCLM i).smulRight (v z.1 i)))

theorem actualPeriodFrameSubstitution_hasFDerivAt (v : Y → Fin n → Y) (z : Y×Y)
    (hv : ∀ i, DifferentiableAt ℝ (fun b => v b i) z.1) :
    HasFDerivAt (actualPeriodFrameSubstitution v) (actualPeriodFrameSubstitutionDerivative v z) z := by
  let U : Fin n → (Y×Y) → Y := fun i x => x.2 i • v x.1 i
  let L : Fin n → (Y×Y)→L[ℝ]Y := fun i =>
    z.2 i • (fderiv ℝ (fun b => v b i) z.1).comp (ContinuousLinearMap.fst ℝ Y Y)
      + (actualTimeCoordinateCLM i).smulRight (v z.1 i)
  have h (i : Fin n) : HasFDerivAt (U i) (L i) z :=
    (actualTimeCoordinateCLM i).hasFDerivAt.smul
      ((hv i).hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ Y Y).hasFDerivAt)
  have hSum : HasFDerivAt (fun x : Y×Y => ∑ i : Fin n, U i x) (∑ i : Fin n, L i) z :=
    HasFDerivAt.fun_sum (fun i _ => h i)
  have hMap : actualPeriodFrameSubstitution v = fun x => (x.1,∑ i : Fin n, U i x) := by
    funext x
    simp only [actualPeriodFrameSubstitution,periodFrameCLM_apply,U]
  rw [hMap]
  exact (ContinuousLinearMap.fst ℝ Y Y).hasFDerivAt.prodMk hSum

theorem actualPeriodFrameSubstitution_derivative_eval (v : Y → Fin n → Y) (z u : Y×Y) :
    actualPeriodFrameSubstitutionDerivative v z u = (u.1,
      periodFrameCLM (v z.1) u.2 + ∑ i : Fin n, z.2 i • fderiv ℝ (fun b => v b i) z.1 u.1) := by
  apply Prod.ext
  · rfl
  · simp only [actualPeriodFrameSubstitutionDerivative,ContinuousLinearMap.prod_apply,sum_apply,add_apply,
      smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.smulRight_apply,
      actualTimeCoordinateCLM,ContinuousLinearMap.coe_snd',ContinuousLinearMap.proj_apply,
      periodFrameCLM_apply,Finset.sum_add_distrib]
    exact add_comm _ _

theorem actualPeriodFrameSubstitution_smoothOn (v : Y → Fin n → Y) {U : Set Y}
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun b => v b i) U) :
    ContDiffOn ℝ ∞ (actualPeriodFrameSubstitution v) (Prod.fst ⁻¹' U) := by
  have hF : ContDiffOn ℝ ∞ (Prod.fst : Y×Y→Y) (Prod.fst ⁻¹' U) :=
    (ContinuousLinearMap.fst ℝ Y Y).contDiff.contDiffOn
  have hS : ContDiffOn ℝ ∞ (fun x : Y×Y => ∑ i : Fin n, x.2 i • v x.1 i) (Prod.fst ⁻¹' U) :=
    ContDiffOn.sum (fun i _ =>
      (actualTimeCoordinateCLM i).contDiff.contDiffOn.smul ((hv i).comp hF (fun _ hb => hb)))
  have hEq : actualPeriodFrameSubstitution v = fun x => (x.1,∑ i : Fin n, x.2 i • v x.1 i) := by
    funext x
    simp only [actualPeriodFrameSubstitution,periodFrameCLM_apply]
  rw [hEq]
  exact hF.prodMk hS

/-- Transporting the genuine action derivative by the coordinate functional
picks out precisely the old true period covector, with its original sign. -/
theorem actualPeriodAction_coordinate_derivative
    (v : Y → Fin n → Y) (I : Y→Y) (b : Y)
    (hI : HasFDerivAt I (actualActionJacobian (v b)) b) (i : Fin n) :
    fderiv ℝ (fun x => I x i) b = originalPeriodPoincareCovectorMap n (v b i) := by
  exact ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp b hI).fderiv

/-- Exact smooth action derivatives imply symmetry of each differentiated
period; the evaluated expression is precisely the dρ contribution. -/
theorem actualPeriodFrame_motionPair_symmetric
    (v : Y → Fin n → Y) (I : Y→Y) {U : Set Y}
    (hU : IsOpen U) (hIs : ContDiffOn ℝ ∞ I U)
    (hI : ∀ b∈U, HasFDerivAt I (actualActionJacobian (v b)) b) (b : Y) (hb : b∈U)
    (i : Fin n) (hv : DifferentiableAt ℝ (fun x => v x i) b) (u w : Y) :
    originalPeriodPoincareCovectorMap n (fderiv ℝ (fun x=>v x i) b u) w =
      originalPeriodPoincareCovectorMap n (fderiv ℝ (fun x=>v x i) b w) u := by
  let A := originalPeriodPoincareCovectorMap n
  let P : Y→L[ℝ]ℝ := ContinuousLinearMap.proj i
  let g : Y→ℝ := fun x => I x i
  have hGS : ContDiffAt ℝ ∞ g b :=
    P.contDiff.contDiffAt.comp b (hIs.contDiffAt (hU.mem_nhds hb))
  have hOrder : (2:WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hH := (hGS.isSymmSndFDerivAt (by simpa only [minSmoothness_of_isRCLikeNormedField] using hOrder)).eq u w
  have hE : fderiv ℝ g =ᶠ[𝓝 b] (fun x => A (v x i)) := by
    filter_upwards [hU.mem_nhds hb] with x hx
    exact actualPeriodAction_coordinate_derivative v I x (hI x hx) i
  have hD : fderiv ℝ (fun x => A (v x i)) b = A.comp (fderiv ℝ (fun x => v x i) b) :=
    (A.hasFDerivAt.comp b hv.hasFDerivAt).fderiv
  rw [hE.fderiv_eq,hD] at hH
  exact hH

private theorem periodFrame_evalCovector (x : Fin n → Y) (a r : Y) :
    originalPeriodPoincareCovectorMap n (periodFrameCLM x a) r =
      ∑ i : Fin n, a i * originalPeriodPoincareCovectorMap n (x i) r := by
  rw [periodFrameCLM_apply,map_sum]
  simp only [sum_apply,map_smul,smul_apply,smul_eq_mul]

private theorem periodFrame_evalMotion (v : Y → Fin n → Y) (z : Y×Y) (u w : Y) :
    originalPeriodPoincareCovectorMap n (∑ i : Fin n, z.2 i • fderiv ℝ (fun x=>v x i) z.1 u) w =
      ∑ i : Fin n, z.2 i * originalPeriodPoincareCovectorMap n (fderiv ℝ (fun x=>v x i) z.1 u) w := by
  rw [map_sum]
  simp only [sum_apply,map_smul,smul_apply,smul_eq_mul]

/-- Every dρ derivative is included. The two full antisymmetrized
dρ contributions cancel column by column by actual second derivatives. -/
theorem actualPeriodFrameSubstitution_canonical_wedge_eval
    (v : Y → Fin n → Y) (I : Y→Y) {U : Set Y}
    (hU : IsOpen U) (hIs : ContDiffOn ℝ ∞ I U)
    (hI : ∀ b∈U, HasFDerivAt I (actualActionJacobian (v b)) b)
    (z : Y×Y) (hz : z.1∈U) (hV : ∀ i, DifferentiableAt ℝ (fun b => v b i) z.1) (u w : Y×Y) :
    (∑ j : Fin n, ((actualPeriodFrameSubstitutionDerivative v z u).2 j * w.1 j -
        (actualPeriodFrameSubstitutionDerivative v z w).2 j * u.1 j)) =
      ∑ i : Fin n, (u.2 i * fderiv ℝ (fun b => I b i) z.1 w.1 -
        w.2 i * fderiv ℝ (fun b => I b i) z.1 u.1) := by
  let B := originalPeriodPoincareCovectorMap n
  let J := actualPeriodFrameSubstitutionDerivative v z
  have hJ (p : Y×Y) (q : Y) : B (J p).2 q =
      (∑ i : Fin n, p.2 i * B (v z.1 i) q) +
      (∑ i : Fin n, z.2 i * B (fderiv ℝ (fun x=>v x i) z.1 p.1) q) := by
    change B (actualPeriodFrameSubstitutionDerivative v z p).2 q = _
    rw [actualPeriodFrameSubstitution_derivative_eval]
    change B (periodFrameCLM (v z.1) p.2 + ∑ i : Fin n, z.2 i • fderiv ℝ (fun x=>v x i) z.1 p.1) q = _
    rw [map_add,add_apply]
    exact congrArg₂ (· + ·) (periodFrame_evalCovector (v z.1) p.2 q) (periodFrame_evalMotion v z p.1 q)
  have hSym (i : Fin n) :
      B (fderiv ℝ (fun x=>v x i) z.1 u.1) w.1 = B (fderiv ℝ (fun x=>v x i) z.1 w.1) u.1 :=
    actualPeriodFrame_motionPair_symmetric v I hU hIs hI z.1 hz i (hV i) u.1 w.1
  have hSum : (∑ i : Fin n, z.2 i * B (fderiv ℝ (fun x=>v x i) z.1 u.1) w.1) =
      ∑ i : Fin n, z.2 i * B (fderiv ℝ (fun x=>v x i) z.1 w.1) u.1 :=
    Finset.sum_congr rfl (fun i _ => congrArg (z.2 i * ·) (hSym i))
  have hCoord (i : Fin n) :
      fderiv ℝ (fun x => I x i) z.1 = B (v z.1 i) :=
    actualPeriodAction_coordinate_derivative v I z.1 (hI z.1 hz) i
  rw [Finset.sum_sub_distrib]
  rw [← originalPeriodPoincareCovectorMap_eval (J u).2 w.1,← originalPeriodPoincareCovectorMap_eval (J w).2 u.1]
  change B (J u).2 w.1 - B (J w).2 u.1 = _
  rw [hJ u w.1,hJ w u.1,hSum]
  simp only [hCoord,Finset.sum_sub_distrib]
  ring

#print axioms actualPeriodFrameSubstitution_hasFDerivAt
#print axioms actualPeriodFrameSubstitution_derivative_eval
#print axioms actualPeriodFrameSubstitution_smoothOn
#print axioms actualPeriodFrame_motionPair_symmetric
#print axioms actualPeriodFrameSubstitution_canonical_wedge_eval
end CannasHarness.Smooth.Ch18JointRegular
