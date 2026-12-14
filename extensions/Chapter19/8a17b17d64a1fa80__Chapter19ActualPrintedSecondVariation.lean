import CannasHarness.Chapter19ActualAffineSecondAction
import CannasHarness.Chapter20ActualCoordinateHessianQuadratic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The original (I), (II), (III) formula for the true second variation.
Every scalar mixed partial is an actual iterated scalar derivative in
the printed coordinates, and the factor 2 follows from genuine Hessian
symmetry. This is not a Taylor inequality or a minimum claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

noncomputable section
open Set Filter MeasureTheory Module
open scoped ContDiff Topology Interval

namespace CannasHarness.Ch19ActualSecondVariation

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def posDirection : E →L[ℝ] (E × E) :=
  (ContinuousLinearMap.id ℝ E).prod 0

def velDirection : E →L[ℝ] (E × E) :=
  (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)

def scalarSecondPartial (L : E × E → ℝ) (z u v : E × E) : ℝ :=
  deriv (fun θ : ℝ => deriv (fun η : ℝ => L (z + θ • u + η • v)) 0) 0

theorem scalar_second_partial_real_direction (O : Set (E × E)) (L : E × E → ℝ)
    (z u v : E × E) (hO : IsOpen O) (hz : z ∈ O) (hL : ContDiffOn ℝ ∞ L O) :
    scalarSecondPartial L z u v = phaseHessian L z u v := by
  let p := fun θ : ℝ => z + θ • u
  have hp (θ : ℝ) : HasDerivAt p u θ := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id θ).smul_const u).const_add z)
  have hp0 : p 0 = z := by simp [p]
  have hnear : ∀ᶠ θ in 𝓝 0, p θ ∈ O := by
    have hq : O ∈ 𝓝 (p 0) := hO.mem_nhds (hp0.symm ▸ hz)
    exact (hp 0).continuousAt.eventually hq
  have h1 : (fun θ : ℝ => deriv (fun η : ℝ => L (z + θ • u + η • v)) 0) =ᶠ[𝓝 0]
      (fun θ => fderiv ℝ L (p θ) v) := by
    filter_upwards [hnear] with θ hθ
    have hti : HasDerivAt (fun η : ℝ => p θ + η • v) v 0 := by
      simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (p θ))
    have hd := ((hL (p θ) hθ).contDiffAt (hO.mem_nhds hθ)).differentiableAt (by simp)
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hti (by simp)
    simpa only [p, Function.comp_def] using hcomp.deriv
  have hLd : ContDiffOn ℝ ∞ (fderiv ℝ L) O := hL.fderiv_of_isOpen hO (by simp)
  have hz' := ((hLd z hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have h2 := hz'.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hp 0) hp0.symm
  have he : HasDerivAt (fun θ : ℝ => fderiv ℝ L (p θ) v) (phaseHessian L z u v) 0 := by
    simpa only [Function.comp_apply, map_zero, add_zero, phaseHessian] using
      (h2.clm_apply (hasDerivAt_const (0 : ℝ) v))
  exact (he.congr_of_eventuallyEq h1).deriv

private def hessianBlock (B : (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ)
    (f g : E →L[ℝ] (E × E)) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip g).comp (B.comp f)

variable [Fintype ι]

def printedSecondBlock (b : Basis ι ℝ E) (L : E × E → ℝ) (z : E × E)
    (f g : E →L[ℝ] (E × E)) (u v : E) : ℝ :=
  ∑ i, ∑ j, scalarSecondPartial L z (f (b i)) (g (b j)) * b.repr u i * b.repr v j

theorem printed_block_actual_hessian (O : Set (E × E)) (b : Basis ι ℝ E)
    (L : E × E → ℝ) (z : E × E) (f g : E →L[ℝ] (E × E)) (u v : E)
    (hO : IsOpen O) (hz : z ∈ O) (hL : ContDiffOn ℝ ∞ L O) :
    printedSecondBlock b L z f g u v = phaseHessian L z (f u) (g v) := by
  unfold printedSecondBlock
  simp_rw [scalar_second_partial_real_direction O L z _ _ hO hz hL]
  exact (CannasHarness.Smooth.Ch20CoordinateHessian.actual_basis_double_bilinear b
    (hessianBlock (phaseHessian L z) f g) u v).symm

theorem actual_phase_hessian_three_printed_blocks (O : Set (E × E)) (b : Basis ι ℝ E)
    (L : E × E → ℝ) (z : E × E) (u v : E)
    (hO : IsOpen O) (hz : z ∈ O) (hL : ContDiffOn ℝ ∞ L O) :
    phaseHessian L z (u,v) (u,v) =
      printedSecondBlock b L z posDirection posDirection u u +
        2 * printedSecondBlock b L z posDirection velDirection u v +
        printedSecondBlock b L z velDirection velDirection v v := by
  let B := phaseHessian L z
  have horder : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hs : B (velDirection v) (posDirection u) = B (posDirection u) (velDirection v) :=
    ((hL z hz).contDiffAt (hO.mem_nhds hz)).isSymmSndFDerivAt horder
      (velDirection v) (posDirection u)
  simp_rw [printed_block_actual_hessian O b L z _ _ _ _ hO hz hL]
  have hsum : posDirection u + velDirection v = (u,v) := by
    simp [posDirection, velDirection]
  calc
    _ = B (posDirection u + velDirection v) (posDirection u + velDirection v) := by rw [hsum]
    _ = _ := by
      simp only [map_add, add_apply, hs]
      ring

private theorem printed_block_continuousOn (O : Set (E × E)) (b : Basis ι ℝ E)
    (L : E × E → ℝ) (f g : E →L[ℝ] (E × E)) {K : Set ℝ}
    {z : ℝ → E × E} {u v : ℝ → E} (hO : IsOpen O) (hL : ContDiffOn ℝ ∞ L O)
    (hz : ContinuousOn z K) (hzO : MapsTo z K O)
    (hu : ContinuousOn u K) (hv : ContinuousOn v K) :
    ContinuousOn (fun t => printedSecondBlock b L (z t) f g (u t) (v t)) K := by
  have hL' : ContDiffOn ℝ ∞ (fderiv ℝ L) O := hL.fderiv_of_isOpen hO (by simp)
  have hL'' : ContinuousOn (phaseHessian L) O :=
    (hL'.fderiv_of_isOpen (m := ∞) hO (by simp)).continuousOn
  apply (((hL''.comp hz hzO).clm_apply (f.continuous.comp_continuousOn hu)).clm_apply
    (g.continuous.comp_continuousOn hv)).congr
  intro t ht
  exact printed_block_actual_hessian O b L (z t) f g (u t) (v t) hO (hzO ht) hL

/-- Printed §19.5 (I)+(II)+(III): true second derivative of the scalar
parameter-action function, with the original fixed time and endpoints. -/
theorem actual_printed_action_second_variation (b' : Basis ι ℝ E)
    (U : Set E) (L : E × E → ℝ) (γ c : ℝ → E) (a b : ℝ)
    (hab : a < b) (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L (U ×ˢ (univ : Set E)))
    (hγ : ContDiffOn ℝ ∞ γ (window a b)) (hc : ContDiffOn ℝ ∞ c (window a b))
    (hγU : MapsTo γ (window a b) U) (ha : c a = 0) (hb : c b = 0) :
    let z := physicalPhase γ a b
    let c' := derivWithin c (window a b)
    HasDerivAt (deriv (fun e => physicalAction L (affinePath γ c e) a b))
      ((∫ t in a..b, printedSecondBlock b' L (z t) posDirection posDirection (c t) (c t)) +
        2 * (∫ t in a..b, printedSecondBlock b' L (z t) posDirection velDirection (c t) (c' t)) +
        (∫ t in a..b, printedSecondBlock b' L (z t) velDirection velDirection (c' t) (c' t))) 0 := by
  let z := physicalPhase γ a b
  let c' := derivWithin c (window a b)
  let X := fun t => printedSecondBlock b' L (z t) posDirection posDirection (c t) (c t)
  let Y := fun t => printedSecondBlock b' L (z t) posDirection velDirection (c t) (c' t)
  let Z := fun t => printedSecondBlock b' L (z t) velDirection velDirection (c' t) (c' t)
  let O := U ×ˢ (univ : Set E)
  have hO : IsOpen O := hU.prod isOpen_univ
  have hz : ContinuousOn z (window a b) :=
    hγ.continuousOn.prodMk (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp))
  have hzO : MapsTo z (window a b) O := fun _ ht => ⟨hγU ht, mem_univ _⟩
  have hc' : ContinuousOn c' (window a b) :=
    hc.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp)
  have hX : ContinuousOn X (window a b) :=
    printed_block_continuousOn O b' L posDirection posDirection hO hL hz hzO hc.continuousOn hc.continuousOn
  have hY : ContinuousOn Y (window a b) :=
    printed_block_continuousOn O b' L posDirection velDirection hO hL hz hzO hc.continuousOn hc'
  have hZ : ContinuousOn Z (window a b) :=
    printed_block_continuousOn O b' L velDirection velDirection hO hL hz hzO hc' hc'
  have h2Y : IntervalIntegrable (fun t => 2 * Y t) volume a b :=
    (continuousOn_const.mul hY).intervalIntegrable_of_Icc hab.le
  have hXint := hX.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hZint := hZ.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hEq :
      (∫ t in a..b, phaseHessian L (z t) (physicalPhase c a b t) (physicalPhase c a b t)) =
        (∫ t in a..b, X t) + 2 * (∫ t in a..b, Y t) + (∫ t in a..b, Z t) := by
    calc
      _ = ∫ t in a..b, X t + 2 * Y t + Z t := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab.le]
        intro t ht
        exact actual_phase_hessian_three_printed_blocks O b' L (z t) (c t) (c' t) hO (hzO ht) hL
      _ = _ := by
        rw [intervalIntegral.integral_add (hXint.add h2Y) hZint,
          intervalIntegral.integral_add hXint h2Y, intervalIntegral.integral_const_mul]
  exact (actual_affine_action_second_derivative U L γ c a b hab hU hL hγ hc hγU ha hb).congr_deriv hEq

section ActualCoordinateUpdates
variable [DecidableEq ι]
open CannasHarness.Smooth.Ch20CoordinateHessian

theorem original_position_coordinate_update (b : Basis ι ℝ E) (x v : E) (i : ι) (δ : ℝ) :
    (x,v) + δ • posDirection (b i) =
      (coordinateLine b (b.equivFun x) i (b.equivFun x i + δ),v) := by
  rw [actual_basis_update_real_affine, LinearEquiv.symm_apply_apply, add_sub_cancel_left]
  simp [posDirection]

theorem original_velocity_coordinate_update (b : Basis ι ℝ E) (x v : E) (i : ι) (δ : ℝ) :
    (x,v) + δ • velDirection (b i) =
      (x,coordinateLine b (b.equivFun v) i (b.equivFun v i + δ)) := by
  rw [actual_basis_update_real_affine, LinearEquiv.symm_apply_apply, add_sub_cancel_left]
  simp [velDirection]

end ActualCoordinateUpdates

#print axioms scalar_second_partial_real_direction
#print axioms printed_block_actual_hessian
#print axioms actual_phase_hessian_three_printed_blocks
#print axioms actual_printed_action_second_variation
#print axioms original_position_coordinate_update
#print axioms original_velocity_coordinate_update

end CannasHarness.Ch19ActualSecondVariation
