import CannasHarness.Chapter10GrayCoordinateVariationRepair

/-!
# Native coordinate conservation for the Reeb pullback

Cannas §11.1, print63/PDF71:b007. Reeb normalization is one rather than
Gray's horizontal zero. Differentiate the actual constant pairing and
reuse the accepted true-flow spatial variational equation. No variation
or form-preservation identity is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch11ReebCoordinateConservation
open Ch10GrayNativeContactCoordinates Ch10GrayCoordinateVariationRepair
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiate an actually locally constant contraction, including
Reeb normalization α(R)=1 rather than just the horizontal zero case. -/
theorem constant_contraction_derivative (a : E → Dual E) (V : E → E) {y : E}
    (ha : DifferentiableAt ℝ a y) (hV : DifferentiableAt ℝ V y)
    (c : ℝ) (hC : ∀ᶠ x : E in 𝓝 y, a x (V x) = c) (z : E) :
    a y (fderiv ℝ V y z) + fderiv ℝ a y z (V y) = 0 := by
  have he : (fun _ : E => c) =ᶠ[𝓝 y] (fun x => a x (V x)) :=
    hC.mono fun _ h => h.symm
  have h := ((ha.hasFDerivAt.clm_apply hV.hasFDerivAt).congr_of_eventuallyEq he).unique
    (hasFDerivAt_const c y)
  exact congrArg (fun L : E →L[ℝ] ℝ => L z) h

/-- The true coordinate pullback is constant along an autonomous flow
when α(V) is locally constant and V contracts dα to zero. -/
theorem coordinate_pullback_hasDerivAt_zero (a : E → Dual E) (V : E → E)
    (f : ℝ × D → E) {q : ℝ × D} (hf : ContDiffAt ℝ ∞ f q)
    (ha : DifferentiableAt ℝ a (f q)) (hV : DifferentiableAt ℝ V (f q))
    (hODE : dt f =ᶠ[𝓝 q] fun z => V (f z))
    (c : ℝ) (hC : ∀ᶠ x : E in 𝓝 (f q), a x (V x) = c)
    (hRad : ∀ z, dCoordinate a (f q) (V (f q)) z = 0) (v : D) :
    HasDerivAt (fun s : ℝ => a (f (s,q.2)) (dx f (s,q.2) v)) 0 q.1 := by
  let y := f q
  let η := dx f q v
  have hI : HasDerivAt (fun s : ℝ => (s,q.2)) (1,0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hψ : HasDerivAt (fun s : ℝ => f (s,q.2)) (V y) q.1 :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1 hI).congr_deriv
      hODE.self_of_nhds
  have hJoint : HasFDerivAt (fun p : ℝ × E => V p.2)
      ((fderiv ℝ V y).comp (ContinuousLinearMap.snd ℝ ℝ E)) (q.1,y) :=
    hV.hasFDerivAt.comp (q.1,y) hasFDerivAt_snd
  have hη := spatialVariation_hasDerivAt f (fun p : ℝ × E => V p.2)
    hf hJoint.differentiableAt hODE v
  rw [hJoint.fderiv] at hη
  change HasDerivAt (fun s : ℝ => dx f (s,q.2) v) (fderiv ℝ V y η) q.1 at hη
  have h := (ha.hasFDerivAt.comp_hasDerivAt q.1 hψ).clm_apply hη
  apply h.congr_deriv
  have hc := constant_contraction_derivative a V ha hV c hC η
  have hr := hRad η
  change fderiv ℝ a y (V y) η - fderiv ℝ a y η (V y) = 0 at hr
  change fderiv ℝ a y (V y) η + a y (fderiv ℝ V y η) = 0
  linarith only [hc,hr]

#print axioms coordinate_pullback_hasDerivAt_zero
end CannasHarness.Smooth.Ch11ReebCoordinateConservation
