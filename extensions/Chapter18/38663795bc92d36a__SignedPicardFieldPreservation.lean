import CannasHarness.CannasSix.Ch18.TimeParameterizedPicard
import CannasHarness.CodexAIGCChapter10ContactMoserPicardVariation
import Mathlib.Analysis.ODE.Gronwall

/-! Local analytic bridge for Cannas Lemma 18.11. The actual initial
condition derivative of the signed Picard endpoint transports the
second genuine vector field if the coordinate bracket vanishes along
the stored path. This takes the fixed path equation itself, rather
than postulating a variational equation for a time map. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000

noncomputable section
open Set Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch18SignedPicardPreservation

open Ch18TimeParameterizedPicard
open Ch10ContactMoserIntervalPathIntegral Ch10ContactMoserCompactSuperposition
open Ch10ContactMoserSmoothPicardOperator Ch10ContactMoserPicardVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The actual signed path end map at a fixed signed elapsed time
pushes Y forward at the same point, using merely true coordinate
commutation along the path. No transversality or global completeness
is used. -/
theorem signedPicard_carries_commutingVector
    (X : E → E) (hX : ContDiff ℝ ∞ X) (Y : E → E) (t : ℝ)
    {U : Set E} (hU : IsOpen U) (w : E → Path E) (hw : DifferentiableOn ℝ w U)
    (hFixed : ∀ y ∈ U, signedPicard X hX.continuous ((t,y),w y) = w y)
    (x : E) (hx : x ∈ U)
    (hY : ∀ s ∈ UnitInterval, DifferentiableAt ℝ Y (extendPath (w x) s))
    (hBr : ∀ s ∈ UnitInterval,
      fderiv ℝ Y (extendPath (w x) s) (X (extendPath (w x) s)) =
        fderiv ℝ X (extendPath (w x) s) (Y (extendPath (w x) s))) :
    fderiv ℝ (fun y : E => w y oneUnitTime) x (Y x) = Y (w x oneUnitTime) := by
  let V : ℝ × E → E := fun z => t • X z.2
  have hV : ContDiff ℝ 1 V := ((hX.of_le (by simp)).comp contDiff_snd).const_smul t
  have hFE (y : E) (hy : y ∈ U) : picardMap V hV.continuous 0 (y,w y) = w y := by
    have hS : superpose V hV.continuous (timeGraph (w y)) =
        t • superpose X hX.continuous (w y) := by
      ext s
      rfl
    change constPathL (y+0) + integralPathL (superpose V hV.continuous (timeGraph (w y))) = w y
    rw [add_zero,hS,map_smul]
    exact hFixed y hy
  obtain ⟨η,_,hη₀,hηF,hη'⟩ := picard_path_variation_ODE V hV 0 hU w hw hFE hx (Y x)
  let γ := extendPath (w x)
  let A : ℝ → E →L[ℝ] E := fun s => t • fderiv ℝ X (γ s)
  have hγ := signedPicard_eq_implies_ODE X hX.continuous t x (w x) (hFixed x hx)
  have hη (s : ℝ) (hs : s ∈ UnitInterval) :
      HasDerivWithinAt η (A s (η s)) UnitInterval s := by
    let τ : UnitTime := ⟨s,hs⟩
    have he : γ s = w x τ := extendPath_of_mem (w x) hs
    have hZ : HasFDerivAt X (fderiv ℝ X (γ s)) (w x τ) := by
      rw [← he]
      exact (hX.differentiable (by simp) _).hasFDerivAt
    have hV' : HasFDerivAt V (t • ((fderiv ℝ X (γ s)).comp (ContinuousLinearMap.snd ℝ ℝ E)))
        (s,w x τ) := (hZ.comp (s,w x τ) hasFDerivAt_snd).const_smul t
    have hJ := hη' τ
    change HasDerivWithinAt η ((fderiv ℝ V (s,w x τ)) (0,η s)) UnitInterval s at hJ
    rw [hV'.fderiv] at hJ
    exact hJ
  let D : ℝ → E := fun s => η s - Y (γ s)
  have hD (s : ℝ) (hs : s ∈ UnitInterval) : HasDerivWithinAt D (A s (D s)) UnitInterval s := by
    have hC := (hY s hs).hasFDerivAt.comp_hasDerivWithinAt s (hγ.2 s hs)
    have hSub := (hη s hs).sub hC
    have hC' : fderiv ℝ Y (γ s) (t • X (γ s)) = A s (Y (γ s)) := by
      rw [map_smul,hBr s hs]
      rfl
    change HasDerivWithinAt D (A s (η s) - fderiv ℝ Y (γ s) (t • X (γ s))) UnitInterval s at hSub
    rw [hC',← map_sub] at hSub
    exact hSub
  have hD₀ : D 0 = 0 := by
    change η 0 - Y (extendPath (w x) 0) = 0
    rw [hη₀,hγ.1,sub_self]
  have hAC : Continuous A := by
    have hc : ContDiff ℝ 1 X := hX.of_le (by simp)
    exact (hc.continuous_fderiv one_ne_zero |>.comp (extendPath_continuous (w x))).const_smul t
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image (hAC.norm.continuousOn (s := UnitInterval))
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun s hs => (hD s hs).continuousWithinAt)
    (fun s hs => (hD s ⟨hs.1,hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) hD₀
    (fun s hs => (A s).le_opNorm (D s) |>.trans
      (mul_le_mul_of_nonneg_right (hK ⟨s,⟨hs.1,hs.2.le⟩,rfl⟩) (norm_nonneg _)))
  have h1 : D 1 = 0 := hz (1 : ℝ) oneUnitTime.property
  have he : γ 1 = w x oneUnitTime := extendPath_of_mem (w x) oneUnitTime.property
  have hE : η (oneUnitTime : ℝ) = Y (γ 1) := sub_eq_zero.mp h1
  exact (hηF oneUnitTime).symm.trans (hE.trans (congrArg Y he))

end CannasHarness.Smooth.Ch18SignedPicardPreservation
