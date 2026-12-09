import CannasHarness.CodexAIGCUnnumbered29TransitionSmooth
import CannasHarness.CodexAIGCUnnumbered29PhaseJacobian

/-!
# Symplectic compatibility of the actual Delzant vertex charts

Cannas da Silva §29.1. The overlap map is the actual smooth
fill–gauge–retain formula. Its real derivative preserves the literal
standard coordinate two-forms on the entire overlap.
-/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant

open Set Filter Topology CannasHarness.Smooth
open scoped ContDiff

variable {n d : ℕ}

/-- The actual chosen vertex moment parameter is smooth: it is the inverse
linear pairing applied to the retained polynomial moment coordinates. -/
theorem ch29SliceMomentPoint_smooth (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) :
    ContDiff ℝ ∞ (ch29SliceMomentPoint v bounds face b hb) := by
  let e := LinearEquiv.ofBijective (ch29VertexNormalPairing v face)
    (ch29VertexNormalPairing_bijective v face b hb)
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ⟨e.symm.toLinearMap, e.symm.toLinearMap.continuous_of_finiteDimensional⟩
  let y (w : Fin n → ℂ) (i : Fin n) := bounds (face i) - Real.pi * ‖w i‖ ^ 2
  have hmap : ch29SliceMomentPoint v bounds face b hb = L ∘ y := by
    funext w
    apply e.injective
    have h₀ : e (L (y w)) = y w := e.apply_symm_apply _
    rw [Function.comp_apply, h₀]
    funext i
    exact ch29SliceMomentPoint_spec v bounds face b hb w i
  have hy : ContDiff ℝ ∞ y := by
    apply contDiff_pi.mpr
    intro i
    let P : (Fin n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
    have hr : ContDiff ℝ ∞ (fun w : Fin n → ℂ ↦ (w i).re) :=
      Complex.reCLM.contDiff.comp P.contDiff
    have hi : ContDiff ℝ ∞ (fun w : Fin n → ℂ ↦ (w i).im) :=
      Complex.imCLM.contDiff.comp P.contDiff
    simp only [y, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    exact contDiff_const.sub (contDiff_const.mul ((hr.mul hr).add (hi.mul hi)))
  rw [hmap]
  exact L.contDiff.comp hy

variable (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (f g : Fin n ↪ Fin d) (b c : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (f i) = b i) (hc : ∀ i, v (g i) = c i)

/-- The explicit transition lands in the actual target domain, and filling
its coordinates gives exactly the phase-normalized source fill. -/
theorem ch29TransitionFormula_fill_eq_gauge (w : Fin n → ℂ)
    (hw : w ∈ ch29TransitionDomain v bounds f g b hb) :
    ch29TransitionFormula v bounds f g b c hb w ∈ ch29SliceCoordinateDomain v bounds g c hc ∧
    ch29FillSlice v bounds g c hc (ch29TransitionFormula v bounds f g b c hb w) =
      diagonalAction (ch29ExplicitGauge v g c (ch29FillSlice v bounds f b hb w))
        (ch29FillSlice v bounds f b hb w) := by
  let z := ch29FillSlice v bounds f b hb w
  let a := ch29ExplicitGauge v g c z
  have hn := ch29ExplicitGauge_normalizes v g c hc z hw.2
  have hlev : diagonalAction a z ∈ zeroLevel v bounds :=
    (ch29DiagonalAction_preserves_zeroLevel v bounds a z).mpr
      (ch29FillSlice_positiveLevel v bounds f b hb w hw.1).1
  have hpos : ∀ j ∉ range g, ∃ r : ℝ, 0 < r ∧ diagonalAction a z j = (r : ℂ) :=
    fun j hj ↦ ⟨‖z j‖, norm_pos_iff.mpr (hw.2 j hj), hn.2 j hj⟩
  exact ch29FillSlice_reconstruct v bounds g c hc (diagonalAction a z) hlev hpos

include hc in
/-- The transition between the actual Delzant vertex charts is symplectic on
its entire open overlap, with the literal standard coordinate forms on both
charts. No smooth atlas or global two-form need be assumed. -/
theorem ch29TransitionFormula_preserves_stdForm (w : Fin n → ℂ)
    (hw : w ∈ ch29TransitionDomain v bounds f g b hb) :
    (delzantCoordinateStdForm (Fin n)).compContinuousLinearMap
      (fderiv ℝ (ch29TransitionFormula v bounds f g b c hb) w) =
      delzantCoordinateStdForm (Fin n) := by
  let U := ch29TransitionDomain v bounds f g b hb
  let A := ch29FillSlice v bounds f b hb
  let B := ch29FillSlice v bounds g c hc
  let T := ch29TransitionFormula v bounds f g b c hb
  let a := ch29ExplicitGauge v g c ∘ A
  let x := ch29SliceMomentPoint v bounds f b hb
  let G := fun q ↦ diagonalAction (a q) (A q)
  have hU : U ∈ 𝓝 w := (ch29TransitionDomain_isOpen v bounds f g b hb).mem_nhds hw
  have hsrc := ch29FillSlice_smoothOn_and_pullback v bounds f b hb
  have htgt := ch29FillSlice_smoothOn_and_pullback v bounds g c hc
  have hA : ContDiffOn ℝ ∞ A U := hsrc.1.mono (fun _ h ↦ h.1)
  have hdA : DifferentiableAt ℝ A w := ((hA w hw).contDiffAt hU).differentiableAt (by simp)
  have hda (i : Fin d) : DifferentiableAt ℝ (fun q ↦ (a q i : ℂ)) w := by
    have hs : ContDiffOn ℝ ∞ (fun q ↦ (a q i : ℂ)) U :=
      ((contDiffOn_pi.mp (ch29ExplicitGauge_smooth v g c)) i).comp hA (fun _ h ↦ h.2)
    exact ((hs w hw).contDiffAt hU).differentiableAt (by simp)
  have hk : ∀ᶠ q in 𝓝 w, torusProjection v (a q) = 1 := by
    filter_upwards [hU] with q hq
    exact (ch29ExplicitGauge_normalizes v g c hc (A q) hq.2).1
  have hm : ambientMoment bounds ∘ A =ᶠ[𝓝 w] dualProjection v ∘ x := by
    filter_upwards [hU] with q hq
    exact ch29FillSlice_ambientMoment v bounds f b hb q hq.1
  have hω := ch29KernelPhase_stdForm_pullback_of_factorization v bounds a A x w hda hdA
    ((ch29SliceMomentPoint_smooth v bounds f b hb).contDiffAt.differentiableAt (by simp)) hk hm
  have hG : B ∘ T =ᶠ[𝓝 w] G := by
    filter_upwards [hU] with q hq
    exact (ch29TransitionFormula_fill_eq_gauge v bounds f g b c hb hc q hq).2
  have hwT : T w ∈ ch29SliceCoordinateDomain v bounds g c hc :=
    (ch29TransitionFormula_fill_eq_gauge v bounds f g b c hb hc w hw).1
  have hdT : DifferentiableAt ℝ T w :=
    (((ch29TransitionFormula_smoothOn v bounds f g b c hb) w hw).contDiffAt hU).differentiableAt
      (by simp)
  have hdB : DifferentiableAt ℝ B (T w) :=
    ((htgt.1 _ hwT).contDiffAt
      ((ch29SliceCoordinateDomain_isOpen v bounds g c hc).mem_nhds hwT)).differentiableAt
      (by simp)
  have hchain := (fderiv_comp w hdB hdT).symm.trans hG.fderiv_eq
  have hs : (delzantCoordinateStdForm (Fin d)).compContinuousLinearMap (fderiv ℝ A w) =
      delzantCoordinateStdForm (Fin n) := hsrc.2 _ hw.1
  have ht : (delzantCoordinateStdForm (Fin d)).compContinuousLinearMap (fderiv ℝ B (T w)) =
      delzantCoordinateStdForm (Fin n) := htgt.2 _ hwT
  change (delzantCoordinateStdForm (Fin n)).compContinuousLinearMap (fderiv ℝ T w) = _
  conv_lhs => rw [← ht]
  calc
    _ = (delzantCoordinateStdForm (Fin d)).compContinuousLinearMap
        ((fderiv ℝ B (T w)).comp (fderiv ℝ T w)) := by ext u; rfl
    _ = _ := by rw [hchain]; exact hω.trans hs

#print axioms ch29SliceMomentPoint_smooth
#print axioms ch29TransitionFormula_fill_eq_gauge
#print axioms ch29TransitionFormula_preserves_stdForm

end CannasHarness.Delzant
