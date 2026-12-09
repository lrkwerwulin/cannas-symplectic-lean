import CannasHarness.CodexAIGCUnnumbered27CP1DualMoment

/-! §27.3 p.180 b003: the literal diagonal action preserves the
actual Fubini–Study symplectic form, by its two normalized charts. -/
set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27CP1Moment
open Ch15ProjectiveCharts Ch16ProjectiveFSDescent Ch16CP1AffineArea
local notation "X" => Ch15Chart 1
local notation "P" => CP 1
local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "I" => 𝓘(ℝ,X)
local notation "J" => 𝓘(ℝ,C)

private theorem amp (g : Circle) : (g : ℂ).re^2 + (g : ℂ).im^2 = 1 := by
  let q : ℂ := g
  have hq : ‖q‖ = 1 := Circle.norm_coe g
  change q.re^2 + q.im^2 = 1
  simp only [pow_two]
  rw [← Complex.normSq_apply, ← Complex.sq_norm, hq, one_pow]

private def linearRotation (g : Circle) : X →L[ℝ] X :=
  (((g : ℂ) • ContinuousLinearMap.id ℂ X)).restrictScalars ℝ

private theorem affineArea_preserved (g : Circle) :
    Form.pullback (E := X) (F := X) (linearRotation g)
      (fun z : X => affineDensity z • dxWedgeDy) =
        (fun z : X => affineDensity z • dxWedgeDy) := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro w0
  let w : Fin 2 → X := w0
  let L := linearRotation g
  have hderiv : (mfderiv I I L z : X →L[ℝ] X) = L := by
    rw [mfderiv_eq_fderiv, L.fderiv]
  change (affineDensity (L z) • dxWedgeDy) (fun j => (mfderiv I I L z : X →L[ℝ] X) (w j)) =
    (affineDensity z • dxWedgeDy) w
  erw [hderiv]
  have hw : w = ![w 0,w 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hw]
  have hw' : (fun i : Fin 2 => L (![w 0,w 1] i)) = ![L (w 0), L (w 1)] := by
    funext i
    fin_cases i <;> rfl
  erw [hw']
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, dxWedgeDy_apply]
  have hrad (u : X) :
      (((g : ℂ) * u 0).re ^ 2 + ((g : ℂ) * u 0).im ^ 2) =
      (u 0).re ^ 2 + (u 0).im ^ 2 := by
    calc
      _ = ((g : ℂ).re^2 + (g : ℂ).im^2) * ((u 0).re^2 + (u 0).im^2) := by
        simp only [Complex.mul_re,Complex.mul_im]
        ring
      _ = _ := by rw [amp,one_mul]
  have hdens : affineDensity (L z) = affineDensity z := by
    unfold affineDensity
    change (((((g : ℂ) * z 0).re^2 + ((g : ℂ) * z 0).im^2) + 1)^2)⁻¹ = _
    rw [hrad]
  rw [hdens]
  congr 1
  change ((g : ℂ) * (w 0) 0).re * ((g : ℂ) * (w 1) 0).im -
    ((g : ℂ) * (w 0) 0).im * ((g : ℂ) * (w 1) 0).re = _
  calc
    _ = ((g : ℂ).re^2 + (g : ℂ).im^2) *
      (((w 0) 0).re * ((w 1) 0).im - ((w 0) 0).im * ((w 1) 0).re) := by
        simp only [Complex.mul_re,Complex.mul_im]
        ring
    _ = _ := by rw [amp,one_mul]

private theorem chartMem (i : Fin 2) :
    affinePartialHomeomorph i ∈ IsManifold.maximalAtlas I ∞ P :=
  IsManifold.subset_maximalAtlas ⟨i,rfl⟩

private theorem parameterSmooth (i : Fin 2) : ContMDiff I I ∞ (fromAffine i) :=
  contMDiffOn_univ.mp (contMDiffOn_symm_of_mem_maximalAtlas (chartMem i))

private theorem fs_affine (i : Fin 2) :
    Form.pullback (E := X) (F := X) (fromAffine i) projectiveFSForm =
      fun z : X => affineDensity z • dxWedgeDy := by
  rw [projectiveFSForm_pullback_affine]
  funext z
  exact localFSRealForm_one z

private theorem rotation_chart_glue (i : Fin 2) (g h : Circle)
    (hchart : diagonalRotation g ∘ fromAffine i = fromAffine i ∘ linearRotation h) :
    Form.pullback (E := X) (F := X) (fromAffine i)
      (Form.pullback (E := X) (F := X) (diagonalRotation g) projectiveFSForm) =
      Form.pullback (E := X) (F := X) (fromAffine i) projectiveFSForm := by
  have hf : ContMDiff I I ∞ (diagonalRotation g) :=
    diagonalRotation_contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hp := (parameterSmooth i).mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hl : ContMDiff I I ∞ (linearRotation h) := (linearRotation h).contMDiff
  rw [← ch24_formPullback_comp hp (hf.mdifferentiable (by simp)),
    hchart, ch24_formPullback_comp (hl.mdifferentiable (by simp)) hp, fs_affine]
  exact affineArea_preserved h

/-- Pullback agreement on each genuine affine parametrization. -/
theorem diagonalRotation_preservesFS_fromAffine (g : Circle) (i : Fin 2) :
    Form.pullback (E := X) (F := X) (fromAffine i)
      (Form.pullback (E := X) (F := X) (diagonalRotation g) projectiveFSForm) =
      Form.pullback (E := X) (F := X) (fromAffine i) projectiveFSForm := by
  fin_cases i
  · exact rotation_chart_glue 0 g g (funext (diagonalRotation_fromAffine_zero g))
  · exact rotation_chart_glue 1 g g⁻¹ (funext (diagonalRotation_fromAffine_one g))

private theorem preserved_at_lift (g : Circle) (i : Fin 2) (z : X)
    (hs : Function.Surjective (mfderiv I I (fromAffine i) z : X →L[ℝ] X)) :
    (Form.pullback (E := X) (F := X) (diagonalRotation g) projectiveFSForm) (fromAffine i z) =
      projectiveFSForm (fromAffine i z) := by
  apply ContinuousAlternatingMap.ext
  intro v
  let L : X →L[ℝ] X := mfderiv I I (fromAffine i) z
  have hv : ∀ j, ∃ u : X, L u = v j := fun j => hs (v j)
  choose u hu using hv
  have hvec : (⇑L ∘ u) = v := funext hu
  have hw := congrArg (fun T : Form X X 2 => T z u) (diagonalRotation_preservesFS_fromAffine g i)
  let A : X [⋀^Fin 2]→L[ℝ] ℝ := (Form.pullback (E := X) (F := X) (diagonalRotation g) projectiveFSForm) (fromAffine i z)
  let B : X [⋀^Fin 2]→L[ℝ] ℝ := projectiveFSForm (fromAffine i z)
  change A (⇑L ∘ u) = B (⇑L ∘ u) at hw
  change A v = B v
  exact (congrArg A hvec).symm.trans (hw.trans (congrArg B hvec))

/-- Global preservation follows from the genuine charts and tangent lifts. -/
theorem diagonalSmoothAction_isSymplectic :
    diagonalSmoothAction.IsSymplectic projectiveFSSymplecticForm := by
  intro g
  change Form.pullback (E := X) (F := X) (diagonalRotation g) projectiveFSForm = projectiveFSForm
  funext p
  obtain ⟨i,hi⟩ := exists_mem_affineDomain p
  let z := affineCoordinates i p
  have hchart : ContMDiffAt I I ∞ (affineCoordinates i) p :=
    contMDiffAt_of_mem_maximalAtlas (chartMem i) hi
  have hsec : (fromAffine i ∘ affineCoordinates i) =ᶠ[nhds p] id := by
    have hU : IsOpen (affineDomain i) := (affinePartialHomeomorph i).open_source
    filter_upwards [hU.mem_nhds hi] with q hq
    exact fromAffine_affineCoordinates i q hq
  have hs := ch24_surjective_mfderiv_of_localSection
    ((parameterSmooth i).mdifferentiableAt (by simp))
    (hchart.mdifferentiableAt (by simp)) hsec
  have hp : fromAffine i z = p := hsec.eq_of_nhds
  rw [← hp]
  exact preserved_at_lift g i z hs

/-- The full original CP¹ rotation is Hamiltonian with the verified dual map. -/
theorem diagonalSmoothAction_isHamiltonian :
    diagonalSmoothAction.IsHamiltonian projectiveFSSymplecticForm :=
  ⟨diagonalSmoothAction_isSymplectic, diagonalMomentMap, diagonalMomentMap_isMomentMap⟩

end CannasHarness.Smooth.Ch27CP1Moment

#print axioms CannasHarness.Smooth.Ch27CP1Moment.diagonalRotation_preservesFS_fromAffine
#print axioms CannasHarness.Smooth.Ch27CP1Moment.diagonalSmoothAction_isSymplectic
#print axioms CannasHarness.Smooth.Ch27CP1Moment.diagonalSmoothAction_isHamiltonian
