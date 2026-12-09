import CannasHarness.CodexAIGCChapter27CP2LocalFS
import CannasHarness.CodexAIGCUnnumbered27CP1DualMoment

/-! §27.3 PDF180:b004: canonical torus dual moment and exact FS preservation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff Topology Matrix ComplexConjugate
open Set Filter
namespace CannasHarness.Smooth.Ch27CP2Moment
open Ch15ProjectiveCharts Ch16ProjectiveFSDescent Ch16LocalFSKahler Ch16LocalFSPositivity
local notation "X" => Ch15Chart 2
local notation "P" => CP 2
local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "D" => C × C
local notation "I" => 𝓘(ℝ,X)
local notation "J" => 𝓘(ℝ,C)
local notation "T" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)

local instance cp2ProductTorusCharted : ChartedSpace D PhaseTorus :=
  prodChartedSpace C Circle C Circle

private theorem torusModel_eq : T = ((J).prod J) := modelWithCornersSelf_prod

local instance cp2ProductTorusManifold : IsManifold T ∞ PhaseTorus := by
  rw [torusModel_eq]
  change IsManifold ((J).prod J) ∞ (Circle × Circle)
  letI cp2ProductAnalytic : IsManifold ((J).prod J) ω (Circle × Circle) :=
    IsManifold.prod Circle Circle
  exact @IsManifold.of_le ℝ _ D _ _ (ModelProd C C) _ ((J).prod J)
    (Circle × Circle) _ _ ∞ ω le_top cp2ProductAnalytic

/-- The native project action, with the actual product torus atlas. -/
def cp2SmoothAction : SmoothAction D PhaseTorus X P where
  action := rotate
  one := rotate_one
  mul := rotate_mul
  smooth := by
    rw [torusModel_eq]
    exact rotate_contMDiff

private def quotientPhase (i : Fin 3) (g : PhaseTorus) (j : Fin 2) : Circle :=
  phase g (i.succAbove j) / phase g i

private def affineLinear (i : Fin 3) (g : PhaseTorus) : X →ₗ[ℂ] X where
  toFun := affineRotate i g
  map_add' z w := by
    ext j
    change (quotientPhase i g j : ℂ) * (z j + w j) =
      (quotientPhase i g j : ℂ) * z j + (quotientPhase i g j : ℂ) * w j
    exact mul_add _ _ _
  map_smul' r z := by
    ext j
    change (quotientPhase i g j : ℂ) * (r * z j) = r * ((quotientPhase i g j : ℂ) * z j)
    exact mul_left_comm _ _ _

private def affineRotationCLM (i : Fin 3) (g : PhaseTorus) : X →L[ℝ] X :=
  (affineLinear i g).toContinuousLinearMap.restrictScalars ℝ

private theorem affineRotationCLM_apply (i : Fin 3) (g : PhaseTorus) (z : X) (j : Fin 2) :
    affineRotationCLM i g z j = (quotientPhase i g j : ℂ) * z j := rfl

private theorem affineRotation_inner (i : Fin 3) (g : PhaseTorus) (z u : X) :
    inner ℂ (affineRotationCLM i g z) (affineRotationCLM i g u) = inner ℂ z u := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  change (affineRotationCLM i g u j) * conj (affineRotationCLM i g z j) = u j * conj (z j)
  rw [affineRotationCLM_apply,affineRotationCLM_apply,map_mul]
  let c : Circle := quotientPhase i g j
  change ((c : ℂ) * u j) * (conj (c : ℂ) * conj (z j)) = _
  have hc : (c : ℂ) * conj (c : ℂ) = 1 := by
    rw [Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]
  calc
    _ = ((c : ℂ) * conj (c : ℂ)) * (u j * conj (z j)) := by ring
    _ = _ := by rw [hc,one_mul]

private theorem affineRotation_den (i : Fin 3) (g : PhaseTorus) (z : X) :
    den (affineRotationCLM i g z) = den z := by
  unfold den
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ) (x := z),
    affineRotation_inner]

private theorem affineRotation_pair (i : Fin 3) (g : PhaseTorus) (z a b : X) :
    localFSRealForm (affineRotationCLM i g z)
      ![affineRotationCLM i g a,affineRotationCLM i g b] = localFSRealForm z ![a,b] := by
  change (Ch16FubiniStudyOverlap.localFSForm (affineRotationCLM i g z)
      ![affineRotationCLM i g a,affineRotationCLM i g b]).re =
    (Ch16FubiniStudyOverlap.localFSForm z ![a,b]).re
  rw [localFSForm_pair,localFSForm_pair]
  unfold hermitianKernel
  simp only [affineRotation_inner,affineRotation_den]

set_option backward.isDefEq.respectTransparency false in
private theorem affineRotation_preserves (i : Fin 3) (g : PhaseTorus) :
    Form.pullback (E := X) (F := X) (affineRotationCLM i g) localFSRealForm = localFSRealForm := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  let L := affineRotationCLM i g
  have h : (mfderiv I I L z : X →L[ℝ] X) = L := by rw [mfderiv_eq_fderiv,L.fderiv]
  change localFSRealForm (L z) (fun j => (mfderiv I I L z : X →L[ℝ] X) (v j)) = _
  rw [h]
  let vv : Fin 2 → X := v
  change localFSRealForm (L z) (fun j => L (vv j)) = localFSRealForm z vv
  have hv : vv = ![vv 0,vv 1] := by funext j; fin_cases j <;> rfl
  have hw : (fun j => L (vv j)) = ![L (vv 0),L (vv 1)] := by funext j; fin_cases j <;> rfl
  rw [hw,affineRotation_pair,← hv]

private theorem cp2Affine_memAtlas (i : Fin 3) :
    affinePartialHomeomorph i ∈ IsManifold.maximalAtlas I ∞ P :=
  IsManifold.subset_maximalAtlas ⟨i,rfl⟩

private theorem cp2Param_smooth (i : Fin 3) : ContMDiff I I ∞ (fromAffine i) :=
  contMDiffOn_univ.mp (contMDiffOn_symm_of_mem_maximalAtlas (cp2Affine_memAtlas i))


private theorem cp2Rotate_affine_preserves (g : PhaseTorus) (i : Fin 3) :
    Form.pullback (E := X) (F := X) (fromAffine i)
      (Form.pullback (E := X) (F := X) (rotate g) projectiveFSForm) =
      Form.pullback (E := X) (F := X) (fromAffine i) projectiveFSForm := by
  have hf : ContMDiff I I ∞ (rotate g) :=
    cp2SmoothAction.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hp := (cp2Param_smooth i).mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  let L := affineRotationCLM i g
  have hl : ContMDiff I I ∞ L := L.contMDiff
  have hchart : rotate g ∘ fromAffine i = fromAffine i ∘ L :=
    funext (rotate_fromAffine i g)
  rw [← ch24_formPullback_comp hp (hf.mdifferentiable (by simp)),
    hchart,ch24_formPullback_comp (hl.mdifferentiable (by simp)) hp, projectiveFSForm_pullback_affine]
  exact affineRotation_preserves i g

private theorem preserved_at_lift (g : PhaseTorus) (i : Fin 3) (z : X)
    (hs : Function.Surjective (mfderiv I I (fromAffine i) z : X →L[ℝ] X)) :
    (Form.pullback (E := X) (F := X) (rotate g) projectiveFSForm) (fromAffine i z) =
      projectiveFSForm (fromAffine i z) := by
  apply ContinuousAlternatingMap.ext
  intro v
  let L : X →L[ℝ] X := mfderiv I I (fromAffine i) z
  have hv : ∀ j, ∃ u : X, L u = v j := fun j => hs (v j)
  choose u hu using hv
  have hvec : (⇑L ∘ u) = v := funext hu
  have hw := congrArg (fun A : Form X X 2 => A z u) (cp2Rotate_affine_preserves g i)
  let A : X [⋀^Fin 2]→L[ℝ] ℝ := (Form.pullback (E := X) (F := X) (rotate g) projectiveFSForm) (fromAffine i z)
  let B : X [⋀^Fin 2]→L[ℝ] ℝ := projectiveFSForm (fromAffine i z)
  change A (⇑L ∘ u) = B (⇑L ∘ u) at hw
  change A v = B v
  exact (congrArg A hvec).symm.trans (hw.trans (congrArg B hvec))

/-- Global preservation follows from the genuine charts and tangent lifts. -/
theorem cp2SmoothAction_isSymplectic :
    cp2SmoothAction.IsSymplectic projectiveFSSymplecticForm := by
  intro g
  change Form.pullback (E := X) (F := X) (rotate g) projectiveFSForm = projectiveFSForm
  funext p
  obtain ⟨i,hi⟩ := exists_mem_affineDomain p
  let z := affineCoordinates i p
  have hchart : ContMDiffAt I I ∞ (affineCoordinates i) p :=
    contMDiffAt_of_mem_maximalAtlas (cp2Affine_memAtlas i) hi
  have hsec : (fromAffine i ∘ affineCoordinates i) =ᶠ[nhds p] id := by
    have hU : IsOpen (affineDomain i) := (affinePartialHomeomorph i).open_source
    filter_upwards [hU.mem_nhds hi] with q hq
    exact fromAffine_affineCoordinates i q hq
  have hs := ch24_surjective_mfderiv_of_localSection
    ((cp2Param_smooth i).mdifferentiableAt (by simp))
    (hchart.mdifferentiableAt (by simp)) hsec
  have hp : fromAffine i z = p := hsec.eq_of_nhds
  rw [← hp]
  exact preserved_at_lift g i z hs



open Ch27CP1Moment (unitAngularCovector cp1CircleGenerator unitAngularCovector_apply_generator)

private theorem circleAngular_expand (Y : C) :
    unitAngularCovector Y • cp1CircleGenerator = Y := by
  have hsurj : Function.Surjective unitAngularCovector := by
    intro t
    refine ⟨t • cp1CircleGenerator,?_⟩
    rw [map_smul,unitAngularCovector_apply_generator,smul_eq_mul,mul_one]
  have hinj : Function.Injective unitAngularCovector :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_euclideanSpace_fin, Module.finrank_self])).2 hsurj
  apply hinj
  rw [map_smul,unitAngularCovector_apply_generator,smul_eq_mul,mul_one]

set_option backward.isDefEq.respectTransparency false in
private theorem circleScaled_mfderiv (r : ℝ) :
    (mfderiv IR J (fun t : ℝ => Circle.exp (t*r)) 0 (1 : ℝ) : C) =
      r • cp1CircleGenerator := by
  let f : ℝ → ℝ := fun t => t*r
  have hf : HasDerivAt f r 0 := by
    simpa [f] using (hasDerivAt_id (0 : ℝ)).mul_const r
  have he : MDifferentiableAt IR J Circle.exp (f 0) :=
    (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)
  have h := mfderiv_comp (0 : ℝ) he
    (mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt)
  rw [show f 0 = 0 by simp [f],mfderiv_eq_fderiv,hf.hasFDerivAt.fderiv] at h
  let A : ℝ →L[ℝ] C := mfderiv IR J (Circle.exp ∘ f) 0
  let B : ℝ →L[ℝ] C := mfderiv IR J Circle.exp 0
  change A = B.comp (ContinuousLinearMap.toSpanSingleton ℝ r) at h
  change A 1 = r • B 1
  rw [h, ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul]
  have hr : r • (1 : ℝ) = r := mul_one r
  rw [← map_smul,hr]

private theorem torusAngle_mfderiv (r : ℝ × ℝ) :
    (mfderiv IR T (angularTorusCurve r) 0 (1 : ℝ) : D) =
      (r.1 • cp1CircleGenerator,r.2 • cp1CircleGenerator) := by
  let f (a : ℝ) (t : ℝ) := Circle.exp (t*a)
  have hf (a : ℝ) : ContMDiff IR J ∞ (f a) :=
    contMDiff_circleExp.comp ((contDiff_id.mul contDiff_const : ContDiff ℝ ∞ (fun t : ℝ => t*a)).contMDiff)
  have h := mfderiv_prodMk ((hf r.1).mdifferentiableAt (x := (0 : ℝ)) (by simp))
    ((hf r.2).mdifferentiableAt (x := (0 : ℝ)) (by simp))
  have h1 := DFunLike.congr_fun h (1 : ℝ)
  change (mfderiv IR ((J).prod J) (angularTorusCurve r) 0 (1 : ℝ) : D) =
    ((mfderiv IR J (f r.1) 0 (1 : ℝ) : C), (mfderiv IR J (f r.2) 0 (1 : ℝ) : C)) at h1
  rw [← torusModel_eq] at h1
  have hA := circleScaled_mfderiv r.1
  have hB := circleScaled_mfderiv r.2
  change (mfderiv IR J (f r.1) 0 (1 : ℝ) : C) = _ at hA
  change (mfderiv IR J (f r.2) 0 (1 : ℝ) : C) = _ at hB
  erw [hA,hB] at h1
  exact h1

private theorem angularTorusCurve_smooth (r : ℝ × ℝ) :
    ContMDiff IR T ∞ (angularTorusCurve r) := by
  rw [torusModel_eq]
  exact (contMDiff_circleExp.comp
    ((contDiff_id.mul contDiff_const : ContDiff ℝ ∞ (fun t : ℝ => t*r.1)).contMDiff)).prodMk
    (contMDiff_circleExp.comp
      ((contDiff_id.mul contDiff_const : ContDiff ℝ ∞ (fun t : ℝ => t*r.2)).contMDiff))

set_option backward.isDefEq.respectTransparency false in
private theorem fundamental_equals_orbit (Y : TangentSpace T (1 : PhaseTorus)) (p : P) :
    cp2SmoothAction.fundamental Y p =
      orbitAngularVelocity (unitAngularCovector Y.1,unitAngularCovector Y.2) p := by
  let r := (unitAngularCovector Y.1, unitAngularCovector Y.2)
  let f : PhaseTorus → P := fun g => rotate g p
  have hf : ContMDiff T I ∞ f :=
    cp2SmoothAction.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have he : angularTorusCurve r 0 = (1 : PhaseTorus) := by
    change (Circle.exp (0*r.1),Circle.exp (0*r.2)) = _
    simp
  have h := mfderiv_comp (0 : ℝ) (hf.mdifferentiableAt
    (x := angularTorusCurve r 0) (by simp)) ((angularTorusCurve_smooth r).mdifferentiableAt (by simp))
  rw [he] at h
  have h1 := DFunLike.congr_fun h (1 : ℝ)
  change orbitAngularVelocity r p =
    (mfderiv T I f 1 : D →L[ℝ] X) (mfderiv IR T (angularTorusCurve r) 0 (1 : ℝ)) at h1
  have h2 : (mfderiv IR T (angularTorusCurve r) 0 (1 : ℝ) : D) = Y := by
    rw [torusAngle_mfderiv]
    exact Prod.ext (circleAngular_expand _) (circleAngular_expand _)
  rw [h2] at h1
  exact h1.symm

private def angularCovectorFirst : D →L[ℝ] ℝ :=
  unitAngularCovector.comp (ContinuousLinearMap.fst ℝ C C)
private def angularCovectorSecond : D →L[ℝ] ℝ :=
  unitAngularCovector.comp (ContinuousLinearMap.snd ℝ C C)

/-- Actual Lie-dual map with the printed coordinates in radian units. -/
def cp2MomentMap (p : P) : D →L[ℝ] ℝ :=
  (momentCoordinates p).1 • angularCovectorFirst + (momentCoordinates p).2 • angularCovectorSecond

theorem cp2MomentMap_evaluate (p : P) (Y : D) :
    cp2MomentMap p Y = weightedMoment (unitAngularCovector Y.1,unitAngularCovector Y.2) p := by
  change (momentCoordinates p).1 * unitAngularCovector Y.1 +
    (momentCoordinates p).2 * unitAngularCovector Y.2 = _
  unfold weightedMoment
  ring

/-- In the two actual unit-radian tangents, the dual map evaluates to
exactly the printed pair, so the verified triangle uses these coordinates. -/
theorem cp2MomentMap_angular_coordinates (p : P) :
    (cp2MomentMap p (cp1CircleGenerator,0),
      cp2MomentMap p (0,cp1CircleGenerator)) = momentCoordinates p := by
  rw [cp2MomentMap_evaluate,cp2MomentMap_evaluate]
  simp [weightedMoment,unitAngularCovector_apply_generator]


private theorem cp2Adjoint_identity (g : PhaseTorus) (Y : D) :
    adjointAtOne (G := PhaseTorus) g Y = Y := by
  have h : (fun q : PhaseTorus => g * q * g⁻¹) = id := by
    funext q
    change g * q * g⁻¹ = q
    rw [mul_comm g q,mul_assoc,mul_inv_cancel,mul_one]
  unfold adjointAtOne
  rw [h,mfderiv_id]
  rfl

/-- The literal project moment-map predicate, for every product Lie input.
The coadjoint action is genuinely trivial by abelianness. -/
theorem cp2MomentMap_isMomentMap :
    IsMomentMap cp2SmoothAction projectiveFSSymplecticForm cp2MomentMap := by
  constructor
  · let L : (ℝ × ℝ) →L[ℝ] (D →L[ℝ] ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight angularCovectorFirst +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight angularCovectorSecond
    exact L.contMDiff.comp momentCoordinates_contMDiff
  · intro Y p v
    have he : (fun q => cp2MomentMap q Y) =
        weightedMoment (unitAngularCovector Y.1,unitAngularCovector Y.2) :=
      funext fun q => cp2MomentMap_evaluate q Y
    rw [he,fundamental_equals_orbit]
    exact weightedMoment_intrinsic_orbitDifferential _ _ _
  · intro g p Y
    rw [cp2Adjoint_identity]
    change cp2MomentMap (rotate g p) Y = cp2MomentMap p Y
    unfold cp2MomentMap
    rw [momentCoordinates_rotate]

theorem cp2SmoothAction_isHamiltonian :
    cp2SmoothAction.IsHamiltonian projectiveFSSymplecticForm :=
  ⟨cp2SmoothAction_isSymplectic,cp2MomentMap,cp2MomentMap_isMomentMap⟩

#print axioms cp2SmoothAction
#print axioms cp2SmoothAction_isSymplectic
#print axioms cp2MomentMap_angular_coordinates
#print axioms cp2MomentMap_isMomentMap
#print axioms cp2SmoothAction_isHamiltonian
end CannasHarness.Smooth.Ch27CP2Moment
