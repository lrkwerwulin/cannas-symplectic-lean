import CannasHarness.CodexAIGCChapter30SphereCylinderChart
import CannasHarness.CodexAIGCUnnumbered16CP1SphereArea
import Mathlib.MeasureTheory.Function.Jacobian

/-! §30.1, author PDF 200 / printed 192, b006: analytic support
for the actual round sphere area measure. -/
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Metric Filter MeasureTheory
namespace CannasHarness.Smooth.Ch21SphereRotation
open Ch18Pendulum Ch15CP1Sphere Ch16CP1SphereArea
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩
local notation "IC" => 𝓘(ℝ,ℂ)

private theorem cart_coord (w : SphereAmbient) :
    toCartesian w 0 = (WithLp.ofLp w).1.re ∧
    toCartesian w 1 = (WithLp.ofLp w).1.im ∧
    toCartesian w 2 = (WithLp.ofLp w).2 := by
  have h0 : (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm 0 = Sum.inl 0 := by decide
  have h1 : (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm 1 = Sum.inl 1 := by decide
  have h2 : (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm 2 = Sum.inr 0 := by decide
  simp [toCartesian, OrthonormalBasis.repr_apply_apply, h0, h1, h2]

/-- Oriented inverse stereographic parametrization of the literal sphere. -/
def sphereStereoNorth (z : ℂ) : Sphere :=
  sphereCartesianDiffeomorph (orientedNorthChart z)

private theorem stereo_ambient_eq (z : ℂ) :
    (sphereStereoNorth z).val = toCartesian (orientedNorthAmbient z) := by
  change toCartesian (orientedNorthChart z).val = _
  rw [orientedNorthChart_ambient]

private theorem stereo_north_ambient_smooth : ContDiff ℝ ∞ orientedNorthAmbient := by
  unfold orientedNorthAmbient
  let d : ℂ → ℝ := fun z => z.re^2 + z.im^2 + 1
  have h : ContDiff ℝ ∞ d :=
    ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).add contDiff_const
  have hn (z : ℂ) : d z ≠ 0 := by dsimp [d]; positivity
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.contDiff.comp
  refine (((contDiff_const.div h hn).smul contDiff_id).neg).prodMk ?_
  exact ((contDiff_const.sub (Complex.reCLM.contDiff.pow 2)).sub
    (Complex.imCLM.contDiff.pow 2)).div h hn

theorem sphereStereoNorth_smooth : ContMDiff IC (𝓡 2) ∞ sphereStereoNorth := by
  have h := toCartesian.contDiff.comp stereo_north_ambient_smooth
  have h' : ContDiff ℝ ∞ (fun z => (sphereStereoNorth z).val) := by
    rw [show (fun z => (sphereStereoNorth z).val) = toCartesian ∘ orientedNorthAmbient from
      funext stereo_ambient_eq]
    exact h
  exact h'.contMDiff.codRestrict_sphere (fun z => (sphereStereoNorth z).property)

private theorem cart_preserves_area (p u v : SphereAmbient) :
    let c := toCartesian
    c p 0 * (c u 1*c v 2-c u 2*c v 1) +
    c p 1 * (c u 2*c v 0-c u 0*c v 2) +
    c p 2 * (c u 0*c v 1-c u 1*c v 0) = ambientArea p ![u,v] := by
  rw [ambientArea_eval]
  dsimp only
  obtain ⟨hp₀,hp₁,hp₂⟩ := cart_coord p
  obtain ⟨hu₀,hu₁,hu₂⟩ := cart_coord u
  obtain ⟨hv₀,hv₁,hv₂⟩ := cart_coord v
  rw [hp₀,hp₁,hp₂,hu₀,hu₁,hu₂,hv₀,hv₁,hv₂]
  rfl

private theorem stereo_deriv (z u : ℂ) :
    spherePush (sphereStereoNorth z) (mfderiv IC (𝓡 2) sphereStereoNorth z u) =
    toCartesian (fderiv ℝ orientedNorthAmbient z u) := by
  have hs := sphereStereoNorth_smooth.mdifferentiableAt (by simp) (x := z)
  have hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Ambient) (fun x : Sphere => x.val) (sphereStereoNorth z) :=
    contMDiff_coe_sphere.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have H := mfderiv_comp z hc hs
  rw [mfderiv_eq_fderiv] at H
  have hf : ((fun x : Sphere => x.val) ∘ sphereStereoNorth) =
      toCartesian ∘ orientedNorthAmbient := funext stereo_ambient_eq
  rw [hf, fderiv_comp z toCartesian.differentiableAt
    (stereo_north_ambient_smooth.differentiable (by simp) z), toCartesian.fderiv] at H
  exact (DFunLike.congr_fun H u).symm

/-- Signed pullback of the very same round symplectic form as in V393–394. -/
theorem sphereStereoNorth_pullback (z u v : ℂ) :
    sphereRoundSymplectic.form.eval₂ (sphereStereoNorth z)
      (mfderiv IC (𝓡 2) sphereStereoNorth z u)
      (mfderiv IC (𝓡 2) sphereStereoNorth z v) =
    (4 / (z.re^2 + z.im^2 + 1)^2) * (u.re * v.im - u.im * v.re) := by
  change Form.eval₂ sphereRoundForm _ _ _ = _
  rw [sphereRoundForm_eval]
  unfold roundArea
  dsimp only
  rw [stereo_deriv, stereo_deriv, stereo_ambient_eq, cart_preserves_area]
  rw [div_eq_mul_inv]
  exact orientedNorthAmbient_area z u v

def sphereStereoNorthDensity (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal |sphereRoundSymplectic.form.eval₂ (sphereStereoNorth z)
    (mfderiv IC (𝓡 2) sphereStereoNorth z (1 : ℂ))
    (mfderiv IC (𝓡 2) sphereStereoNorth z Complex.I)|

theorem sphereStereoNorthDensity_eq (z : ℂ) :
    sphereStereoNorthDensity z = ENNReal.ofReal (4 / (z.re^2 + z.im^2 + 1)^2) := by
  unfold sphereStereoNorthDensity
  rw [sphereStereoNorth_pullback]
  simp [abs_of_nonneg (by positivity : 0 ≤ 4 / (z.re^2 + z.im^2 + 1)^2)]


local notation "IP" => 𝓘(ℝ,ℝ × ℝ)

/-- Transition to genuine angle-height coordinates on the actual chart overlap. -/
def sphereStereoToAngle (p : ℝ × ℝ) : ℝ × ℝ :=
  sphereAngleHeightChart.symm (sphereStereoNorth (Complex.equivRealProdCLM.symm p))

def sphereStereoAngleDomain : Set (ℝ × ℝ) :=
  (sphereStereoNorth ∘ Complex.equivRealProdCLM.symm) ⁻¹' sphereAngleHeightOpen

theorem sphereStereoAngleDomain_open : IsOpen sphereStereoAngleDomain :=
  sphereAngleHeightOpen_isOpen.preimage
    (sphereStereoNorth_smooth.continuous.comp Complex.equivRealProdCLM.symm.continuous)

private theorem stereoToAngle_deriv (p : ℝ × ℝ) (hp : p ∈ sphereStereoAngleDomain) :
    let z := Complex.equivRealProdCLM.symm p
    let q := sphereStereoToAngle p
    let F := fderiv ℝ sphereStereoToAngle p
    ∀ w : ℝ × ℝ, mfderiv IP (𝓡 2) sphereCylinder q (F w) =
      mfderiv IC (𝓡 2) sphereStereoNorth z (Complex.equivRealProdCLM.symm w) := by
  let e := Complex.equivRealProdCLM.symm
  let T := sphereStereoNorth ∘ e
  let s := sphereAngleHeightChart
  have hp' : T p ∈ s.target := hp
  have hT : ContMDiff IP (𝓡 2) ∞ T :=
    sphereStereoNorth_smooth.comp e.contDiff.contMDiff
  have hA : ContMDiffAt IP IP ∞ sphereStereoToAngle p :=
    (sphereAngleHeightInv_contMDiffAt _ hp).comp p hT.contMDiffAt
  have hB : ContMDiffAt IP (𝓡 2) ∞ sphereCylinder (sphereStereoToAngle p) :=
    sphereCylinder_contMDiffAt _ (s.map_target hp').2
  have heq : sphereCylinder ∘ sphereStereoToAngle =ᶠ[𝓝 p] T := by
    filter_upwards [sphereStereoAngleDomain_open.mem_nhds hp] with x hx
    exact s.right_inv hx
  have hD := mfderiv_comp p (hB.mdifferentiableAt (by simp)) (hA.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, heq.mfderiv_eq] at hD
  have hD' := mfderiv_comp p (sphereStereoNorth_smooth.mdifferentiableAt (by simp) (x := e p))
    e.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,e.fderiv] at hD'
  dsimp only
  intro w
  exact (DFunLike.congr_fun hD w).symm.trans (DFunLike.congr_fun hD' w)

private theorem det_prod (F : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    LinearMap.det F.toLinearMap =
      (F (1,0)).1 * (F (0,1)).2 - (F (1,0)).2 * (F (0,1)).1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd, mul_comm]

theorem sphereStereoToAngle_det (p : ℝ × ℝ) (hp : p ∈ sphereStereoAngleDomain) :
    LinearMap.det (fderiv ℝ sphereStereoToAngle p).toLinearMap =
      4 / (p.1^2 + p.2^2 + 1)^2 := by
  let e := Complex.equivRealProdCLM.symm
  let z := e p
  let q := sphereStereoToAngle p
  let s := sphereAngleHeightChart
  have qh : q.2 ∈ Ioo (-1:ℝ) 1 := (s.map_target hp).2
  have he : sphereCylinder q = sphereStereoNorth z := s.right_inv hp
  let F := fderiv ℝ sphereStereoToAngle p
  have h := sphereCylinder_roundArea_pullback q qh (F (1,0)) (F (0,1))
  rw [stereoToAngle_deriv p hp (1,0), stereoToAngle_deriv p hp (0,1)] at h
  -- Transport in the dependent tangent spaces (both have the same fixed model).
  change Form.eval₂ sphereRoundForm (sphereCylinder q) _ _ = _ at h
  change LinearMap.det F.toLinearMap = _
  rw [det_prod,← h]
  rw [he]
  change sphereRoundSymplectic.form.eval₂ (sphereStereoNorth z)
    (mfderiv IC (𝓡 2) sphereStereoNorth z (e (1,0)))
    (mfderiv IC (𝓡 2) sphereStereoNorth z (e (0,1))) = _
  rw [sphereStereoNorth_pullback]
  simp [z,e,Complex.equivRealProdCLM_symm_apply]


open Ch15ProjectiveCharts Ch16CP1GlobalArea

private def stereoPole : Sphere := sphereCartesianDiffeomorph (-north)

private theorem stereoNorth_projective (z : ℂ) :
    sphereStereoNorth z =
      sphereCartesianDiffeomorph (-projectiveToSphere (chartFromComplex 0 z)) := by
  rw [projectiveToSphere_chart0]
  rfl

theorem sphereStereoNorth_injective : Function.Injective sphereStereoNorth := by
  intro z w h
  rw [stereoNorth_projective, stereoNorth_projective] at h
  have h' := projectiveSphereEquiv.injective
    (neg_injective (sphereCartesianDiffeomorph.injective h))
  change chartFromComplex 0 z = chartFromComplex 0 w at h'
  have H := congrArg (fun x => affineCoordinates (0 : Fin 2) x 0) h'
  change affineCoordinates _ (fromAffine _ (EuclideanSpace.single 0 z)) 0 =
    affineCoordinates _ (fromAffine _ (EuclideanSpace.single 0 w)) 0 at H
  simpa [affineCoordinates_fromAffine] using H

private theorem sphereStereoNorth_surj_offPole (q : Sphere) (hq : q ≠ stereoPole) :
    q ∈ range sphereStereoNorth := by
  obtain ⟨x,rfl⟩ := sphereCartesianDiffeomorph.surjective q
  obtain ⟨a,ha⟩ := projectiveSphereEquiv.surjective (-x)
  change projectiveToSphere a = -x at ha
  have hx : x = -projectiveToSphere a := by rw [ha,neg_neg]
  rw [hx] at hq ⊢
  by_cases hb : a ∈ affineDomain (0 : Fin 2)
  · let z := affineCoordinates (0 : Fin 2) a 0
    refine ⟨z,?_⟩
    have H : chartFromComplex 0 z = a := by
      change fromAffine 0 (EuclideanSpace.single 0 z) = a
      have E : EuclideanSpace.single 0 z = affineCoordinates (0 : Fin 2) a := by
        ext j
        fin_cases j
        simp [z]
      rw [E,fromAffine_affineCoordinates _ _ hb]
    rw [stereoNorth_projective,H]
    rfl
  · change a ∈ (affineDomain (0 : Fin 2))ᶜ at hb
    rw [affineDomain_zero_compl] at hb
    have H : a = chartFromComplex 1 0 := hb
    rw [H,projectiveToSphere_chart1,southChart_zero] at hq
    exact (hq rfl).elim

private theorem stereoPole_not_angle : stereoPole ∉ sphereAngleHeightOpen := by
  rw [sphereAngleHeightOpen_iff]
  change ¬(toCartesian (-north).val 0 > 0 ∨ toCartesian (-north).val 1 ≠ 0)
  obtain ⟨h₀,h₁,_⟩ := cart_coord (-north).val
  rw [h₀,h₁]
  change ¬((-(0:ℂ)).re > 0 ∨ (-(0:ℂ)).im ≠ 0)
  simp

theorem sphereStereoToAngle_image :
    sphereStereoToAngle '' sphereStereoAngleDomain = sphereAngleHeightRectangle := by
  let s := sphereAngleHeightChart
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact s.map_target hp
  · intro hq
    have hs : s q ∈ sphereAngleHeightOpen := s.map_source hq
    have hf : s q ≠ stereoPole := fun h => stereoPole_not_angle (h ▸ hs)
    obtain ⟨z,hz⟩ := sphereStereoNorth_surj_offPole (s q) hf
    let p := Complex.equivRealProdCLM z
    have he : sphereStereoNorth (Complex.equivRealProdCLM.symm p) = s q := by
      simpa only [p,ContinuousLinearEquiv.symm_apply_apply] using hz
    have hp : p ∈ sphereStereoAngleDomain := by
      change sphereStereoNorth (Complex.equivRealProdCLM.symm p) ∈ sphereAngleHeightOpen
      rwa [he]
    refine ⟨p,hp,?_⟩
    change s.symm (sphereStereoNorth (Complex.equivRealProdCLM.symm p)) = q
    exact (congrArg s.symm he).trans (s.left_inv hq)

/-- Exact same-dimensional change of variables for the actual round area's
stereographic density on the overlap with angle-height. -/
theorem sphereStereoToAngle_map_density :
    Measure.map sphereStereoToAngle (((volume : Measure (ℝ × ℝ)).restrict sphereStereoAngleDomain).withDensity
      (fun p => ENNReal.ofReal (4 / (p.1^2 + p.2^2 + 1)^2))) =
    volume.restrict sphereAngleHeightRectangle := by
  let s := sphereAngleHeightChart
  let T := sphereStereoNorth ∘ Complex.equivRealProdCLM.symm
  have hs : MeasurableSet sphereStereoAngleDomain := sphereStereoAngleDomain_open.measurableSet
  have hi : InjOn sphereStereoToAngle sphereStereoAngleDomain := by
    intro p hp q hq h
    change s.symm (T p) = s.symm (T q) at h
    exact Complex.equivRealProdCLM.symm.injective (sphereStereoNorth_injective
      (s.symm.injOn hp hq h))
  have hT : ContMDiff IP (𝓡 2) ∞ T :=
    sphereStereoNorth_smooth.comp Complex.equivRealProdCLM.symm.contDiff.contMDiff
  have hd (p : ℝ × ℝ) (hp : p ∈ sphereStereoAngleDomain) :
      HasFDerivWithinAt sphereStereoToAngle (fderiv ℝ sphereStereoToAngle p)
        sphereStereoAngleDomain p :=
    (((sphereAngleHeightInv_contMDiffAt _ hp).comp p hT.contMDiffAt).contDiffAt
      |>.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have H := map_withDensity_abs_det_fderiv_eq_addHaar volume hs.nullMeasurableSet hd hi
  rw [sphereStereoToAngle_image] at H
  rw [← H]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hs] with p hp
  change ENNReal.ofReal (4 / (p.1^2 + p.2^2 + 1)^2) =
    ENNReal.ofReal |LinearMap.det (fderiv ℝ sphereStereoToAngle p).toLinearMap|
  rw [sphereStereoToAngle_det p hp,abs_of_nonneg (by positivity)]


/-- Stereographic round-area measure on the literal sphere. The missing pole
is assigned no mass by pushforward, not by a Hausdorff area hypothesis. -/
def sphereStereoArea : Measure Sphere :=
  Measure.map (sphereStereoNorth ∘ Complex.equivRealProdCLM.symm)
    ((volume : Measure (ℝ × ℝ)).withDensity
      (fun p => ENNReal.ofReal (4 / (p.1^2 + p.2^2 + 1)^2)))

theorem sphereStereoArea_restrict_angle :
    sphereStereoArea.restrict sphereAngleHeightOpen = sphereAngleHeightLocalArea := by
  let T : ℝ × ℝ → Sphere := sphereStereoNorth ∘ Complex.equivRealProdCLM.symm
  let s := sphereAngleHeightChart
  let μ := ((volume : Measure (ℝ × ℝ)).restrict sphereStereoAngleDomain).withDensity
    (fun p => ENNReal.ofReal (4 / (p.1^2 + p.2^2 + 1)^2))
  have hT : Measurable T :=
    (sphereStereoNorth_smooth.continuous.comp Complex.equivRealProdCLM.symm.continuous).measurable
  have hU : MeasurableSet sphereAngleHeightOpen := sphereAngleHeightOpen_isOpen.measurableSet
  have hD : MeasurableSet sphereStereoAngleDomain := sphereStereoAngleDomain_open.measurableSet
  unfold sphereStereoArea
  rw [Measure.restrict_map hT hU]
  rw [show T ⁻¹' sphereAngleHeightOpen = sphereStereoAngleDomain from rfl,
    restrict_withDensity hD,sphereAngleHeightLocalArea_eq_map]
  change Measure.map T μ = Measure.map s (volume.restrict sphereAngleHeightRectangle)
  have hM := sphereStereoToAngle_map_density
  change Measure.map sphereStereoToAngle μ = _ at hM
  have hA : AEMeasurable sphereStereoToAngle μ := by
    apply AEMeasurable.mono_ac _ (withDensity_absolutelyContinuous _ _)
    exact (s.continuousOn_symm.comp
      (sphereStereoNorth_smooth.continuous.comp Complex.equivRealProdCLM.symm.continuous).continuousOn
      (fun _ hx => hx)).aemeasurable hD
  have hB : AEMeasurable s (Measure.map sphereStereoToAngle μ) := by
    rw [hM]
    exact s.continuousOn.aemeasurable s.open_source.measurableSet
  rw [← hM, AEMeasurable.map_map_of_aemeasurable hB hA]
  apply Measure.map_congr
  have he : T =ᵐ[(volume : Measure (ℝ × ℝ)).restrict sphereStereoAngleDomain] s ∘ sphereStereoToAngle :=
    (ae_restrict_iff' hD).mpr (ae_of_all _ fun p hp => (s.right_inv hp).symm)
  exact he.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

theorem sphereStereoArea_meridian_null :
    sphereStereoArea sphereAngleHeightOpenᶜ = 0 := by
  let T : ℝ × ℝ → Sphere := sphereStereoNorth ∘ Complex.equivRealProdCLM.symm
  have hT : Measurable T :=
    (sphereStereoNorth_smooth.continuous.comp Complex.equivRealProdCLM.symm.continuous).measurable
  unfold sphereStereoArea
  rw [Measure.map_apply hT sphereAngleHeightOpen_isOpen.measurableSet.compl]
  apply (withDensity_absolutelyContinuous _ _)
  have hline : (volume : Measure (ℝ × ℝ)) (univ ×ˢ ({0} : Set ℝ)) = 0 := by
    change ((volume : Measure ℝ).prod volume) (univ ×ˢ ({0} : Set ℝ)) = 0
    rw [Measure.prod_prod]
    simp
  apply measure_mono_null _ hline
  intro p hp
  change T p ∉ sphereAngleHeightOpen at hp
  rw [sphereAngleHeightOpen_iff] at hp
  have H : (T p).val 1 = 0 := not_ne_iff.mp (not_or.mp hp).2
  let z := Complex.equivRealProdCLM.symm p
  change (sphereStereoNorth z).val 1 = 0 at H
  rw [stereo_ambient_eq, (cart_coord _).2.1] at H
  have H' : (orientedNorthAmbient z).ofLp.1 =
      - ((2 / (z.re^2 + z.im^2 + 1) : ℝ) • z) := rfl
  rw [H',Complex.neg_im,Complex.smul_im] at H
  have hi : z.im = 0 := (mul_eq_zero.mp (neg_eq_zero.mp H)).resolve_left (by positivity)
  exact ⟨mem_univ _, by simpa [z,Complex.equivRealProdCLM_symm_apply] using hi⟩

theorem sphereStereoArea_eq_angleLocal :
    sphereStereoArea = sphereAngleHeightLocalArea := by
  rw [← sphereStereoArea_restrict_angle]
  exact (Measure.restrict_eq_self_of_ae_mem
    ((ae_iff).mpr sphereStereoArea_meridian_null)).symm

theorem sphereStereoArea_map_height :
    sphereStereoArea.map height =
      ENNReal.ofReal (2 * Real.pi) • (volume : Measure ℝ).restrict (Ioo (-1) 1) := by
  rw [sphereStereoArea_eq_angleLocal,sphereAngleHeightLocalArea_map_height]

#print axioms sphereStereoNorth_smooth
#print axioms sphereStereoNorth_pullback
#print axioms sphereStereoNorthDensity_eq
#print axioms sphereStereoAngleDomain_open
#print axioms sphereStereoToAngle_det
#print axioms sphereStereoNorth_injective
#print axioms sphereStereoToAngle_image
#print axioms sphereStereoToAngle_map_density
#print axioms sphereStereoArea_restrict_angle
#print axioms sphereStereoArea_meridian_null
#print axioms sphereStereoArea_eq_angleLocal
#print axioms sphereStereoArea_map_height
end CannasHarness.Smooth.Ch21SphereRotation
