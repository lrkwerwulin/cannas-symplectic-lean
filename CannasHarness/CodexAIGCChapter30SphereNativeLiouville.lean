import CannasHarness.CodexAIGCChapter30SphereStereoDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import CannasHarness.CodexAIGCUnnumbered30MeasureGlue

/-! Actual §30.1 Corollary 30.4, physical PDF 200 / printed 192 b006.
Comparison with all native sphere chart densities; no ambient-area assumption. -/
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Metric Filter MeasureTheory
namespace CannasHarness.Smooth.Ch21SphereRotation
open Ch18Pendulum Ch15CP1Sphere Ch16CP1SphereArea Ch15ProjectiveCharts Ch16CP1GlobalArea
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩
local notation "V" => RealCoordinates 2
local notation "IV" => 𝓘(ℝ,V)
local notation "IC" => 𝓘(ℝ,ℂ)

private def basisVec (i : Fin 2) : V := EuclideanSpace.single i 1

private theorem nativeDensity_abs (p : Sphere) (y : V) :
    liouvilleDensity (n := 1) sphereRoundSymplectic p y =
      |Form.inChart sphereRoundSymplectic.form p y ![basisVec 0,basisVec 1]| := by
  let A := Form.inChart sphereRoundSymplectic.form p y
  have h0 := A.map_eq_zero_of_eq ![basisVec 0,basisVec 0] (i := 0) (j := 1) rfl (by decide)
  have h1 := A.map_eq_zero_of_eq ![basisVec 1,basisVec 1] (i := 0) (j := 1) rfl (by decide)
  have hs := A.toAlternatingMap.map_swap (v := ![basisVec 0,basisVec 1]) (i := (0:Fin 2)) (j := 1) (by decide)
  have hs' : A ![basisVec 1,basisVec 0] = -A ![basisVec 0,basisVec 1] := by
    have he : ![basisVec 0,basisVec 1] ∘ Equiv.swap (0:Fin 2) 1 = ![basisVec 1,basisVec 0] := by
      funext i
      fin_cases i <;> simp
    rw [he] at hs
    exact hs
  change Real.sqrt (Matrix.det (fun i j => A ![basisVec i,basisVec j] : Matrix (Fin 2) (Fin 2) ℝ)) = _
  rw [Matrix.det_fin_two]
  change Real.sqrt (A ![basisVec 0,basisVec 0] * A ![basisVec 1,basisVec 1] -
    A ![basisVec 0,basisVec 1] * A ![basisVec 1,basisVec 0]) = _
  rw [h0,h1,hs']
  rw [show (0:ℝ)*0-A ![basisVec 0,basisVec 1]*(-A ![basisVec 0,basisVec 1]) =
    (A ![basisVec 0,basisVec 1])^2 by ring, Real.sqrt_sq_eq_abs]

private def complexCoord : V ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private def productCoord : V ≃L[ℝ] ℝ × ℝ :=
  complexCoord.toContinuousLinearEquiv.trans Complex.equivRealProdCLM

private theorem productCoord_volume : MeasurePreserving productCoord :=
  Complex.volume_preserving_equiv_real_prod.comp complexCoord.measurePreserving

private theorem complexCoord_reim (v : V) :
    (complexCoord v).re = v 0 ∧ (complexCoord v).im = v 1 := by
  simp [complexCoord, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re, Complex.mul_im]

private def stereo (v : V) : Sphere := sphereStereoNorth (complexCoord v)
private def stereoWeight (v : V) : ℝ≥0∞ := ENNReal.ofReal (4 / ((v 0)^2 + (v 1)^2 + 1)^2)
private theorem stereo_smooth : ContMDiff IV (𝓡 2) ∞ stereo :=
  sphereStereoNorth_smooth.comp complexCoord.contDiff.contMDiff
private theorem stereo_inj : Function.Injective stereo :=
  sphereStereoNorth_injective.comp complexCoord.injective

private theorem stereo_measure :
    sphereStereoArea = Measure.map stereo ((volume : Measure V).withDensity stereoWeight) := by
  let T : ℝ × ℝ → Sphere := sphereStereoNorth ∘ Complex.equivRealProdCLM.symm
  let d : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (4 / (p.1^2 + p.2^2 + 1)^2)
  have hT : Measurable T :=
    (sphereStereoNorth_smooth.continuous.comp Complex.equivRealProdCLM.symm.continuous).measurable
  have hd : Measurable d := by fun_prop
  have h : Measure.map productCoord ((volume : Measure V).withDensity (d ∘ productCoord)) =
      (Measure.map productCoord volume).withDensity d := by
    ext U hU
    rw [Measure.map_apply productCoord_volume.measurable hU,
      withDensity_apply _ (productCoord_volume.measurable hU), withDensity_apply _ hU,
      ← lintegral_indicator hU, lintegral_map (hd.indicator hU) productCoord_volume.measurable,
      ← lintegral_indicator (productCoord_volume.measurable hU)]
    congr 1
  rw [productCoord_volume.map_eq] at h
  change Measure.map T ((volume : Measure (ℝ × ℝ)).withDensity d) = _
  have hweight : d ∘ productCoord = stereoWeight := by
    funext v
    obtain ⟨h₀,h₁⟩ := complexCoord_reim v
    change ENNReal.ofReal (4/(((complexCoord v).re)^2+((complexCoord v).im)^2+1)^2) = _
    rw [h₀,h₁]
    rfl
  rw [← h, hweight, Measure.map_map hT productCoord_volume.measurable]
  congr 1

private def excludedPole : Sphere := sphereCartesianDiffeomorph (-north)

private theorem stereo_surj_offPole (q : Sphere) (hq : q ≠ excludedPole) :
    q ∈ range stereo := by
  obtain ⟨x,rfl⟩ := sphereCartesianDiffeomorph.surjective q
  obtain ⟨a,ha⟩ := projectiveSphereEquiv.surjective (-x)
  change projectiveToSphere a = -x at ha
  have hx : x = -projectiveToSphere a := by rw [ha,neg_neg]
  rw [hx] at hq ⊢
  by_cases hb : a ∈ affineDomain (0 : Fin 2)
  · let z := affineCoordinates (0 : Fin 2) a 0
    refine ⟨complexCoord.symm z,?_⟩
    have H : chartFromComplex 0 z = a := by
      change fromAffine 0 (EuclideanSpace.single 0 z) = a
      have E : EuclideanSpace.single 0 z = affineCoordinates (0 : Fin 2) a := by
        ext j
        fin_cases j
        simp [z]
      rw [E,fromAffine_affineCoordinates _ _ hb]
    change sphereStereoNorth (complexCoord (complexCoord.symm z)) = _
    rw [complexCoord.apply_symm_apply]
    change sphereCartesianDiffeomorph (-northChart z) = _
    rw [← projectiveToSphere_chart0,H]
    rfl
  · change a ∈ (affineDomain (0 : Fin 2))ᶜ at hb
    rw [affineDomain_zero_compl] at hb
    have H : a = chartFromComplex 1 0 := hb
    rw [H,projectiveToSphere_chart1,southChart_zero] at hq
    exact (hq rfl).elim

private theorem native_det (L : V →L[ℝ] V) :
    LinearMap.det L.toLinearMap =
      (L (basisVec 0)) 0 * (L (basisVec 1)) 1 - (L (basisVec 0)) 1 * (L (basisVec 1)) 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, basisVec, mul_comm]

private theorem wedge_det (A : V [⋀^Fin 2]→L[ℝ] ℝ) (L : V →L[ℝ] V) :
    A ![L (basisVec 0),L (basisVec 1)] =
      LinearMap.det L.toLinearMap * A ![basisVec 0,basisVec 1] := by
  rw [native_det]
  let a := L (basisVec 0)
  let b := L (basisVec 1)
  have ha (v : V) : v = v 0 • basisVec 0 + v 1 • basisVec 1 := by
    ext j
    fin_cases j <;> simp [basisVec]
  have h0 := A.map_eq_zero_of_eq ![basisVec 0,basisVec 0] (i := 0) (j := 1) rfl (by decide)
  have h1 := A.map_eq_zero_of_eq ![basisVec 1,basisVec 1] (i := 0) (j := 1) rfl (by decide)
  have hs := A.toAlternatingMap.map_swap (v := ![basisVec 0,basisVec 1]) (i := (0:Fin 2)) (j := 1) (by decide)
  have he : ![basisVec 0,basisVec 1] ∘ Equiv.swap (0:Fin 2) 1 = ![basisVec 1,basisVec 0] := by
    funext i
    fin_cases i <;> simp
  rw [he] at hs
  change A ![basisVec 1,basisVec 0] = -A ![basisVec 0,basisVec 1] at hs
  change A ![a,b] = (a 0*b 1-a 1*b 0)*A ![basisVec 0,basisVec 1]
  conv_lhs => rw [ha a,ha b]
  have up₀ (u v z : V) : Function.update ![u,v] (0 : Fin 2) z = ![z,v] := by
    funext i
    fin_cases i <;> simp
  have up₁ (u v z : V) : Function.update ![u,v] (1 : Fin 2) z = ![u,z] := by
    funext i
    fin_cases i <;> simp
  have add₀ (u v w : V) : A ![u+v,w] = A ![u,w] + A ![v,w] := by
    simpa only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap, up₀] using
      A.toContinuousMultilinearMap.map_update_add ![u,w] 0 u v
  have add₁ (u v w : V) : A ![u,v+w] = A ![u,v] + A ![u,w] := by
    simpa only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap, up₁] using
      A.toContinuousMultilinearMap.map_update_add ![u,v] 1 v w
  have smul₀ (r : ℝ) (u v : V) : A ![r • u,v] = r * A ![u,v] := by
    simpa only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap, up₀, smul_eq_mul] using
      A.toContinuousMultilinearMap.map_update_smul ![u,v] 0 r u
  have smul₁ (r : ℝ) (u v : V) : A ![u,r • v] = r * A ![u,v] := by
    simpa only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap, up₁, smul_eq_mul] using
      A.toContinuousMultilinearMap.map_update_smul ![u,v] 1 r v
  simp only [add₀,add₁,smul₀,smul₁,h0,h1,hs]
  ring

private def nativeTransition (p : Sphere) (v : V) : V := chartAt V p (stereo v)

private theorem nativeTransition_hasDeriv (p : Sphere) (v : V)
    (hv : stereo v ∈ (chartAt V p).source) :
    HasFDerivAt (nativeTransition p) (fderiv ℝ (nativeTransition p) v) v := by
  have hc : ContMDiffOn (𝓡 2) IV ∞ (chartAt V p) (chartAt V p).source :=
    contMDiffOn_chart
  have h := (hc.contMDiffAt ((chartAt V p).open_source.mem_nhds hv)).comp v stereo_smooth.contMDiffAt
  exact (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt

private theorem stereo_native_weight (p : Sphere) (v : V)
    (hv : stereo v ∈ (chartAt V p).source) :
    ENNReal.ofReal |LinearMap.det (fderiv ℝ (nativeTransition p) v).toLinearMap| *
      ENNReal.ofReal (liouvilleDensity (n := 1) sphereRoundSymplectic p (nativeTransition p v)) =
      stereoWeight v := by
  let c := chartAt V p
  let y := nativeTransition p v
  let L := fderiv ℝ (nativeTransition p) v
  let A := Form.inChart sphereRoundSymplectic.form p y
  let e := basisVec
  have hy : y ∈ c.target := c.map_source hv
  have hc : ContMDiffOn IV (𝓡 2) ∞ c.symm c.target := contMDiffOn_chart_symm
  have he : c.symm ∘ nativeTransition p =ᶠ[𝓝 v] stereo := by
    filter_upwards [stereo_smooth.continuous.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds hv)] with u hu
    exact c.left_inv hu
  have hD := mfderiv_comp v
    ((hc.contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
    (nativeTransition_hasDeriv p v hv).differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,he.mfderiv_eq] at hD
  have hpt : c.symm y = stereo v := c.left_inv hv
  have heval :
      A ![L (e 0),L (e 1)] =
        sphereRoundSymplectic.form.eval₂ (stereo v)
          (mfderiv IV (𝓡 2) stereo v (e 0)) (mfderiv IV (𝓡 2) stereo v (e 1)) := by
    change (sphereRoundSymplectic.form (c.symm y))
      ((mfderiv IV (𝓡 2) c.symm y) ∘ ![L (e 0), L (e 1)]) = _
    simp only [Form.eval₂]
    have hh : (mfderiv IV (𝓡 2) c.symm y) ∘ ![L (e 0),L (e 1)] =
      ![mfderiv IV (𝓡 2) stereo v (e 0),mfderiv IV (𝓡 2) stereo v (e 1)] := by
      funext i
      fin_cases i
      · exact (DFunLike.congr_fun hD (e 0)).symm
      · exact (DFunLike.congr_fun hD (e 1)).symm
    rw [hh,hpt]
  have hC := mfderiv_comp v
    (sphereStereoNorth_smooth.mdifferentiableAt (by simp) (x := complexCoord v))
    complexCoord.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,complexCoord.fderiv] at hC
  change mfderiv IV (𝓡 2) stereo v = _ at hC
  have hcoef : A ![L (e 0),L (e 1)] =
      4 / ((v 0)^2 + (v 1)^2 + 1)^2 := by
    rw [heval]
    simp only [hC]
    change sphereRoundSymplectic.form.eval₂ (sphereStereoNorth (complexCoord v))
      (mfderiv IC (𝓡 2) sphereStereoNorth (complexCoord v) (complexCoord (e 0)))
      (mfderiv IC (𝓡 2) sphereStereoNorth (complexCoord v) (complexCoord (e 1))) = _
    rw [sphereStereoNorth_pullback]
    obtain ⟨h₀,h₁⟩ := complexCoord_reim v
    obtain ⟨ha,ha'⟩ := complexCoord_reim (e 0)
    obtain ⟨hb,hb'⟩ := complexCoord_reim (e 1)
    rw [h₀,h₁,ha,ha',hb,hb']
    simp [e,basisVec]
  rw [nativeDensity_abs, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul]
  change ENNReal.ofReal |LinearMap.det L.toLinearMap * A ![e 0,e 1]| = _
  rw [← wedge_det, hcoef, abs_of_nonneg (by positivity)]
  rfl


private theorem nativeChart_image_measurable (p : Sphere) {U : Set V}
    (hU : MeasurableSet U) (ht : U ⊆ (chartAt V p).target) :
    MeasurableSet ((chartAt V p).symm '' U) := by
  classical
  let c := chartAt V p
  have he : c.symm '' U = c.source ∩ c ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨c.map_target (ht hy), ?_⟩
      change c (c.symm y) ∈ U
      rwa [c.right_inv (ht hy)]
    · rintro ⟨hx,hxU⟩
      exact ⟨c x,hxU,c.left_inv hx⟩
  have hm : Measurable (c.source.piecewise c (fun _ => (0 : V))) :=
    c.continuousOn.measurable_piecewise continuous_const.continuousOn c.open_source.measurableSet
  rw [he]
  have he' : c.source ∩ c ⁻¹' U = c.source ∩ (c.source.piecewise c (fun _ => (0 : V))) ⁻¹' U := by
    ext x
    by_cases hx : x ∈ c.source <;> simp [hx]
  rw [he']
  exact c.open_source.measurableSet.inter (hm hU)

/-- The global measure from V395 satisfies the actual Liouville density
contract on every native chart, including a chart containing the missing pole. -/
theorem sphereStereoArea_local_density (p : Sphere) (U : Set V)
    (hU : MeasurableSet U) (ht : U ⊆ (chartAt V p).target) :
    sphereStereoArea ((chartAt V p).symm '' U) =
      ∫⁻ y in U, ENNReal.ofReal (liouvilleDensity (n := 1) sphereRoundSymplectic p y) ∂volume := by
  let c := chartAt V p
  let g : V → ℝ≥0∞ := fun y => ENNReal.ofReal (liouvilleDensity (n := 1) sphereRoundSymplectic p y)
  let R := stereo ⁻¹' (c.symm '' U)
  have hR : MeasurableSet R := stereo_smooth.continuous.measurable (nativeChart_image_measurable p hU ht)
  have hpair (x : V) (hx : x ∈ R) : stereo x ∈ c.source ∧ nativeTransition p x ∈ U := by
    obtain ⟨y,hy,he⟩ := hx
    change stereo x ∈ c.source ∧ c (stereo x) ∈ U
    rw [← he]
    refine ⟨c.map_target (ht hy), ?_⟩
    rwa [c.right_inv (ht hy)]
  have hF (x : V) (hx : x ∈ R) : HasFDerivWithinAt (nativeTransition p)
      (fderiv ℝ (nativeTransition p) x) R x :=
    (nativeTransition_hasDeriv p x (hpair x hx).1).hasFDerivWithinAt
  have hI : InjOn (nativeTransition p) R := by
    intro x hx y hy he
    exact stereo_inj (c.injOn (hpair x hx).1 (hpair y hy).1 he)
  have hIm : nativeTransition p '' R ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hpair x hx).2
  have hMiss : U \ nativeTransition p '' R ⊆ {c excludedPole} := by
    intro y hy
    by_contra hy'
    have hne : c.symm y ≠ excludedPole := by
      intro he
      exact hy' (by simpa only [← he,c.right_inv (ht hy.1)] using (mem_singleton y))
    obtain ⟨x,hx⟩ := stereo_surj_offPole (c.symm y) hne
    apply hy.2
    refine ⟨x,⟨y,hy.1,hx.symm⟩,?_⟩
    change c (stereo x) = y
    rw [hx,c.right_inv (ht hy.1)]
  have hAE : nativeTransition p '' R =ᵐ[volume] U := by
    rw [Filter.EventuallyEq,ae_iff]
    apply measure_mono_null _ (measure_singleton (c excludedPole))
    intro y hy
    by_cases hyU : y ∈ U
    · exact hMiss ⟨hyU,fun hi => hy (propext ⟨fun _ => hyU,fun _ => hi⟩)⟩
    · exact (hy (propext ⟨fun hi => (hyU (hIm hi)).elim,fun hu => (hyU hu).elim⟩)).elim
  have hV := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hR hF hI g
  rw [setLIntegral_congr hAE] at hV
  rw [stereo_measure,Measure.map_apply stereo_smooth.continuous.measurable
    (nativeChart_image_measurable p hU ht),withDensity_apply _ hR]
  change (∫⁻ x in R, stereoWeight x ∂volume) = ∫⁻ y in U, g y ∂volume
  rw [hV]
  apply setLIntegral_congr_fun hR
  intro x hx
  exact (stereo_native_weight p x (hpair x hx).1).symm


/-- The actual globally bundled round Liouville carrier, constructed from
stereographic area and checked against every native chart. -/
def roundSphereLiouvilleStereo : RoundSphereLiouville :=
  ⟨sphereStereoArea, sphereStereoArea_local_density⟩

theorem roundSphereLiouville_unique_measure (η : RoundSphereLiouville) :
    η.measure = sphereStereoArea := by
  let O (p : Sphere) := (chartAt V p).source
  have hO (p : Sphere) : IsOpen (O p) := (chartAt V p).open_source
  have hCover : (univ : Set Sphere) ⊆ ⋃ p : Sphere, O p :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source V x⟩
  letI : Nonempty Sphere := ⟨excludedPole⟩
  obtain ⟨i,hi⟩ := isLindelof_univ.indexed_countable_subcover O hO hCover
  have hcount : (⋃ n, O (i n)) = univ := Subset.antisymm (subset_univ _) hi
  apply CannasHarness.Delzant.ch30Measure_ext_of_restrict_cover
    (fun n => O (i n)) (fun n => (hO (i n)).measurableSet) hcount
  intro n
  rw [Measure.restrict_congr_meas (hO (i n)).measurableSet]
  intro S hS hSm
  let p := i n
  let c := chartAt V p
  let U := c.target ∩ c.symm ⁻¹' S
  have hU : MeasurableSet U := by
    classical
    let F := c.target.piecewise c.symm (fun _ => p)
    have hF : Measurable F :=
      c.continuousOn_symm.measurable_piecewise continuous_const.continuousOn c.open_target.measurableSet
    have he : U = c.target ∩ F ⁻¹' S := by
      ext y
      by_cases hy : y ∈ c.target <;> simp [hy,U,F]
    rw [he]
    exact c.open_target.measurableSet.inter (hF hSm)
  have hSU : c.symm '' U = S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy.2
    · intro hx
      have hs : x ∈ c.source := hS hx
      exact ⟨c x,⟨c.map_source hs,by change c.symm (c x) ∈ S; rwa [c.left_inv hs]⟩,c.left_inv hs⟩
  rw [← hSU]
  exact (η.local_density p U hU inter_subset_left).trans
    (sphereStereoArea_local_density p U hU inter_subset_left).symm

/-- Corollary 30.4 for the actual unit round sphere and its height moment:
the density is exactly 2π on the moment interval and zero outside it. -/
theorem roundSphereLiouvilleDH_verified : roundSphereLiouvilleDHStatement := by
  intro η
  rw [roundSphereDH_eq_map_height,roundSphereLiouville_unique_measure η,
    sphereStereoArea_map_height,Measure.restrict_congr_set Ioo_ae_eq_Icc]

theorem roundSphereLiouvilleDH_exists_verified : roundSphereLiouvilleDHExistenceStatement :=
  ⟨roundSphereLiouvilleStereo,roundSphereLiouvilleDH_verified roundSphereLiouvilleStereo⟩

#print axioms sphereStereoArea_local_density
#print axioms roundSphereLiouvilleStereo
#print axioms roundSphereLiouville_unique_measure
#print axioms roundSphereLiouvilleDH_verified
#print axioms roundSphereLiouvilleDH_exists_verified
end CannasHarness.Smooth.Ch21SphereRotation
