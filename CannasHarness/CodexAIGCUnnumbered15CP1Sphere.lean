import CannasHarness.CodexAIGCUnnumbered16CP1GlobalArea
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Homework 11 item 2, PDF97:b007. The actual normalized projective line
and the actual unit two-sphere, glued by the two stereographic charts. -/
set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff ComplexConjugate InnerProductSpace
open Set Metric

namespace CannasHarness.Smooth.Ch15CP1Sphere

open Ch15ProjectiveCharts Ch16CP1GlobalArea
abbrev SphereAmbient := WithLp 2 (ℂ × ℝ)
abbrev UnitSphere := sphere (0 : SphereAmbient) 1
local notation "E" => SphereAmbient
local notation "S" => UnitSphere
local notation "P" => CP 1
local notation "X" => Ch15Chart 1
local notation "IP" => 𝓘(ℝ, X)
local notation "IS" => 𝓡 2

instance ambientDim : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℝ)).finrank_eq, Module.finrank_prod,
    Complex.finrank_real_complex, Module.finrank_self]⟩

private def pole (a : ℝ) : E := WithLp.toLp 2 (0,a)

private theorem pole_norm (a : ℝ) : ‖pole a‖ = |a| := by
  apply sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _) |>.mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0 : ℂ)‖^2 + ‖a‖^2 = |a|^2
  simp [Real.norm_eq_abs]

private theorem northNorm : ‖pole 1‖ = 1 := by rw [pole_norm, abs_one]
private theorem southNorm : ‖pole (-1)‖ = 1 := by rw [pole_norm, abs_neg, abs_one]

def north : S := ⟨pole 1, by simpa using northNorm⟩
def south : S := ⟨pole (-1), by simpa using southNorm⟩

private theorem north_ne_south : north ≠ south := by
  intro h
  have hh := congrArg (fun q : S => (WithLp.ofLp q.val).2) h
  change (1 : ℝ) = -1 at hh
  norm_num at hh

private def ambientToProd : E ≃L[ℝ] ℂ × ℝ :=
  WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ

private def horiz : ℂ →L[ℝ] E :=
  ambientToProd.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℂ ℝ)

private theorem horizOrthogonal (a : ℝ) (z : ℂ) : horiz z ∈ (ℝ ∙ pole a)ᗮ := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [WithLp.prod_inner_apply]
  change inner ℝ (0 : ℂ) z + inner ℝ a 0 = 0
  simp

private def plane (a : ℝ) : ℂ →L[ℝ] (ℝ ∙ pole a)ᗮ :=
  horiz.codRestrict _ (horizOrthogonal a)

private def horizontalCoordinate (a : ℝ) : (ℝ ∙ pole a)ᗮ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
    (ambientToProd.toContinuousLinearMap.comp ((ℝ ∙ pole a)ᗮ.subtypeL))

private theorem horizontalCoordinate_plane (a : ℝ) (z : ℂ) :
    horizontalCoordinate a (plane a z) = z := rfl

private theorem plane_horizontalCoordinate (a : ℝ) (ha : a ≠ 0) (v : (ℝ ∙ pole a)ᗮ) :
    plane a (horizontalCoordinate a v) = v := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  rw [WithLp.prod_inner_apply] at h
  change inner ℝ (0 : ℂ) (WithLp.ofLp v.val).1 + inner ℝ a (WithLp.ofLp v.val).2 = 0 at h
  have h' : (WithLp.ofLp v.val).2 = 0 := by
    simpa [ha, Real.inner_apply, mul_comm a] using h
  apply Subtype.ext
  apply ambientToProd.injective
  ext
  · rfl
  · exact h'.symm

/-- Inverse of north-pole stereographic projection with the textbook factor 2. -/
def northChart (z : ℂ) : S := stereoInvFun northNorm (plane 1 ((2 : ℝ) • z))

/-- At the opposite pole the horizontal coordinate is complex-conjugated.
With this choice the projective inversion z ↦ z⁻¹ is the overlap map. -/
def southChart (z : ℂ) : S := stereoInvFun southNorm (plane (-1) ((2 : ℝ) • conj z))

private theorem norm_plane_two (a : ℝ) (z : ℂ) :
    ‖plane a ((2 : ℝ) • z)‖^2 = 4 * ‖z‖^2 := by
  change ‖horiz ((2 : ℝ) • z)‖^2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(2 : ℝ) • z‖^2 + ‖(0 : ℝ)‖^2 = _
  rw [norm_smul]
  norm_num
  ring

private theorem stereo_formula {a : ℝ} (ha : ‖pole a‖ = 1) (z : ℂ) :
    WithLp.ofLp (stereoInvFun ha (plane a ((2 : ℝ) • z))).val =
      ((2 / (‖z‖^2+1) : ℝ) • z, ((‖z‖^2-1)/(‖z‖^2+1))*a) := by
  rw [stereoInvFun_apply, norm_plane_two]
  have hn : ‖z‖^2 + 1 ≠ 0 := by positivity
  have hn' : 4 * ‖z‖^2 + 4 ≠ 0 := by positivity
  apply Prod.ext
  · change (4 * ‖z‖^2 + 4)⁻¹ • ((4 : ℝ) • ((2 : ℝ) • z) +
        (4 * ‖z‖^2 - 4) • (0 : ℂ)) = _
    rw [smul_zero, add_zero, smul_smul, smul_smul]
    congr 1
    field_simp
  · change (4 * ‖z‖^2 + 4)⁻¹ * (4 * 0 + (4 * ‖z‖^2 - 4) * a) = _
    field_simp
    ring

private theorem northChart_ne (z : ℂ) : northChart z ≠ north :=
  stereoInvFun_ne_north_pole northNorm _

private theorem southChart_ne (z : ℂ) : southChart z ≠ south :=
  stereoInvFun_ne_north_pole southNorm _

theorem northChart_zero : northChart 0 = south := by
  apply Subtype.ext
  apply ambientToProd.injective
  change WithLp.ofLp (northChart 0).val = (0,-1)
  rw [northChart, stereo_formula]
  norm_num

theorem southChart_zero : southChart 0 = north := by
  apply Subtype.ext
  apply ambientToProd.injective
  change WithLp.ofLp (southChart 0).val = (0,1)
  rw [southChart, stereo_formula]
  simp

/-- The stereographic charts agree with the projective reciprocal overlap,
not the unsigned radial inversion. -/
theorem northChart_inv_eq_southChart (z : ℂ) (hz : z ≠ 0) :
    northChart z⁻¹ = southChart z := by
  apply Subtype.ext
  apply ambientToProd.injective
  change WithLp.ofLp (northChart z⁻¹).val = WithLp.ofLp (southChart z).val
  rw [northChart, southChart, stereo_formula, stereo_formula, Complex.norm_conj, norm_inv]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hn₁ : ‖z‖^2+1 ≠ 0 := by positivity
  have hn₂ : (‖z‖⁻¹)^2+1 ≠ 0 := by positivity
  apply Prod.ext
  · change (2 / ((‖z‖⁻¹)^2+1) : ℝ) • z⁻¹ =
      (2 / (‖z‖^2+1) : ℝ) • conj z
    have hi : z⁻¹ = (‖z‖^2)⁻¹ • conj z := by
      rw [Complex.inv_def, Complex.sq_norm, Complex.real_smul, Complex.ofReal_inv]
      exact mul_comm _ _
    rw [hi, smul_smul]
    congr 1
    field_simp
    ring
  · change (((‖z‖⁻¹)^2-1)/((‖z‖⁻¹)^2+1))*1 =
      ((‖z‖^2-1)/(‖z‖^2+1))*(-1)
    field_simp
    ring

#print axioms northChart_zero
#print axioms southChart_zero
#print axioms northChart_inv_eq_southChart


private def inverseStereographicCoord (a : ℝ) (ha : ‖pole a‖ = 1) (z : ℂ) : S :=
  stereoInvFun ha (plane a ((2 : ℝ) • z))

private def readStereographicCoord (a : ℝ) (q : S) : ℂ :=
  (1/2 : ℝ) • horizontalCoordinate a (stereoToFun (pole a) q.val)

private theorem read_invStereo (a : ℝ) (ha : ‖pole a‖ = 1) (z : ℂ) :
    readStereographicCoord a (inverseStereographicCoord a ha z) = z := by
  unfold readStereographicCoord inverseStereographicCoord
  rw [stereo_right_inv, horizontalCoordinate_plane, smul_smul]
  norm_num

private theorem invStereo_read (a : ℝ) (ha : ‖pole a‖ = 1) (ha₀ : a ≠ 0)
    (q : S) (hq : q.val ≠ pole a) :
    inverseStereographicCoord a ha (readStereographicCoord a q) = q := by
  unfold inverseStereographicCoord readStereographicCoord
  rw [smul_smul]
  have h : (2 : ℝ) * (1/2) = 1 := by norm_num
  rw [h, one_smul, plane_horizontalCoordinate a ha₀]
  exact stereo_left_inv ha hq

private theorem chartComplexToFrom (i : Fin 2) (z : ℂ) :
    chartToComplex i (chartFromComplex i z) = z := by
  change affineCoordinates i (fromAffine i (EuclideanSpace.single 0 z)) 0 = z
  rw [affineCoordinates_fromAffine]
  simp

private theorem chartComplexFromTo (i : Fin 2) (p : P) (hp : p ∈ affineDomain i) :
    chartFromComplex i (chartToComplex i p) = p := by
  change fromAffine i (EuclideanSpace.single 0 (affineCoordinates i p 0)) = p
  have h : EuclideanSpace.single 0 (affineCoordinates i p 0) = affineCoordinates i p := by
    ext j
    fin_cases j
    simp
  rw [h, fromAffine_affineCoordinates i p hp]

private theorem chartFromComplex_mem_local (i : Fin 2) (z : ℂ) :
    chartFromComplex i z ∈ affineDomain i := fromAffine_mem i _

private theorem chartFromComplex_inv (z : ℂ) (hz : z ≠ 0) :
    chartFromComplex 0 z⁻¹ = chartFromComplex 1 z := by
  let p := chartFromComplex 0 z⁻¹
  have hp : p ∈ affineDomain (1 : Fin 2) := by
    change (EuclideanSpace.single 0 z⁻¹ : X) ∈ transitionDomain (0 : Fin 2) (1 : Fin 2)
    rw [transitionDomain_zero_one]
    change (EuclideanSpace.single 0 z⁻¹ : X) 0 ≠ 0
    simpa using inv_ne_zero hz
  have hcoord : chartToComplex 1 p = z := by
    change transition (0 : Fin 2) (1 : Fin 2) (EuclideanSpace.single 0 z⁻¹) 0 = z
    rw [transition_zero_one, Ch16ProjectiveOverlap.reciprocalTransition_zero]
    simp
  exact (chartComplexFromTo _ _ hp).symm.trans (congrArg (chartFromComplex 1) hcoord)

/-- Map from the actual projective quotient, defined by its compatible charts. -/
def projectiveToSphere (p : P) : S := by
  classical
  exact if p ∈ affineDomain (0 : Fin 2) then northChart (chartToComplex 0 p)
  else southChart (chartToComplex 1 p)

theorem projectiveToSphere_chart0 (z : ℂ) :
    projectiveToSphere (chartFromComplex 0 z) = northChart z := by
  rw [projectiveToSphere, if_pos (chartFromComplex_mem_local 0 z), chartComplexToFrom]

theorem projectiveToSphere_chart1 (z : ℂ) :
    projectiveToSphere (chartFromComplex 1 z) = southChart z := by
  by_cases hz : z = 0
  · subst z
    have hp : chartFromComplex 1 0 ∉ affineDomain (0 : Fin 2) := by
      change chartFromComplex 1 0 ∈ (affineDomain (0 : Fin 2))ᶜ
      rw [affineDomain_zero_compl]
      exact mem_singleton _
    rw [projectiveToSphere, if_neg hp, chartComplexToFrom]
  · rw [← chartFromComplex_inv z hz, projectiveToSphere_chart0, northChart_inv_eq_southChart z hz]

private theorem projectiveToSphere_bijective : Function.Bijective projectiveToSphere := by
  constructor
  · intro p q he
    by_cases hp : p ∈ affineDomain (0 : Fin 2) <;> by_cases hq : q ∈ affineDomain (0 : Fin 2)
    · rw [projectiveToSphere, if_pos hp, projectiveToSphere, if_pos hq] at he
      have hc := congrArg (readStereographicCoord 1) he
      change readStereographicCoord 1 (inverseStereographicCoord 1 northNorm (chartToComplex 0 p)) =
        readStereographicCoord 1 (inverseStereographicCoord 1 northNorm (chartToComplex 0 q)) at hc
      rw [read_invStereo, read_invStereo] at hc
      rw [← chartComplexFromTo 0 p hp, ← chartComplexFromTo 0 q hq, hc]
    · have hq' : q = chartFromComplex 1 0 := by
        change q ∈ (affineDomain (0 : Fin 2))ᶜ at hq
        rwa [affineDomain_zero_compl] at hq
      rw [hq', projectiveToSphere_chart1, southChart_zero, projectiveToSphere, if_pos hp] at he
      exact (northChart_ne _ he).elim
    · have hp' : p = chartFromComplex 1 0 := by
        change p ∈ (affineDomain (0 : Fin 2))ᶜ at hp
        rwa [affineDomain_zero_compl] at hp
      rw [hp', projectiveToSphere_chart1, southChart_zero, projectiveToSphere, if_pos hq] at he
      exact (northChart_ne _ he.symm).elim
    · have h' (p : P) (hp : p ∉ affineDomain (0 : Fin 2)) : p = chartFromComplex 1 0 := by
        change p ∈ (affineDomain (0 : Fin 2))ᶜ at hp
        rwa [affineDomain_zero_compl] at hp
      exact (h' p hp).trans (h' q hq).symm
  · intro q
    by_cases hq : q = north
    · exact ⟨chartFromComplex 1 0, by rw [projectiveToSphere_chart1,southChart_zero,hq]⟩
    · refine ⟨chartFromComplex 0 (readStereographicCoord 1 q), ?_⟩
      rw [projectiveToSphere_chart0]
      exact invStereo_read 1 northNorm one_ne_zero q (fun h => hq (Subtype.ext h))

/-- Actual equivalence of the homogeneous projective quotient and unit sphere. -/
def projectiveSphereEquiv : P ≃ S :=
  Equiv.ofBijective projectiveToSphere projectiveToSphere_bijective

#print axioms projectiveToSphere_chart0
#print axioms projectiveToSphere_chart1
#print axioms projectiveSphereEquiv


private theorem inverseStereographicCoord_smooth (a : ℝ) (ha : ‖pole a‖ = 1) :
    ContMDiff 𝓘(ℝ, ℂ) IS ∞ (inverseStereographicCoord a ha) := by
  have hlin : ContDiff ℝ ∞ (fun z : ℂ => horiz ((2 : ℝ) • z)) := by
    have hh : ContDiff ℝ ∞ (fun z : ℂ => (2 : ℝ) • z) :=
      ((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ).contDiff
    exact horiz.contDiff.comp hh
  have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
      (fun z : ℂ => stereoInvFunAux (pole a) (horiz ((2 : ℝ) • z))) :=
    ((contDiff_stereoInvFunAux (v := pole a)).comp hlin).contMDiff
  exact h.codRestrict_sphere (fun z => (inverseStereographicCoord a ha z).property)

private theorem northChart_smooth : ContMDiff 𝓘(ℝ, ℂ) IS ∞ northChart :=
  inverseStereographicCoord_smooth 1 northNorm

private theorem southChart_smooth : ContMDiff 𝓘(ℝ, ℂ) IS ∞ southChart :=
  (inverseStereographicCoord_smooth (-1) southNorm).comp
    Complex.conjCLE.toContinuousLinearMap.contDiff.contMDiff

private theorem chartToComplex_smooth (i : Fin 2) :
    ContMDiffOn IP 𝓘(ℝ, ℂ) ∞ (chartToComplex i) (affineDomain i) := by
  have h : ContMDiffOn IP IP ∞ (affineCoordinates i) (affineDomain i) :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨i,rfl⟩ :
      affinePartialHomeomorph i ∈ IsManifold.maximalAtlas IP ∞ P)
  exact (Ch15Wirtinger.dz (0 : Fin 1)).contDiff.contMDiff.comp_contMDiffOn h

private theorem chartFromComplex_smooth (i : Fin 2) :
    ContMDiff 𝓘(ℝ, ℂ) IP ∞ (chartFromComplex i) := by
  have h : ContMDiffOn IP IP ∞ (fromAffine i) univ :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨i,rfl⟩ :
      affinePartialHomeomorph i ∈ IsManifold.maximalAtlas IP ∞ P)
  have heq : (fun z : ℂ => EuclideanSpace.single (0 : Fin 1) z) =
      fun z => WithLp.toLp 2 (fun _ : Fin 1 => z) := by
    funext z
    ext j
    fin_cases j
    simp
  have hlin : ContDiff ℝ ∞ (fun z : ℂ => EuclideanSpace.single (0 : Fin 1) z) := by
    rw [heq]
    have hd : ContDiff ℝ ∞ (fun z : ℂ => fun _ : Fin 1 => z) :=
      contDiff_pi.mpr (fun _ => contDiff_id)
    rw [← PiLp.coe_symm_continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℂ)]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℂ)).symm.contDiff.comp hd
  exact (contMDiffOn_univ.mp h).comp hlin.contMDiff

theorem projectiveToSphere_smooth : ContMDiff IP IS ∞ projectiveToSphere := by
  intro p
  obtain ⟨i,hi⟩ := exists_mem_affineDomain p
  fin_cases i
  · have h := northChart_smooth.comp_contMDiffOn (chartToComplex_smooth 0)
    have hh := h.congr (fun q hq => by
      change projectiveToSphere q = northChart (chartToComplex 0 q)
      rw [← projectiveToSphere_chart0, chartComplexFromTo 0 q hq])
    exact hh.contMDiffAt ((affineDomain_isOpen 0).mem_nhds hi)
  · have h := southChart_smooth.comp_contMDiffOn (chartToComplex_smooth 1)
    have hh := h.congr (fun q hq => by
      change projectiveToSphere q = southChart (chartToComplex 1 q)
      rw [← projectiveToSphere_chart1, chartComplexFromTo 1 q hq])
    exact hh.contMDiffAt ((affineDomain_isOpen 1).mem_nhds hi)

private theorem readStereographicCoord_smoothOn (a : ℝ) (ha : ‖pole a‖ = 1) :
    ContMDiffOn IS 𝓘(ℝ, ℂ) ∞ (readStereographicCoord a)
      {⟨pole a, by simpa using ha⟩}ᶜ := by
  have hS : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, (ℝ ∙ pole a)ᗮ) ∞
      (stereoToFun (pole a)) {x : E | innerSL ℝ (pole a) x ≠ 1} :=
    contDiffOn_stereoToFun.contMDiffOn
  have hV : ContMDiff IS 𝓘(ℝ, E) ∞ (fun q : S => q.val) := contMDiff_coe_sphere
  have hmap : MapsTo (fun q : S => q.val)
      ({(⟨pole a, by simpa using ha⟩ : S)}ᶜ)
      {x : E | innerSL ℝ (pole a) x ≠ 1} := by
    intro q hq
    change innerSL ℝ (pole a) q.val ≠ 1
    intro hh
    have hqNorm : ‖q.val‖ = 1 := by simp
    have he : pole a = q.val := (inner_eq_one_iff_of_norm_eq_one ha hqNorm).mp hh
    exact hq (Subtype.ext he.symm)
  have h := hS.comp hV.contMDiffOn hmap
  exact (((1/2 : ℝ) • horizontalCoordinate a).contDiff.contMDiff).comp_contMDiffOn h

private theorem inverse_eq_north (q : S) (hq : q ≠ north) :
    projectiveSphereEquiv.symm q = chartFromComplex 0 (readStereographicCoord 1 q) := by
  apply projectiveSphereEquiv.injective
  rw [Equiv.apply_symm_apply]
  change q = projectiveToSphere (chartFromComplex 0 (readStereographicCoord 1 q))
  rw [projectiveToSphere_chart0]
  exact (invStereo_read 1 northNorm one_ne_zero q (fun h => hq (Subtype.ext h))).symm

private theorem inverse_eq_south (q : S) (hq : q ≠ south) :
    projectiveSphereEquiv.symm q = chartFromComplex 1 (conj (readStereographicCoord (-1) q)) := by
  apply projectiveSphereEquiv.injective
  rw [Equiv.apply_symm_apply]
  change q = projectiveToSphere (chartFromComplex 1 (conj (readStereographicCoord (-1) q)))
  rw [projectiveToSphere_chart1]
  change q = inverseStereographicCoord (-1) southNorm (conj (conj (readStereographicCoord (-1) q)))
  rw [starRingEnd_self_apply]
  exact (invStereo_read (-1) southNorm (by norm_num) q (fun h => hq (Subtype.ext h))).symm

theorem projectiveSphereEquiv_inv_smooth : ContMDiff IS IP ∞ (projectiveSphereEquiv.symm : S → P) := by
  intro q
  by_cases hq : q = north
  · have hs : q ∈ ({south}ᶜ : Set S) := by
      subst q
      exact north_ne_south
    have hC : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => conj z) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.contMDiff
    have h := ((chartFromComplex_smooth 1).comp hC).comp_contMDiffOn
      (readStereographicCoord_smoothOn (-1) southNorm)
    have hh := h.congr (fun q hq => inverse_eq_south q hq)
    exact hh.contMDiffAt (isOpen_compl_singleton.mem_nhds hs)
  · have h := (chartFromComplex_smooth 0).comp_contMDiffOn
      (readStereographicCoord_smoothOn 1 northNorm)
    have hh := h.congr (fun q hq => inverse_eq_north q hq)
    exact hh.contMDiffAt (isOpen_compl_singleton.mem_nhds hq)

/-- Homework 11 item 2: genuine real smooth diffeomorphism between the
actual complex projective line and the actual unit two-sphere. -/
def projectiveSphereDiffeomorph : P ≃ₘ⟮IP, IS⟯ S where
  toEquiv := projectiveSphereEquiv
  contMDiff_toFun := projectiveToSphere_smooth
  contMDiff_invFun := projectiveSphereEquiv_inv_smooth

#print axioms projectiveToSphere_smooth
#print axioms projectiveSphereEquiv_inv_smooth
#print axioms projectiveSphereDiffeomorph


/-- The usual real Euclidean unit sphere, with coordinates x, y, and height. -/
abbrev StandardUnitSphere := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "T" => StandardUnitSphere
local instance : Fact (Module.finrank ℝ V = 2 + 1) := ⟨by simp⟩

/-- The ordered Cartesian axes are (1,0), (i,0), (0,1). -/
def toCartesian : E ≃ₗᵢ[ℝ] V :=
  ((Complex.orthonormalBasisOneI.prod (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex
    (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3)).repr

private def sphereCartesianEquiv : S ≃ T where
  toFun q := ⟨toCartesian q.val, by simp⟩
  invFun q := ⟨toCartesian.symm q.val, by simp⟩
  left_inv q := Subtype.ext (toCartesian.symm_apply_apply q.val)
  right_inv q := Subtype.ext (toCartesian.apply_symm_apply q.val)

/-- Passing from complex-horizontal coordinates to literal real Cartesian coordinates
is itself a smooth isometric sphere diffeomorphism. -/
def sphereCartesianDiffeomorph : S ≃ₘ⟮IS, IS⟯ T where
  toEquiv := sphereCartesianEquiv
  contMDiff_toFun := by
    have h₁ : ContMDiff IS 𝓘(ℝ, E) ∞ (fun q : S => q.val) := contMDiff_coe_sphere
    have h₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ toCartesian := toCartesian.contDiff.contMDiff
    exact (h₂.comp h₁).codRestrict_sphere (fun q => (sphereCartesianEquiv q).property)
  contMDiff_invFun := by
    have h₁ : ContMDiff IS 𝓘(ℝ, V) ∞ (fun q : T => q.val) := contMDiff_coe_sphere
    have h₂ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ toCartesian.symm :=
      toCartesian.symm.contDiff.contMDiff
    exact (h₂.comp h₁).codRestrict_sphere (fun q => (sphereCartesianEquiv.symm q).property)

/-- The book's diffeomorphism with the literal standard S² in real Euclidean 3-space. -/
def projectiveStandardSphereDiffeomorph : P ≃ₘ⟮IP, IS⟯ T :=
  projectiveSphereDiffeomorph.trans sphereCartesianDiffeomorph

#print axioms sphereCartesianDiffeomorph
#print axioms projectiveStandardSphereDiffeomorph

end CannasHarness.Smooth.Ch15CP1Sphere
