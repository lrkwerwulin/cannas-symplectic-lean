import CannasHarness.Chapter24ActualHW18NorthSeparatrixScalars
import CannasHarness.Chapter24ActualHW18SouthEnergyLyapunov

/-! A genuine original zero-angular-momentum integral curve leaves
the inverted equilibrium. Its approach to the pole is verified in the
actual cotangent bundle topology; no singular height chart is extended. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Bundle ContinuousLinearMap Metric
namespace CannasHarness.Smooth.Ch24HW18

local instance nativeNorthSeparatrixFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

def northSeparatrixHeightPoint (t : ℝ) : AxialHeightDomain :=
  if h : t < 0 then ⟨northSeparatrixHeight t,northSeparatrixHeight_bounds h⟩
  else ⟨0,by change (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1; norm_num⟩

theorem northSeparatrixHeightPoint_val {t : ℝ} (ht : t < 0) :
    (northSeparatrixHeightPoint t).val = northSeparatrixHeight t := by
  simp [northSeparatrixHeightPoint,ht]

theorem northSeparatrixHeightPoint_hasMFDerivAt {t : ℝ} (ht : t < 0) :
    HasMFDerivAt JR JR northSeparatrixHeightPoint t (ContinuousLinearMap.toSpanSingleton ℝ
      ((1-northSeparatrixHeight t^2)*northSeparatrixCoheight t)) := by
  have hE : northSeparatrixHeight =ᶠ[𝓝 t] (Subtype.val ∘ northSeparatrixHeightPoint) := by
    filter_upwards [Iio_mem_nhds ht] with r hr
    exact (northSeparatrixHeightPoint_val hr).symm
  have hS : ContMDiffAt JR JR ∞ northSeparatrixHeightPoint t := by
    apply (ContMDiffAt.subtypeVal_comp_iff AxialHeightDomain northSeparatrixHeightPoint t).1
    exact (northSeparatrixHeight_contDiff.contMDiff.contMDiffAt :
      ContMDiffAt JR JR ∞ northSeparatrixHeight t).congr_of_eventuallyEq hE.symm
  have hA := hS.mdifferentiableAt (by simp)
  have hF := (northSeparatrixHeight_hasDerivAt ht).hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq hE.symm
  have hG := (axialHeightSubtype_hasMFDeriv (northSeparatrixHeightPoint t)).comp t hA.hasMFDerivAt
  have he := hG.mfderiv.symm.trans hF.mfderiv
  change (ContinuousLinearMap.id ℝ ℝ).comp (mfderiv JR JR northSeparatrixHeightPoint t) =
    ContinuousLinearMap.toSpanSingleton ℝ ((1-northSeparatrixHeight t^2)*northSeparatrixCoheight t) at he
  rw [ContinuousLinearMap.id_comp] at he
  rw [← he]
  exact hA.hasMFDerivAt

def northSeparatrixParameters (t : ℝ) : PendulumVaryingCoordinates :=
  ((0,(northSeparatrixHeightPoint t,northSeparatrixCoheight t)),0)

theorem northSeparatrixParameters_velocity {t : ℝ} (ht : t < 0) :
    MDifferentiableAt JR JF northSeparatrixParameters t ∧
    mfderiv JR JF northSeparatrixParameters t (1 : ℝ) =
      sphericalVaryingHamiltonianVector (includeVaryingCoordinates (northSeparatrixParameters t)) := by
  let Z := northSeparatrixHeight
  let K := northSeparatrixCoheight
  let DZ := ContinuousLinearMap.toSpanSingleton ℝ ((1-Z t^2)*K t)
  let DK := ContinuousLinearMap.toSpanSingleton ℝ (Z t*K t^2-1)
  let O : ℝ →L[ℝ] ℝ := 0
  let D : ℝ →L[ℝ] PendulumVaryingModel := (O.prod (DZ.prod DK)).prod O
  have hb : HasMFDerivAt JR JR (fun _ : ℝ => (0 : ℝ)) t O := hasMFDerivAt_const 0 t
  have hz : HasMFDerivAt JR JR northSeparatrixHeightPoint t DZ := northSeparatrixHeightPoint_hasMFDerivAt ht
  have hk : HasMFDerivAt JR JR K t DK := (northSeparatrixCoheight_hasDerivAt ht).hasFDerivAt.hasMFDerivAt
  have hD : HasMFDerivAt JR JF northSeparatrixParameters t D := by
    rw [pendulumVaryingModel_withCorners,pendulumAngularModel_withCorners]
    exact (hb.prodMk (hz.prodMk hk)).prodMk hb
  refine ⟨hD.mdifferentiableAt,?_⟩
  have hv := congrArg (fun L : ℝ →L[ℝ] PendulumVaryingModel => L (1 : ℝ)) hD.mfderiv
  refine hv.trans ?_
  have hzv := northSeparatrixHeightPoint_val ht
  change ((0,(DZ 1,DK 1)),(0 : ℝ)) =
    ((0/(1-(northSeparatrixHeightPoint t).val^2),
      ((1-(northSeparatrixHeightPoint t).val^2)*K t,
        (northSeparatrixHeightPoint t).val*K t^2-
          (1+0^2*(northSeparatrixHeightPoint t).val/(1-(northSeparatrixHeightPoint t).val^2)^2))),0)
  rw [hzv]
  simp [DZ,DK,Z,ContinuousLinearMap.toSpanSingleton_apply]

def actualNorthSeparatrix : ℝ → Phase := varyingMomentumAngle 1 ∘ northSeparatrixParameters

theorem actualNorthSeparatrix_is_trajectory :
    IsActualOriginalSphericalPendulumIntegralCurveOn actualNorthSeparatrix (Iio 0) := by
  intro t ht
  let Q := northSeparatrixParameters
  let F := varyingMomentumAngle 1
  have hQ := northSeparatrixParameters_velocity ht
  have hF : MDifferentiableAt JF IP F (Q t) :=
    (varyingMomentumAngle_smooth_native 1).contMDiffAt.mdifferentiableAt (by simp)
  refine ⟨hF.comp t hQ.1,?_⟩
  have hc := mfderiv_comp t hF hQ.1
  let L : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F (Q t)
  let D : ℝ →L[ℝ] PendulumVaryingModel := mfderiv JR JF Q t
  change (mfderiv JR IP (F ∘ Q) t : ℝ →L[ℝ] PendulumPhaseModel) = L.comp D at hc
  have hv := congrArg (fun K : ℝ →L[ℝ] PendulumPhaseModel => K (1 : ℝ)) hc
  change mfderiv JR IP (F ∘ Q) t (1 : ℝ) = L (D 1) at hv
  have hD : D 1 = sphericalVaryingHamiltonianVector (includeVaryingCoordinates (Q t)) := hQ.2
  change IsActualSphericalPendulumHamiltonianVector (F (Q t)) (mfderiv JR IP (F ∘ Q) t (1 : ℝ))
  rw [hv,hD]
  exact varyingMomentumAngle_hamiltonianVector 1 (Q t)

theorem actualNorthSeparatrix_phase (t : ℝ) :
    actualNorthSeparatrix t = meridianCotangentPoint
      (northSeparatrixHeightPoint t) 0 (northSeparatrixCoheight t) := by
  change cotangentTurn (Circle.exp 0 * 1) (meridianCotangentPoint
    (northSeparatrixHeightPoint t) 0 (northSeparatrixCoheight t)) = _
  rw [Circle.exp_zero,mul_one,cotangentTurn_one]

theorem actualNorthSeparatrix_configuration_height {t : ℝ} (ht : t < 0) :
    axialHeight (actualNorthSeparatrix t).proj = northSeparatrixHeight t := by
  rw [actualNorthSeparatrix_phase]
  exact northSeparatrixHeightPoint_val ht

theorem northMeridian_tendsto_native_northPole :
    Tendsto (bandMeridian ∘ northSeparatrixHeightPoint) atBot (𝓝 northPole) := by
  let F : ℝ → Ambient := fun z => WithLp.toLp 2 ![axialRadius z,0,z]
  have hF : Continuous F := by
    have hR : Continuous axialRadius := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
    have h0 : Continuous (fun z : ℝ => (![axialRadius z,0,z] : Fin 3 → ℝ)) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact hR
      · exact continuous_const
      · exact continuous_id
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp h0
  have hE : F 1 = northPole.val := by
    ext i
    fin_cases i <;> simp [F,axialRadius,northPole]
  have hA : Tendsto (F ∘ northSeparatrixHeight) atBot (𝓝 northPole.val) := by
    rw [← hE]
    exact hF.continuousAt.tendsto.comp northSeparatrix_scalars_tendsto.1
  apply tendsto_subtype_rng.2
  apply hA.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
  change F (northSeparatrixHeight t) = F ((northSeparatrixHeightPoint t).val)
  rw [northSeparatrixHeightPoint_val ht]

theorem actualNorthSeparatrix_tendsto_north :
    Tendsto actualNorthSeparatrix atBot (𝓝 sphericalNorthEquilibrium) := by
  have hQ := northMeridian_tendsto_native_northPole
  have hK : Tendsto (fun t => northSeparatrixCoheight t • ambientCoord 2) atBot
      (𝓝 ((-1 : ℝ) • ambientCoord 2)) :=
    northSeparatrix_scalars_tendsto.2.smul tendsto_const_nhds
  have hN : restrictPendulumCovector (northPole,(-1 : ℝ) • ambientCoord 2) = sphericalNorthEquilibrium := by
    apply Bundle.TotalSpace.ext
    · rfl
    apply heq_of_eq
    apply ContinuousLinearMap.ext
    intro v
    change (-1 : ℝ)*(sphereInclusionDerivative northPole v) 2 = 0
    rw [sphereInclusionDerivative_vertical_zero_at_poles northPole northPole_horizontal,mul_zero]
  rw [← hN]
  have h := restrictPendulumCovector_continuous.continuousAt.tendsto.comp (hQ.prodMk_nhds hK)
  apply h.congr'
  filter_upwards [] with t
  change restrictPendulumCovector (bandMeridian (northSeparatrixHeightPoint t),
    northSeparatrixCoheight t • ambientCoord 2) = actualNorthSeparatrix t
  rw [restrictPendulumCovector_meridian,actualNorthSeparatrix_phase]

theorem actualSphericalPendulumNorth_forward_escape :
    ∃ W : Set Phase, IsOpen W ∧ sphericalNorthEquilibrium ∈ W ∧
      ∀ V : Set Phase, IsOpen V → sphericalNorthEquilibrium ∈ V →
        ∃ t₀ : ℝ, t₀ < -1 ∧ actualNorthSeparatrix t₀ ∈ V ∧
           actualNorthSeparatrix (-1) ∉ W := by
  let Z : Phase → ℝ := axialHeight ∘ (fun p : Phase => p.proj)
  let W : Set Phase := {p | northSeparatrixHeight (-1) < Z p}
  have hZ : Continuous Z := axialHeight_smooth.continuous.comp actualPhaseProjection_smooth.continuous
  refine ⟨W,isOpen_lt continuous_const hZ,?_,?_⟩
  · have h : Z sphericalNorthEquilibrium = 1 := by
      change axialHeight northPole = 1
      simp [northPole]
    change northSeparatrixHeight (-1) < Z sphericalNorthEquilibrium
    rw [h]
    exact northSeparatrixHeight_lt_one _
  · intro V hV hn
    obtain ⟨t₀,h0,h1⟩ := ((eventually_lt_atBot (-1 : ℝ)).and
      (actualNorthSeparatrix_tendsto_north (hV.mem_nhds hn))).exists
    refine ⟨t₀,h0,h1,?_⟩
    change ¬ northSeparatrixHeight (-1) < axialHeight (actualNorthSeparatrix (-1)).proj
    rw [actualNorthSeparatrix_configuration_height (by norm_num : (-1 : ℝ) < 0)]
    exact lt_irrefl _

theorem actualSphericalPendulumNorth_not_LyapunovStable :
    ¬ ActualSphericalPendulumLyapunovStable sphericalNorthEquilibrium := by
  intro h
  obtain ⟨W,hW,hn,hEsc⟩ := actualSphericalPendulumNorth_forward_escape
  obtain ⟨V,hV,hVn,_,hStay⟩ := h W hW hn
  obtain ⟨t₀,ht₀,h0,h1⟩ := hEsc V hV hVn
  exact h1 (hStay actualNorthSeparatrix (Iio 0) isOpen_Iio inferInstance
    actualNorthSeparatrix_is_trajectory t₀ (lt_trans ht₀ (by norm_num)) h0 (-1) (by norm_num))

#print axioms northSeparatrixHeightPoint_hasMFDerivAt
#print axioms northSeparatrixParameters_velocity
#print axioms actualNorthSeparatrix_is_trajectory
#print axioms northMeridian_tendsto_native_northPole
#print axioms actualNorthSeparatrix_tendsto_north
#print axioms actualSphericalPendulumNorth_forward_escape
#print axioms actualSphericalPendulumNorth_not_LyapunovStable
end CannasHarness.Smooth.Ch24HW18
