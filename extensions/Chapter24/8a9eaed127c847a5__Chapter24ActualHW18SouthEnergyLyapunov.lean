import CannasHarness.Chapter24ActualHW18AmbientCotangentRestriction
import CannasHarness.Chapter24ActualHW18EnergyCriticalPoles
import Mathlib.Analysis.Calculus.MeanValue

/-! The exact energy well and Lyapunov stability on the native round
cotangent phase space. The topology is controlled in both the base and
fiber, not merely by the configuration height. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace Topology
open Set Filter Function Bundle ContinuousLinearMap Metric
namespace CannasHarness.Smooth.Ch24HW18

local instance southEnergyFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

theorem southPole_squared_ambient_distance (q : Sphere) :
    ‖q.val-southPole.val‖^2 = 2*(axialHeight q+1) := by
  have hH : horizontal (q.val - southPole.val) = horizontal q.val := by
    apply Complex.ext <;> simp [horizontal,southPole]
  have hz : (q.val - southPole.val) 2 = axialHeight q+1 := by
    simp [southPole,sub_eq_add_neg]
  have h := horizontal_norm_split (q.val - southPole.val)
  have hq := horizontal_norm_split q.val
  have hn : ‖q.val‖ = 1 := mem_sphere_zero_iff_norm.mp q.property
  rw [hH,hz] at h
  rw [hn,← axialHeight_apply] at hq
  nlinarith only [h,hq]

theorem actualPendulumSouth_energy_well (p : Phase) :
    actualSphericalPendulumEnergy p+1 =
      (‖actualPendulumAmbientMetricDual p‖^2+‖p.proj.val-southPole.val‖^2)/2 := by
  rw [southPole_squared_ambient_distance]
  change ‖actualPendulumAmbientMetricDual p‖^2/2+axialHeight p.proj+1 =
    (‖actualPendulumAmbientMetricDual p‖^2+2*(axialHeight p.proj+1))/2
  ring

theorem actualPendulumSouth_global_minimum (p : Phase) : -1 ≤ actualSphericalPendulumEnergy p := by
  linarith only [actualPendulumSouth_energy_well p,sq_nonneg ‖actualPendulumAmbientMetricDual p‖,
    sq_nonneg ‖p.proj.val-southPole.val‖]

theorem actualPendulumSouth_minimum_iff (p : Phase) :
    actualSphericalPendulumEnergy p = -1 ↔ p = sphericalSouthEquilibrium := by
  constructor
  · intro h
    have he := actualPendulumSouth_energy_well p
    rw [h] at he
    have h0 : ‖actualPendulumAmbientMetricDual p‖^2 = 0 ∧ ‖p.proj.val-southPole.val‖^2 = 0 := by
      constructor <;> linarith only [he,sq_nonneg ‖actualPendulumAmbientMetricDual p‖,
        sq_nonneg ‖p.proj.val-southPole.val‖]
    have hW := norm_eq_zero.1 (sq_eq_zero_iff.1 h0.1)
    have hS : p.proj = southPole := Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h0.2)))
    have ha := (actualPendulumAmbientMetricDual_eq_zero_iff p).1 hW
    exact Bundle.TotalSpace.ext hS (heq_of_eq ha)
  · rintro rfl
    have hw : actualPendulumAmbientMetricDual sphericalSouthEquilibrium = 0 :=
      (actualPendulumAmbientMetricDual_eq_zero_iff _).2 rfl
    have he := actualPendulumSouth_energy_well sphericalSouthEquilibrium
    change actualSphericalPendulumEnergy sphericalSouthEquilibrium+1 =
      (‖actualPendulumAmbientMetricDual sphericalSouthEquilibrium‖^2+‖southPole.val-southPole.val‖^2)/2 at he
    rw [hw,sub_self,norm_zero] at he
    linarith only [he]

theorem actualPhaseFromAmbientVelocity_zero_south :
    actualPhaseFromAmbientVelocity (southPole,0) = sphericalSouthEquilibrium := by
  apply Bundle.TotalSpace.ext
  · rfl
  apply heq_of_eq
  apply ContinuousLinearMap.ext
  intro v
  change ⟪(0 : Ambient),sphereInclusionDerivative southPole v⟫_ℝ = (0 : DualModel) v
  simp

theorem actualSphericalPendulumEnergy_well_neighborhood (W : Set Phase)
    (hW : IsOpen W) (hs : sphericalSouthEquilibrium ∈ W) :
    ∃ ε > (0 : ℝ), {p : Phase | actualSphericalPendulumEnergy p < -1+ε} ⊆ W := by
  let C := actualPhaseFromAmbientVelocity
  have hC : C (southPole,0) ∈ W := by
    change actualPhaseFromAmbientVelocity (southPole,0) ∈ W
    rwa [actualPhaseFromAmbientVelocity_zero_south]
  have hO : IsOpen (C ⁻¹' W) := hW.preimage actualPhaseFromAmbientVelocity_continuous
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hC)
  refine ⟨δ^2/2,by positivity,?_⟩
  intro p hp
  let w := actualPendulumAmbientMetricDual p
  have hD := actualPendulumSouth_energy_well p
  change actualSphericalPendulumEnergy p < -1+δ^2/2 at hp
  have hw : ‖w‖ < δ := by
    by_contra! h
    nlinarith only [hD,hp,mul_nonneg (norm_nonneg w) (sub_nonneg.2 h),
      sq_nonneg ‖p.proj.val-southPole.val‖,mul_nonneg hδ.le (sub_nonneg.2 h)]
  have hq : ‖p.proj.val-southPole.val‖ < δ := by
    by_contra! h
    nlinarith only [hD,hp,mul_nonneg (norm_nonneg (p.proj.val-southPole.val)) (sub_nonneg.2 h),
      sq_nonneg ‖w‖,mul_nonneg hδ.le (sub_nonneg.2 h)]
  have hm : (p.proj,w) ∈ ball (southPole,0) δ := by
    change max (dist p.proj southPole) (dist w (0 : Ambient)) < δ
    exact max_lt (by simpa only [Subtype.dist_eq,dist_eq_norm] using hq) (by rwa [dist_zero_right])
  have hz : C (p.proj,w) ∈ W := hd hm
  change actualPhaseFromAmbientVelocity (p.proj,actualPendulumAmbientMetricDual p) ∈ W at hz
  rw [actualPhaseFromAmbientVelocity_recovers p] at hz
  exact hz

theorem actualSphericalPendulumEnergy_closed_sublevel_compact (c : ℝ) :
    IsCompact {p : Phase | actualSphericalPendulumEnergy p ≤ c} := by
  let C := actualPhaseFromAmbientVelocity
  let K : Set (Sphere × Ambient) := univ ×ˢ closedBall (0 : Ambient) (Real.sqrt (max 0 (2*(c+1))))
  haveI : CompactSpace Sphere := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : Ambient) 1)
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  refine (hK.image actualPhaseFromAmbientVelocity_continuous).of_isClosed_subset
    (isClosed_le actualSphericalPendulumEnergy_smooth_all.continuous continuous_const) ?_
  intro p hp
  let w := actualPendulumAmbientMetricDual p
  refine ⟨(p.proj,w),⟨mem_univ _,?_⟩,actualPhaseFromAmbientVelocity_recovers p⟩
  rw [mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg w) (le_max_left _ _)]
  have hh := actualPendulumSouth_energy_well p
  change actualSphericalPendulumEnergy p ≤ c at hp
  exact (show ‖w‖^2 ≤ 2*(c+1) by nlinarith only [hh,hp,sq_nonneg ‖p.proj.val-southPole.val‖]).trans
    (le_max_right _ _)

theorem actualSphericalPendulumEnergy_derivative_zero_on_trajectory
    {f : ℝ → Phase} {U : Set ℝ} (hf : IsActualOriginalSphericalPendulumIntegralCurveOn f U)
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (actualSphericalPendulumEnergy ∘ f) 0 t := by
  let v : PendulumPhaseModel := mfderiv JR IP f t (1 : ℝ)
  have h := mfderiv_comp t (hf t ht).2.1 (hf t ht).1
  rw [mfderiv_eq_fderiv] at h
  have hh := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
  have h0 : deriv (actualSphericalPendulumEnergy ∘ f) t = 0 := by
    change deriv (actualSphericalPendulumEnergy ∘ f) t = mfderiv IP JR actualSphericalPendulumEnergy (f t) v at hh
    rw [hh,← (hf t ht).2.2 v]
    exact (nativeSphericalPendulumCanonical (f t)).map_eq_zero_of_eq ![v,v]
      (i := 0) (j := 1) rfl (by decide)
  have hd : DifferentiableAt ℝ (actualSphericalPendulumEnergy ∘ f) t :=
    (mdifferentiableAt_iff_differentiableAt.1 ((hf t ht).2.1.comp t (hf t ht).1))
  simpa only [h0] using hd.hasDerivAt

theorem actualSphericalPendulumEnergy_conserved_on_trajectory
    {f : ℝ → Phase} {U : Set ℝ} (hU : IsOpen U) (hI : OrdConnected U)
    (hf : IsActualOriginalSphericalPendulumIntegralCurveOn f U)
    {t₀ t : ℝ} (h₀ : t₀ ∈ U) (ht : t ∈ U) :
    actualSphericalPendulumEnergy (f t) = actualSphericalPendulumEnergy (f t₀) :=
  hU.is_const_of_deriv_eq_zero hI.isPreconnected
    (fun _ hx => (actualSphericalPendulumEnergy_derivative_zero_on_trajectory hf hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (actualSphericalPendulumEnergy_derivative_zero_on_trajectory hf hx).deriv)
    ht h₀

def ActualSphericalPendulumLyapunovStable (p : Phase) : Prop :=
  ∀ W : Set Phase, IsOpen W → p ∈ W →
    ∃ V : Set Phase, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧
      ∀ (f : ℝ → Phase) (U : Set ℝ), IsOpen U → OrdConnected U →
        IsActualOriginalSphericalPendulumIntegralCurveOn f U →
          ∀ t₀ ∈ U, f t₀ ∈ V → ∀ t ∈ U, f t ∈ W

theorem actualSphericalPendulumSouth_LyapunovStable :
    ActualSphericalPendulumLyapunovStable sphericalSouthEquilibrium := by
  intro W hW h0
  obtain ⟨ε,hε,hs⟩ := actualSphericalPendulumEnergy_well_neighborhood W hW h0
  let V := {p : Phase | actualSphericalPendulumEnergy p < -1+ε}
  refine ⟨V,isOpen_lt actualSphericalPendulumEnergy_smooth_all.continuous continuous_const,?_,hs,?_⟩
  · change actualSphericalPendulumEnergy sphericalSouthEquilibrium < -1+ε
    rw [(actualPendulumSouth_minimum_iff _).2 rfl]
    linarith
  · intro f U hU hI hf t₀ ht₀ hV t ht
    apply hs
    change actualSphericalPendulumEnergy (f t) < -1+ε
    rw [actualSphericalPendulumEnergy_conserved_on_trajectory hU hI hf ht₀ ht]
    exact hV

#print axioms southPole_squared_ambient_distance
#print axioms actualPendulumSouth_energy_well
#print axioms actualPendulumSouth_minimum_iff
#print axioms actualSphericalPendulumEnergy_well_neighborhood
#print axioms actualSphericalPendulumEnergy_closed_sublevel_compact
#print axioms actualSphericalPendulumEnergy_derivative_zero_on_trajectory
#print axioms actualSphericalPendulumEnergy_conserved_on_trajectory
#print axioms actualSphericalPendulumSouth_LyapunovStable
end CannasHarness.Smooth.Ch24HW18
