import CannasHarness.Chapter24ActualHW18OriginalEnergyMomentumClassification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle Topology
open CannasHarness.Smooth.Ch24HW18

namespace CannasHW18Exercise9OriginalGate

attribute [local instance] finrank_real_complex_fact'
local instance rawPhaseFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IC" => 𝓡 1
local notation "JK" => ModelWithCorners.prod (𝓡 1) (𝓡 1)
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

theorem unsupplied_minimum_and_exact_attainment (j : ℝ) (hj : j ≠ 0) :
    ∃ c ∈ Ioo (-1 : ℝ) 1, IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c ∧
      ∀ h : ℝ, Nonempty {p : Phase // (actualSphericalPendulumEnergy p,nativeAngularMomentum p) = (h,j)} ↔
        sphericalEffectiveHeightPotential j c ≤ h := by
  obtain ⟨c,hc,_⟩ := actualSphericalEnergyMomentum_original_trichotomy hj
  exact ⟨c,hc.1,hc.2.1,hc.2.2.1⟩

theorem no_circle_or_torus_below_bottom (j c h : ℝ) (hj : j ≠ 0)
    (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c)
    (hh : h < sphericalEffectiveHeightPotential j c) :
    IsEmpty {p : Phase // (actualSphericalPendulumEnergy p,nativeAngularMomentum p) = (h,j)} :=
  actualEnergyMomentumLower_empty hj hm hh

theorem printed_unqualified_dichotomy_omits_real_empty_values (j : ℝ) (hj : j ≠ 0) :
    ∃ h : ℝ, (¬ Nonempty (Circle ≃ₜ ActualSphericalEnergyMomentumLevel j h)) ∧
      ¬ Nonempty ((Circle × Circle) ≃ₜ ActualSphericalEnergyMomentumLevel j h) := by
  obtain ⟨h,he⟩ := actualSphericalEnergyMomentum_unattained_example hj
  exact ⟨h,fun ⟨e⟩ => he.false (e 1),fun ⟨e⟩ => he.false (e (1,1))⟩

theorem genuine_bottom_smooth_circle_and_original_horizontal_motion (j c : ℝ) (hj : j ≠ 0)
    (hc : c ∈ Ioo (-1 : ℝ) 1) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c) :
    (∃ e : Circle ≃ₜ {p : Phase // (actualSphericalPendulumEnergy p,nativeAngularMomentum p) =
          (sphericalEffectiveHeightPotential j c,j)},
      ContMDiff IC PhaseI ∞ (fun g => (e g).val) ∧ IsEmbedding (fun g => (e g).val) ∧
      ∀ g, Injective (mfderiv IC PhaseI (fun x => (e x).val) g)) ∧
    (∀ t₀ : ℝ, ∃ q : MomentumLevel j,
      IsActualReducedPendulumEquilibrium hj (pendulumOrbitProjection q) ∧
      IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (actualPendulumRelativeOrbit hj q t₀ t).val) univ ∧
      range (fun t => (actualPendulumRelativeOrbit hj q t₀ t).val) =
        {p : Phase | (actualSphericalPendulumEnergy p,nativeAngularMomentum p) =
          (sphericalEffectiveHeightPotential j c,j)} ∧
      range (fun t => (actualPendulumRelativeOrbit hj q t₀ t).val.proj) = {x : Sphere | axialHeight x = c}) := by
  have h := actualSphericalBottomCircle_original hj hc hm
  exact ⟨h.1,h.2 hj⟩

theorem genuine_regular_embedded_torus_projects_onto_entire_annulus (j c h : ℝ) (hj : j ≠ 0)
    (hc : c ∈ Ioo (-1 : ℝ) 1) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c)
    (hh : sphericalEffectiveHeightPotential j c < h) :
    ∃ a b : ℝ, -1 < a ∧ a < c ∧ c < b ∧ b < 1 ∧
      (∃ e : (Circle × Circle) ≃ₜ {p : Phase // (actualSphericalPendulumEnergy p,nativeAngularMomentum p) = (h,j)},
        ContMDiff JK PhaseI ∞ (fun g => (e g).val) ∧ IsEmbedding (fun g => (e g).val) ∧
        ∀ g, Injective (mfderiv JK PhaseI (fun x => (e x).val) g)) ∧
      (∀ p : {p : Phase // (actualSphericalPendulumEnergy p,nativeAngularMomentum p) = (h,j)},
        Surjective (mfderiv IP JP (fun x => (actualSphericalPendulumEnergy x,nativeAngularMomentum x)) p.val)) ∧
      range (fun p : {p : Phase // (actualSphericalPendulumEnergy p,nativeAngularMomentum p) = (h,j)} => p.val.proj)
        = {x : Sphere | a ≤ axialHeight x ∧ axialHeight x ≤ b} ∧
      Nonempty ((Circle × Icc a b) ≃ₜ {x : Sphere // a ≤ axialHeight x ∧ axialHeight x ≤ b}) := by
  obtain ⟨D,hD,hT,hReg,hProjection,hAnnulus⟩ := actualSphericalUpperTorus_original hj hc hm hh
  exact ⟨D.lower,D.upper,D.lower_mem.1,hD.1,hD.2,D.upper_mem.2,hT,hReg,hProjection,hAnnulus⟩

#print axioms unsupplied_minimum_and_exact_attainment
#print axioms no_circle_or_torus_below_bottom
#print axioms printed_unqualified_dichotomy_omits_real_empty_values
#print axioms genuine_bottom_smooth_circle_and_original_horizontal_motion
#print axioms genuine_regular_embedded_torus_projects_onto_entire_annulus
end CannasHW18Exercise9OriginalGate
