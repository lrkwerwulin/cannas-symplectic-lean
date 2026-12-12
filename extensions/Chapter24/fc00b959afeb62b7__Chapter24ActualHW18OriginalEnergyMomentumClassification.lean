import CannasHarness.Chapter24ActualHW18EnergyMomentumAnnulus
import CannasHarness.Chapter24ActualHW18EnergyMomentumBottomOrbit
import CannasHarness.Chapter24ActualHW18EnergyMomentumSmoothEmbedding
import CannasHarness.Chapter24ActualHW18EnergyMomentumUpperRegular

/-! Cannas da Silva, Homework 18 (9), original nonpolar phase space.
The printed dichotomy holds on the image, and the omitted values are
exactly the strict lower half-line at each fixed nonzero momentum. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle Topology
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance classificationFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IC" => 𝓡 1
local notation "JK" => ModelWithCorners.prod (𝓡 1) (𝓡 1)
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

def IsActualSphericalBottomCircle (j c : ℝ) : Prop :=
  (∃ e : Circle ≃ₜ ActualSphericalEnergyMomentumLevel j (sphericalEffectiveHeightPotential j c),
    ContMDiff IC PhaseI ∞ (fun g => (e g).val) ∧
    IsEmbedding (fun g => (e g).val) ∧
    ∀ g, Injective (mfderiv IC PhaseI (fun x => (e x).val) g)) ∧
  ∀ (hj : j ≠ 0) (t₀ : ℝ), ∃ p : MomentumLevel j,
    IsActualReducedPendulumEquilibrium hj (pendulumOrbitProjection p) ∧
    IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (actualPendulumRelativeOrbit hj p t₀ t).val) univ ∧
    range (fun t => (actualPendulumRelativeOrbit hj p t₀ t).val) =
      {q : Phase | actualSphericalEnergyMomentum q = (sphericalEffectiveHeightPotential j c,j)} ∧
    range (fun t => (actualPendulumRelativeOrbit hj p t₀ t).val.proj) = {q : Sphere | axialHeight q = c}

def IsActualSphericalUpperTorus (j h c : ℝ) : Prop :=
  ∃ D : ActualSphericalTurningBand j h, c ∈ Ioo D.lower D.upper ∧
    (∃ e : (Circle × Circle) ≃ₜ ActualSphericalEnergyMomentumLevel j h,
      ContMDiff JK PhaseI ∞ (fun g => (e g).val) ∧
      IsEmbedding (fun g => (e g).val) ∧
      ∀ g, Injective (mfderiv JK PhaseI (fun x => (e x).val) g)) ∧
    (∀ p : ActualSphericalEnergyMomentumLevel j h,
      Surjective (mfderiv IP JP actualSphericalEnergyMomentum p.val)) ∧
    range (fun p : ActualSphericalEnergyMomentumLevel j h => p.val.proj) =
      {q : Sphere | axialHeight q ∈ Icc D.lower D.upper} ∧
    Nonempty ((Circle × Icc D.lower D.upper) ≃ₜ ActualSphericalLatitudeAnnulus D.lower D.upper)

theorem actualSphericalBottomCircle_original {j c : ℝ} (hj : j ≠ 0)
    (hc : c ∈ AxialHeightDomain) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c) :
    IsActualSphericalBottomCircle j c :=
  ⟨⟨actualEnergyMomentumBottomCircle hj hc hm,actualBottomCircleIntoPhase_smooth hj hc hm,
      actualBottomCircleIntoPhase_isEmbedding hj hc hm,actualBottomCircleIntoPhase_mfderiv_injective hj hc hm⟩,
    fun hj' t₀ => actualEnergyMomentumBottom_is_horizontal_orbit hj' hc hm t₀⟩

theorem actualSphericalUpperTorus_original {j h c : ℝ} (hj : j ≠ 0)
    (hc : c ∈ AxialHeightDomain) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c)
    (hh : sphericalEffectiveHeightPotential j c < h) :
    IsActualSphericalUpperTorus j h c := by
  obtain ⟨D,hD⟩ := actualSphericalTurningBand_exists j h c hj hc hh
  exact ⟨D,hD,⟨actualUpperEnergyMomentumTorus hj D,actualUpperTorusIntoPhase_smooth hj D,
      actualUpperTorusIntoPhase_isEmbedding hj D,actualUpperTorusIntoPhase_mfderiv_injective hj D⟩,
    actualEnergyMomentumUpper_mfderiv_surjective hj hc hm hh,
    actualUpperEnergyMomentum_projection_annulus hj D,⟨actualLatitudeAnnulusHomeomorph D⟩⟩

theorem actualSphericalEnergyMomentum_original_trichotomy {j : ℝ} (hj : j ≠ 0) :
    ∃! c, c ∈ AxialHeightDomain ∧ IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c ∧
      (∀ h, Nonempty (ActualSphericalEnergyMomentumLevel j h) ↔ sphericalEffectiveHeightPotential j c ≤ h) ∧
      (∀ h < sphericalEffectiveHeightPotential j c, IsEmpty (ActualSphericalEnergyMomentumLevel j h)) ∧
      IsActualSphericalBottomCircle j c ∧
      (∀ h > sphericalEffectiveHeightPotential j c, IsActualSphericalUpperTorus j h c) := by
  obtain ⟨c,⟨hc,hm⟩,hu⟩ := sphericalEffectiveHeightPotential_uniqueMinimum j hj
  exact ⟨c,⟨hc,hm,fun _ => actualEnergyMomentum_nonempty_iff hj hc hm,
      fun _ hh => actualEnergyMomentumLower_empty hj hm hh,actualSphericalBottomCircle_original hj hc hm,
      fun _ hh => actualSphericalUpperTorus_original hj hc hm hh⟩,fun x hx => hu x ⟨hx.1,hx.2.1⟩⟩

theorem actualSphericalEnergyMomentum_original_attained_dichotomy {j h : ℝ} (hj : j ≠ 0)
    (hne : Nonempty (ActualSphericalEnergyMomentumLevel j h)) :
    (∃ c, h = sphericalEffectiveHeightPotential j c ∧ IsActualSphericalBottomCircle j c) ∨
      ∃ c, sphericalEffectiveHeightPotential j c < h ∧ IsActualSphericalUpperTorus j h c := by
  obtain ⟨c,⟨_,_,hImage,_,hCirc,hTorus⟩,_⟩ := actualSphericalEnergyMomentum_original_trichotomy hj
  rcases lt_or_eq_of_le ((hImage h).mp hne) with hh|he
  · exact Or.inr ⟨c,hh,hTorus h hh⟩
  · exact Or.inl ⟨c,he.symm,hCirc⟩

theorem actualSphericalEnergyMomentum_unattained_example {j : ℝ} (hj : j ≠ 0) :
    ∃ h : ℝ, IsEmpty (ActualSphericalEnergyMomentumLevel j h) := by
  obtain ⟨c,⟨_,_,_,hEmpty,_,_⟩,_⟩ := actualSphericalEnergyMomentum_original_trichotomy hj
  exact ⟨sphericalEffectiveHeightPotential j c-1,hEmpty _ (sub_lt_self _ (by norm_num))⟩

#print axioms actualSphericalBottomCircle_original
#print axioms actualSphericalUpperTorus_original
#print axioms actualSphericalEnergyMomentum_original_trichotomy
#print axioms actualSphericalEnergyMomentum_original_attained_dichotomy
#print axioms actualSphericalEnergyMomentum_unattained_example
end CannasHarness.Smooth.Ch24HW18
