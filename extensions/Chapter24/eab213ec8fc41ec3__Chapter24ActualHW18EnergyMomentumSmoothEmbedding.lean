import CannasHarness.Chapter24ActualHW18EnergyMomentumTopology
import CannasHarness.Chapter24ActualHW18VaryingMomentumDynamics

/-! The circle and torus parameterizations are smooth injective
immersions and embeddings into the actual cotangent phase manifold.
The fixed-momentum angular parametrization is checked against the
genuine full ambient varying-momentum differential. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle Topology
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance energyMomentumEmbeddingFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IC" => 𝓡 1
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JC" => ModelWithCorners.prod (𝓡 1) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JK" => ModelWithCorners.prod (𝓡 1) (𝓡 1)
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

theorem actualLevelCoordinateParameter_mfderiv_injective (j : ℝ) (q : PendulumLevelCoordinates) :
    Injective (mfderiv JC PhaseI (actualLevelCoordinateParameter j) q) := by
  rw [←pendulumPhaseModel_withCorners]
  let p : PendulumAngularCoordinates := (0,q.2)
  let A : PendulumAngularCoordinates → PendulumLevelCoordinates := angularLevelCover q.1
  let B : PendulumAngularCoordinates → PendulumVaryingCoordinates := fun x => (x,j)
  let F := actualLevelCoordinateParameter j
  let G := varyingMomentumAngle q.1
  let DA : PendulumAngularModel →L[ℝ] PendulumLevelModel := mfderiv JT JC A p
  let DB : PendulumAngularModel →L[ℝ] PendulumVaryingModel := mfderiv JT JF B p
  let DF : PendulumLevelModel →L[ℝ] PendulumPhaseModel := mfderiv JC IP F q
  let DG : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP G (B p)
  have hdA : MDifferentiableAt JT JC A p :=
    (angularLevelCover_smooth q.1).contMDiffAt.mdifferentiableAt (by simp)
  have hdF : MDifferentiableAt JC IP F q := by
    rw [pendulumPhaseModel_withCorners]
    exact (actualLevelCoordinateParameter_smooth j).contMDiffAt.mdifferentiableAt (by simp)
  have hdG : MDifferentiableAt JF IP G (B p) :=
    (varyingMomentumAngle_smooth_native q.1).contMDiffAt.mdifferentiableAt (by simp)
  have hdB : MDifferentiableAt JT JF B p := by
    rw [pendulumVaryingModel_withCorners,pendulumAngularModel_withCorners]
    exact mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hDB (w : PendulumAngularModel) : (DB w).1 = w := by
    have hh := mfderiv_prodMk (x := p)
      (mdifferentiableAt_id : MDifferentiableAt JT JT (id : PendulumAngularCoordinates → PendulumAngularCoordinates) p)
      (mdifferentiableAt_const : MDifferentiableAt JT JR (fun _ : PendulumAngularCoordinates => j) p)
    rw [mfderiv_id,mfderiv_const] at hh
    have he : DB = (ContinuousLinearMap.id ℝ PendulumAngularModel).prod 0 := by
      unfold DB
      rw [pendulumVaryingModel_withCorners,pendulumAngularModel_withCorners]
      exact hh
    rw [he]
    rfl
  have h₁ : mfderiv JT IP (F ∘ A) p = DF.comp DA := by
    have hf : A p = q := angularLevelCover_start q
    have hx := mfderiv_comp_of_eq hdF hdA hf
    change (mfderiv JT IP (F ∘ A) p : PendulumAngularModel →L[ℝ] PendulumPhaseModel) =
      (show PendulumLevelModel →L[ℝ] PendulumPhaseModel from mfderiv JC IP F (A p)).comp DA at hx
    have he : (show PendulumLevelModel →L[ℝ] PendulumPhaseModel from mfderiv JC IP F (A p)) = DF := by
      unfold DF
      rw [hf]
    rwa [he] at hx
  have h₂ : mfderiv JT IP (G ∘ B) p = DG.comp DB := mfderiv_comp p hdG hdB
  have hEq : F ∘ A = G ∘ B := rfl
  have h : DF.comp DA = DG.comp DB := by
    rw [hEq] at h₁
    exact h₁.symm.trans h₂
  have hA : Surjective DA := angularLevelCover_mfderiv_surjective q
  have hG : Injective DG := (varyingMomentumAngle_mfderiv_bijective q.1 (B p)).1
  intro a b hab
  obtain ⟨v,rfl⟩ := hA a
  obtain ⟨w,rfl⟩ := hA b
  have e (x : PendulumAngularModel) : DF (DA x) = DG (DB x) :=
    congrArg (fun L : PendulumAngularModel →L[ℝ] PendulumPhaseModel => L x) h
  have hbw := congrArg Prod.fst (hG ((e v).symm.trans (hab.trans (e w))))
  rw [hDB,hDB] at hbw
  rw [hbw]

def actualUpperTorusIntoPhase {j h : ℝ} (hj : j ≠ 0) (D : ActualSphericalTurningBand j h)
    (q : Circle × Circle) : Phase := (actualUpperEnergyMomentumTorus hj D q).val

theorem actualUpperTorusIntoPhase_smooth {j h : ℝ} (hj : j ≠ 0) (D : ActualSphericalTurningBand j h) :
    ContMDiff JK PhaseI ∞ (actualUpperTorusIntoPhase hj D) :=
  (actualLevelCoordinateParameter_smooth j).comp (contMDiff_id.prodMap D.circlePlane_smooth)

theorem actualUpperTorusIntoPhase_isEmbedding {j h : ℝ} (hj : j ≠ 0) (D : ActualSphericalTurningBand j h) :
    IsEmbedding (actualUpperTorusIntoPhase hj D) :=
  IsEmbedding.subtypeVal.comp (actualUpperEnergyMomentumTorus hj D).isEmbedding

theorem actualUpperTorusIntoPhase_mfderiv_injective {j h : ℝ} (hj : j ≠ 0)
    (D : ActualSphericalTurningBand j h) (q : Circle × Circle) :
    Injective (mfderiv JK PhaseI (actualUpperTorusIntoPhase hj D) q) := by
  let A : Circle × Circle → PendulumLevelCoordinates := Prod.map id D.circlePlane
  have hA : MDifferentiableAt JK JC A q :=
    ((contMDiff_id : ContMDiff IC IC ∞ (id : Circle → Circle)).prodMap D.circlePlane_smooth).contMDiffAt.mdifferentiableAt (by simp)
  have hF : MDifferentiableAt JC PhaseI (actualLevelCoordinateParameter j) (A q) :=
    (actualLevelCoordinateParameter_smooth j).contMDiffAt.mdifferentiableAt (by simp)
  change Injective (mfderiv JK PhaseI (actualLevelCoordinateParameter j ∘ A) q)
  rw [mfderiv_comp q hF hA]
  apply (actualLevelCoordinateParameter_mfderiv_injective j (A q)).comp
  unfold A
  rw [mfderiv_prodMap
    (mdifferentiableAt_id : MDifferentiableAt IC IC (id : Circle → Circle) q.1)
    (D.circlePlane_smooth.contMDiffAt.mdifferentiableAt (by simp) : MDifferentiableAt IC JP D.circlePlane q.2),
    mfderiv_id]
  intro v w hh
  exact Prod.ext (congrArg (fun x : PendulumLevelModel => x.1) hh)
    (D.circlePlane_mfderiv_injective q.2 (congrArg (fun x : PendulumLevelModel => x.2) hh))

def actualBottomCircleIntoPhase {j c : ℝ} (hj : j ≠ 0)
    (hc : c ∈ AxialHeightDomain) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c)
    (q : Circle) : Phase := (actualEnergyMomentumBottomCircle hj hc hm q).val

theorem actualBottomCircleIntoPhase_smooth {j c : ℝ} (hj : j ≠ 0)
    (hc : c ∈ AxialHeightDomain) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c) :
    ContMDiff IC PhaseI ∞ (actualBottomCircleIntoPhase hj hc hm) :=
  (actualLevelCoordinateParameter_smooth j).comp (contMDiff_id.prodMk contMDiff_const)

theorem actualBottomCircleIntoPhase_isEmbedding {j c : ℝ} (hj : j ≠ 0)
    (hc : c ∈ AxialHeightDomain) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c) :
    IsEmbedding (actualBottomCircleIntoPhase hj hc hm) :=
  IsEmbedding.subtypeVal.comp (actualEnergyMomentumBottomCircle hj hc hm).isEmbedding

theorem actualBottomCircleIntoPhase_mfderiv_injective {j c : ℝ} (hj : j ≠ 0)
    (hc : c ∈ AxialHeightDomain) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c) (g : Circle) :
    Injective (mfderiv IC PhaseI (actualBottomCircleIntoPhase hj hc hm) g) := by
  let p : PendulumReducedCoordinates := (⟨c,hc⟩,0)
  let A : Circle → PendulumLevelCoordinates := fun q => (q,p)
  have hA : MDifferentiableAt IC JC A g := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hF : MDifferentiableAt JC PhaseI (actualLevelCoordinateParameter j) (A g) :=
    (actualLevelCoordinateParameter_smooth j).contMDiffAt.mdifferentiableAt (by simp)
  change Injective (mfderiv IC PhaseI (actualLevelCoordinateParameter j ∘ A) g)
  rw [mfderiv_comp g hF hA]
  apply (actualLevelCoordinateParameter_mfderiv_injective j (A g)).comp
  unfold A
  have h := mfderiv_prodMk
    (mdifferentiableAt_id : MDifferentiableAt IC IC (id : Circle → Circle) g)
    (mdifferentiableAt_const : MDifferentiableAt IC JP (fun _ : Circle => p) g)
  rw [mfderiv_id,mfderiv_const] at h
  change Injective (mfderiv IC JC (fun q : Circle => (id q,p)) g)
  rw [h]
  exact fun _ _ hh => congrArg Prod.fst hh

#print axioms actualLevelCoordinateParameter_mfderiv_injective
#print axioms actualUpperTorusIntoPhase_smooth
#print axioms actualUpperTorusIntoPhase_isEmbedding
#print axioms actualUpperTorusIntoPhase_mfderiv_injective
#print axioms actualBottomCircleIntoPhase_smooth
#print axioms actualBottomCircleIntoPhase_isEmbedding
#print axioms actualBottomCircleIntoPhase_mfderiv_injective
end CannasHarness.Smooth.Ch24HW18
