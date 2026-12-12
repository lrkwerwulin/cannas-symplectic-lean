import CannasHarness.Chapter24ActualHW18AngularCanonical

/-! Actual angular coordinates with a varying momentum, so the original
Hamiltonian equation in the cyclic direction can be recovered. The
fixed-momentum tautological identity is reused without reproving its
two original nontrivial tangent component calculations. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Bundle Function Filter
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance varyingAngularFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "IC" => 𝓡 1
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JA" => 𝓘(ℝ,PendulumAngularModel)
local notation "JK" => 𝓘(ℝ,(ℝ × ℝ) →L[ℝ] ℝ)
local notation "JD" => 𝓘(ℝ,Model →L[ℝ] (ℝ × ℝ))

abbrev PendulumVaryingCoordinates := PendulumAngularCoordinates × ℝ
abbrev PendulumVaryingModel := PendulumAngularModel × ℝ
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)

theorem pendulumVaryingModel_withCorners : JF = (JA).prod JR := modelWithCornersSelf_prod

instance actualPendulumVaryingCharts : ChartedSpace PendulumVaryingModel PendulumVaryingCoordinates := by
  change ChartedSpace (ModelProd PendulumAngularModel ℝ) (PendulumAngularCoordinates × ℝ)
  infer_instance

theorem nativeModelVaryingIsManifold : IsManifold JF ∞ PendulumVaryingCoordinates := by
  rw [pendulumVaryingModel_withCorners]
  letI := nativeModelAngularIsManifold
  change IsManifold ((JA).prod JR) ∞ (PendulumAngularCoordinates × ℝ)
  infer_instance

set_option maxHeartbeats 450000 in
theorem meridianCotangentPoint_joint_smooth :
    ContMDiff ((JP).prod JR) PhaseI ∞
      (fun p : (AxialHeightDomain × ℝ) × ℝ => meridianCotangentPoint p.1.1 p.2 p.1.2) := by
  let U := (AxialHeightDomain × ℝ) × ℝ
  let q : U → AxialHeightDomain := fun p => p.1.1
  let k : U → ℝ := fun p => p.1.2
  let j : U → ℝ := Prod.snd
  let F : U → Phase := fun p => meridianCotangentPoint (q p) (j p) (k p)
  intro x
  apply (contMDiffAt_hom_bundle F).2
  have hq : ContMDiff ((JP).prod JR) JR ∞ q := contMDiff_fst.comp contMDiff_fst
  have hk : ContMDiff ((JP).prod JR) JR ∞ k := contMDiff_snd.comp contMDiff_fst
  have hj : ContMDiff ((JP).prod JR) JR ∞ j := contMDiff_snd
  refine ⟨(bandMeridian_smooth.comp hq).contMDiffAt,?_⟩
  let L : U → (ℝ × ℝ) →L[ℝ] ℝ := fun p =>
    (j p / axialRadius (q p).val) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      k p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hri : ContMDiff ((JP).prod JR) JR ∞ (fun p : U => (axialRadius (q p).val)⁻¹) :=
    (axialRadius_smooth.comp hq).inv₀ (fun p => (axialRadius_positive (q p)).ne')
  have hJ : ContMDiff ((JP).prod JR) JR ∞ (fun p : U => j p / axialRadius (q p).val) := by
    simp_rw [div_eq_mul_inv]
    change ContMDiff ((JP).prod JR) JR ∞ (fun p : U => j p • (axialRadius (q p).val)⁻¹)
    exact hj.smul hri
  have hL : ContMDiff ((JP).prod JR) JK ∞ L :=
    (hJ.smul contMDiff_const).add (hk.smul contMDiff_const)
  have hD : ContMDiffAt ((JP).prod JR) JD ∞ (meridianFrameLocal (q x) ∘ q) x :=
    (meridianFrameLocal_smoothAt (q x)).comp x hq.contMDiffAt
  change ContMDiffAt ((JP).prod JR) 𝓘(ℝ,DualModel) ∞
    (fun p : U =>
      ContinuousLinearMap.inCoordinates Model (TangentSpace IS) ℝ (Bundle.Trivial Sphere ℝ)
        (bandMeridian (q x)) (bandMeridian (q p)) (bandMeridian (q x)) (bandMeridian (q p))
        ((L p).comp (meridianFibreCoordinates (q p)))) x
  refine (hL.contMDiffAt.clm_comp hD).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun p => by
    apply ContinuousLinearMap.ext
    intro v
    change (Bundle.Trivial.trivialization Sphere ℝ).continuousLinearMapAt ℝ (bandMeridian (q p))
      ((L p) (meridianFrameLocal (q x) (q p) v)) = (L p) (meridianFrameLocal (q x) (q p) v)
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
    rfl

def varyingMomentumAngle (g : Circle) (p : PendulumVaryingCoordinates) : Phase :=
  angularMeridianPhase g p.2 p.1

theorem varyingMomentumAngle_smooth (g : Circle) :
    ContMDiff JF PhaseI ∞ (varyingMomentumAngle g) := by
  rw [pendulumVaryingModel_withCorners]
  have hθ : ContMDiff JA JR ∞ (Prod.fst : PendulumAngularCoordinates → ℝ) := by
    rw [pendulumAngularModel_withCorners]
    exact contMDiff_fst
  have hs : ContMDiff JA JP ∞ (Prod.snd : PendulumAngularCoordinates → AxialHeightDomain × ℝ) := by
    rw [pendulumAngularModel_withCorners]
    exact contMDiff_snd
  have hθ' : ContMDiff ((JA).prod JR) JR ∞ (fun p : PendulumVaryingCoordinates => p.1.1) :=
    hθ.comp contMDiff_fst
  have hg : ContMDiff ((JA).prod JR) IC ∞ (fun p : PendulumVaryingCoordinates => Circle.exp p.1.1*g) :=
    ((contMDiff_circleExp : ContMDiff JR IC ∞ Circle.exp).comp hθ').mul contMDiff_const
  have hjk : ContMDiff ((JA).prod JR) ((JP).prod JR) ∞
      (fun p : PendulumVaryingCoordinates => (p.1.2,p.2)) := (hs.comp contMDiff_fst).prodMk contMDiff_snd
  exact cotangentTurn_joint_smooth.comp (hg.prodMk (meridianCotangentPoint_joint_smooth.comp hjk))

theorem varyingMomentumAngle_momentum (g : Circle) (p : PendulumVaryingCoordinates) :
    nativeAngularMomentum (varyingMomentumAngle g p) = p.2 :=
  angularMeridianPhase_momentum g p.2 p.1

theorem varyingMomentumAngle_pullback_tautological (g : Circle) (p : PendulumVaryingCoordinates)
    (v : PendulumVaryingModel) :
    nativePendulumTautological (varyingMomentumAngle g p)
      (mfderiv JF PhaseI (varyingMomentumAngle g) p v) =
      p.2*v.1.1 + p.1.2.2*v.1.2.1 := by
  let F := varyingMomentumAngle g
  let A := angularMeridianPhase g p.2
  let P : Phase → Sphere := fun q => q.proj
  let f : PendulumVaryingCoordinates → PendulumAngularCoordinates := Prod.fst
  let B := angularMeridianBase g
  let D : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF PhaseI F p
  let DA : PendulumAngularModel →L[ℝ] PendulumPhaseModel := mfderiv JT PhaseI A p.1
  let DP : PendulumPhaseModel →L[ℝ] Model := mfderiv PhaseI IS P (F p)
  let DB : PendulumAngularModel →L[ℝ] Model := mfderiv JT IS B p.1
  have hP : MDifferentiableAt PhaseI IS P (F p) := actualPhaseProjection_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hF : MDifferentiableAt JF PhaseI F p :=
    (varyingMomentumAngle_smooth g).contMDiffAt.mdifferentiableAt (by simp)
  have hA : MDifferentiableAt JT PhaseI A p.1 :=
    (angularMeridianPhase_smooth g p.2).contMDiffAt.mdifferentiableAt (by simp)
  have hB : MDifferentiableAt JT IS B p.1 :=
    (angularMeridianBase_smooth g).contMDiffAt.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt JF JT f p := by
    rw [pendulumVaryingModel_withCorners,pendulumAngularModel_withCorners]
    exact mdifferentiableAt_fst
  have hfD : (mfderiv JF JT f p : PendulumVaryingModel →L[ℝ] PendulumAngularModel) =
      ContinuousLinearMap.fst ℝ PendulumAngularModel ℝ := by
    rw [pendulumVaryingModel_withCorners,pendulumAngularModel_withCorners]
    exact mfderiv_fst
  have hE : P ∘ F = B ∘ f := rfl
  have hEa : P ∘ A = B := rfl
  have hComp : (mfderiv JF IS (P ∘ F) p : PendulumVaryingModel →L[ℝ] Model) = DP.comp D :=
    mfderiv_comp p hP hF
  have hAComp : (mfderiv JT IS (P ∘ A) p.1 : PendulumAngularModel →L[ℝ] Model) = DP.comp DA :=
    mfderiv_comp p.1 hP hA
  have hBComp : (mfderiv JF IS (B ∘ f) p : PendulumVaryingModel →L[ℝ] Model) =
      DB.comp (mfderiv JF JT f p) := mfderiv_comp p hB hf
  rw [hE,hBComp,hfD] at hComp
  rw [hEa] at hAComp
  have hv : DP (D v) = DP (DA v.1) := by
    have h := congrArg (fun L : PendulumVaryingModel →L[ℝ] Model => L v) hComp
    have h' := congrArg (fun L : PendulumAngularModel →L[ℝ] Model => L v.1) hAComp
    exact h.symm.trans h'
  change (F p).snd (DP (D v)) = _
  rw [hv]
  exact actualAngularMeridianPullbackTautological g p.2 p.1 v.1

#print axioms nativeModelVaryingIsManifold
#print axioms meridianCotangentPoint_joint_smooth
#print axioms varyingMomentumAngle_smooth
#print axioms varyingMomentumAngle_pullback_tautological
end CannasHarness.Smooth.Ch24HW18
