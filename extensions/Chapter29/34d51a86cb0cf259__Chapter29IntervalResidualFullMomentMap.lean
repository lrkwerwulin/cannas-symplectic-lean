import CannasHarness.Chapter29IntervalResidualSymplectic

/-!
# Full native Lie-algebra-valued moment map for the actual interval circle

The native Circle identity tangent line is identified using the ACTUAL
period-one generator, proved nonzero, not a supplied Lie algebra basis.
The all-X Hamiltonian equation and actual adjoint equivariance are then
proved. This is only the original n=1,d=2 interval model.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualSymplectic
local instance : Fact (Module.finrank ℝ ℂ = 1+1) := Complex.finrank_real_complex_fact

/-- Native Circle generator is genuinely nonzero: its image under the
actual smooth inclusion in C is 2*pi*i. -/
theorem unitPeriodGenerator_ne_zero : unitPeriodGenerator ≠ 0 := by
  have hcoe : ContMDiff 𝓘(ℝ,CircleModel) 𝓘(ℝ,ℂ) ∞ (fun u : Circle ↦ (u : ℂ)) :=
    contMDiff_coe_sphere
  have hc := mfderiv_comp (0 : ℝ) (hcoe.mdifferentiableAt (by simp))
    (unitPeriodCircle_contMDiff.mdifferentiableAt (by simp))
  rw [unitPeriodCircle_zero] at hc
  have hfun : (fun u : Circle ↦ (u : ℂ)) ∘ unitPeriodCircle = chartRotation 0 (1 : ℂ) := by
    funext t
    simp [chartRotation,chartCharacter]
  rw [hfun,mfderiv_eq_fderiv,(hasFDerivAt_chartRotation_zero 0 (1 : ℂ)).fderiv] at hc
  have hv := congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L (1 : ℝ)) hc
  change chartVelocity 0 (1 : ℂ)*(1 : ℂ) =
    mfderiv 𝓘(ℝ,CircleModel) 𝓘(ℝ,ℂ) (fun u : Circle ↦ (u : ℂ)) 1 unitPeriodGenerator at hv
  rw [mul_one] at hv
  intro hz
  rw [hz,map_zero] at hv
  have hnon : chartVelocity 0 (1 : ℂ) ≠ 0 := by
    simp [chartVelocity,chartSign,Real.pi_ne_zero]
  exact hnon hv

def generatorModel : CircleModel := unitPeriodGenerator

def generatorComponent : ℝ := generatorModel 0

theorem generatorComponent_ne_zero : generatorComponent ≠ 0 := by
  intro hz
  have hm : generatorModel = 0 := by
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact hz
  exact unitPeriodGenerator_ne_zero hm

/-- Exact continuous linear Lie coordinate calibrated to period ONE. -/
def unitLieCoordinate : CircleModel →L[ℝ] ℝ :=
  generatorComponent⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)

@[simp] theorem unitLieCoordinate_apply (X : CircleModel) :
    unitLieCoordinate X = generatorComponent⁻¹*X 0 := rfl

@[simp] theorem unitLieCoordinate_generator : unitLieCoordinate generatorModel = 1 := by
  change generatorComponent⁻¹*generatorComponent = 1
  exact inv_mul_cancel₀ generatorComponent_ne_zero

/-- ALL native identity tangent vectors are accounted for, with no
external basis/spanning hypothesis. -/
theorem unitLieCoordinate_smul_generator (X : CircleModel) :
    unitLieCoordinate X • generatorModel = X := by
  ext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  change (generatorComponent⁻¹*X 0)*generatorComponent = X 0
  field_simp [generatorComponent_ne_zero]

/-- Circle is actually abelian; its native adjoint differential is the
identity. This is proved from genuine conjugation, not assumed. -/
theorem circle_adjoint_eq (g : Circle) (X : TangentSpace 𝓘(ℝ,CircleModel) (1 : Circle)) :
    adjointAtOne (D := CircleModel) g X = X := by
  have hf : (fun h : Circle ↦ g*h*g⁻¹) = id := by
    funext h
    calc
      g*h*g⁻¹ = h*(g*g⁻¹) := by ac_rfl
      _ = h := by simp
  unfold adjointAtOne
  rw [hf,mfderiv_id]
  rfl

/-- Actual dual-native-Lie-algebra-valued moment, normalized on the
period-one generator, preserving the original affine constants. -/
def residualDualMoment (a b : ℝ) (q : OrbitQuotient a b) : CircleModel →L[ℝ] ℝ :=
  residualMoment a b q • unitLieCoordinate

@[simp] theorem residualDualMoment_generator (a b : ℝ) (q : OrbitQuotient a b) :
    residualDualMoment a b q unitPeriodGenerator = residualMoment a b q := by
  change residualMoment a b q * unitLieCoordinate generatorModel = residualMoment a b q
  rw [unitLieCoordinate_generator,mul_one]

section Native
variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => hFact.out
local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab

theorem residualDualMoment_contMDiff :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,CircleModel →L[ℝ] ℝ) ∞ (residualDualMoment a b) := by
  let L : ℝ →L[ℝ] (CircleModel →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight unitLieCoordinate
  have hf : residualDualMoment a b = L ∘ residualMoment a b := rfl
  rw [hf]
  exact L.contDiff.contMDiff.comp residualMoment_contMDiff

theorem residualDualMoment_hamiltonian
    (X : TangentSpace 𝓘(ℝ,CircleModel) (1 : Circle))
    (q : OrbitQuotient a b) (v : TangentSpace 𝓘(ℝ,ℂ) q) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun r : OrbitQuotient a b ↦ residualDualMoment a b r X) q v =
      Form.eval₂ (actualQuotientSymplecticForm hab).form q
        ((residualSmoothAction (a := a) (b := b)).fundamental X q) v := by
  let X0 : CircleModel := X
  let c : ℝ := unitLieCoordinate X0
  let d : ℝ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (residualMoment a b) q v
  have hX : X0 = c • generatorModel := (unitLieCoordinate_smul_generator X0).symm
  have hfund : (residualSmoothAction (a := a) (b := b)).fundamental X q =
      c • (residualSmoothAction (a := a) (b := b)).fundamental unitPeriodGenerator q := by
    let D : CircleModel →L[ℝ] ℂ := mfderiv 𝓘(ℝ,CircleModel) 𝓘(ℝ,ℂ)
      (fun u : Circle ↦ residualAction u q) 1
    have hh : D X0 = c • D generatorModel := by rw [hX,map_smul]
    unfold SmoothAction.fundamental
    convert! hh using 1
  have hscalar : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ)
      (fun r : OrbitQuotient a b ↦ residualDualMoment a b r X) q v = c*d := by
    let C : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
    have hf : (fun r : OrbitQuotient a b ↦ residualDualMoment a b r X) =
        C ∘ residualMoment a b := by
      funext r
      change residualMoment a b r*c = c*residualMoment a b r
      exact mul_comm _ _
    have hc := mfderiv_comp q C.differentiableAt.mdifferentiableAt
      ((residualMoment_contMDiff (a := a) (b := b)).mdifferentiableAt (by simp))
    rw [← hf,mfderiv_eq_fderiv,(C.hasFDerivAt (x := residualMoment a b q)).fderiv] at hc
    have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hc
    convert! hv using 1
  let Y : TangentSpace 𝓘(ℝ,ℂ) q :=
    (residualSmoothAction (a := a) (b := b)).fundamental unitPeriodGenerator q
  have hform : Form.eval₂ (actualQuotientSymplecticForm hab).form q (c • Y) v =
      c*Form.eval₂ (actualQuotientSymplecticForm hab).form q Y v := by
    have hh := ((actualQuotientSymplecticForm hab).form q).map_update_smul ![Y,v] (0 : Fin 2) c Y
    have h0 : Function.update ![Y,v] (0 : Fin 2) (c • Y) = ![c • Y,v] := by
      funext i
      fin_cases i <;> simp
    have h1 : Function.update ![Y,v] (0 : Fin 2) Y = ![Y,v] := by
      funext i
      fin_cases i <;> simp
    rw [h0,h1] at hh
    exact hh
  have hunit : d = Form.eval₂ (actualQuotientSymplecticForm hab).form q Y v :=
    residualUnitPeriod_moment_identity q v
  calc
    _ = c*d := hscalar
    _ = c*Form.eval₂ (actualQuotientSymplecticForm hab).form q Y v := by rw [hunit]
    _ = Form.eval₂ (actualQuotientSymplecticForm hab).form q (c • Y) v := hform.symm
    _ = _ := by rw [hfund]

omit hFact in
theorem residualDualMoment_equivariant (g : Circle) (q : OrbitQuotient a b)
    (X : TangentSpace 𝓘(ℝ,CircleModel) (1 : Circle)) :
    residualDualMoment a b (residualAction g q) X =
      residualDualMoment a b q (adjointAtOne (D := CircleModel) g⁻¹ X) := by
  rw [circle_adjoint_eq]
  unfold residualDualMoment
  rw [residualMoment_action]

/-- FULL native Definition22.1 package: globally smooth dual-valued map,
Hamiltonian equation for EVERY native Lie algebra tangent X, and actual
adjoint-equivariance, all in the precise original interval reduction. -/
theorem residualDualMoment_isMomentMap :
    IsMomentMap (residualSmoothAction (a := a) (b := b)) (actualQuotientSymplecticForm hab)
      (residualDualMoment a b) :=
  ⟨residualDualMoment_contMDiff,residualDualMoment_hamiltonian,residualDualMoment_equivariant⟩

theorem residualAction_isHamiltonian :
    (residualSmoothAction (a := a) (b := b)).IsHamiltonian (actualQuotientSymplecticForm hab) :=
  ⟨residualAction_isSymplectic,residualDualMoment a b,residualDualMoment_isMomentMap⟩

end Native

theorem actualResidual_fullMomentMap {a b : ℝ} (hab : a < b) :
    letI := actualOrbitChartedSpace hab
    letI := actualOrbit_isManifold hab
    letI : Fact (a < b) := ⟨hab⟩
    IsMomentMap (residualSmoothAction (a := a) (b := b)) (actualQuotientSymplecticForm hab)
      (residualDualMoment a b) := by
  letI : Fact (a < b) := ⟨hab⟩
  exact residualDualMoment_isMomentMap

theorem actualResidual_isHamiltonian {a b : ℝ} (hab : a < b) :
    letI := actualOrbitChartedSpace hab
    letI := actualOrbit_isManifold hab
    letI : Fact (a < b) := ⟨hab⟩
    (residualSmoothAction (a := a) (b := b)).IsHamiltonian (actualQuotientSymplecticForm hab) := by
  letI : Fact (a < b) := ⟨hab⟩
  exact residualAction_isHamiltonian

end CannasHarness.Chapter29IntervalResidualFullMomentMap
