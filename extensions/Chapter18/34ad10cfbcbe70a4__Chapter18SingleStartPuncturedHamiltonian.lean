import CannasHarness.Chapter18SingleStartPuncturedFlatChart

/-! The literal constant symplectic form Σ dq_i ∧ dp_i on
the actual punctured phase manifold and the positive-sign
original Hamiltonian fields of both momentum coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18SingleStartPunctured

open Ch18JointRegular
local notation "Patch" => puncturedPhase
local notation "IP" => 𝓘(ℝ,Phase)
local notation "IQ" => 𝓘(ℝ,Config)
local notation "IR" => 𝓘(ℝ,ℝ)

def configurationCLM (i : Index) : Phase →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ Config Config)

def momentumCLM (i : Index) : Phase →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.snd ℝ Config Config)

private def wedge₂ (a b : Phase →L[ℝ] ℝ) : Phase [⋀^Fin 2]→L[ℝ] ℝ where
  toContinuousMultilinearMap :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap ![a,b] -
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap ![b,a]
  map_eq_zero_of_eq' v i j hij hneq := by
    have ht : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> simp_all
    simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,Fin.prod_univ_two,ht,mul_comm]

private theorem wedge₂_apply (a b : Phase →L[ℝ] ℝ) (v : Fin 2 → Phase) :
    wedge₂ a b v = a (v 0) * b (v 1) - b (v 0) * a (v 1) := by
  change ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap ![a,b] -
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap ![b,a]) v = _
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,Fin.prod_univ_two]

def standardPhaseTensor : Phase [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ i : Index, wedge₂ (configurationCLM i) (momentumCLM i)

theorem standardPhaseTensor_eval (u v : Phase) :
    standardPhaseTensor ![u,v] =
      ∑ i : Index, (u.1 i * v.2 i - u.2 i * v.1 i) := by
  simp [standardPhaseTensor,wedge₂_apply,configurationCLM,momentumCLM]
  ring

theorem tensor_horizontal (i : Index) (v : Phase) :
    standardPhaseTensor ![horizontal i,v] = v.2 i := by
  rw [standardPhaseTensor_eval]
  simp only [horizontal,Pi.zero_apply,zero_mul,sub_zero]
  rw [Finset.sum_eq_single i]
  · rw [unitConfig_same,one_mul]
  · intro j hj hneq
    rw [unitConfig_other hneq,zero_mul]
  · simp

theorem tensor_vertical (i : Index) (v : Phase) :
    standardPhaseTensor ![v,vertical i] = v.1 i := by
  rw [standardPhaseTensor_eval]
  simp only [vertical,Pi.zero_apply,mul_zero,sub_zero]
  rw [Finset.sum_eq_single i]
  · rw [unitConfig_same,mul_one]
  · intro j hj hneq
    rw [unitConfig_other hneq,mul_zero]
  · simp

theorem tensor_skew (u v : Phase) :
    standardPhaseTensor ![u,v] = -standardPhaseTensor ![v,u] := by
  rw [standardPhaseTensor_eval,standardPhaseTensor_eval,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def flatPhaseForm : Form Phase Patch 2 := fun _ => standardPhaseTensor

theorem flatPhaseForm_actual_coefficients (p : Patch) :
    EqOn (Form.inChart flatPhaseForm p) (fun _ => standardPhaseTensor) (chartAt Phase p).target := by
  intro x hx
  change standardPhaseTensor.compContinuousLinearMap (mfderiv IP IP (chartAt Phase p).symm x) =
    standardPhaseTensor
  rw [punctured_chart_inverse_mfderiv p hx]
  ext w
  rfl

def actualFlatSymplectic : SymplecticForm Phase Patch where
  form := flatPhaseForm
  isSymplectic := by
    refine ⟨?_,?_,?_⟩
    · intro p
      exact contDiffOn_const.congr (flatPhaseForm_actual_coefficients p)
    · intro p x hx
      rw [extDerivWithin_congr' (flatPhaseForm_actual_coefficients p) hx]
      simp [extDerivWithin]
      ext u
      simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    · intro p u hu
      apply Prod.ext
      · funext i
        have h := hu (vertical i)
        change standardPhaseTensor ![u,vertical i] = 0 at h
        rw [tensor_vertical] at h
        exact h
      · funext i
        have h := hu (horizontal i)
        change standardPhaseTensor ![u,horizontal i] = 0 at h
        rw [tensor_skew,tensor_horizontal,neg_eq_zero] at h
        exact h

def momentumCoordinate (i : Index) (p : Patch) : ℝ := momentumCLM i p.val

def actualHorizontalField (i : Index) : SmoothVectorField Phase Patch where
  atPoint := fun _ => horizontal i
  smooth := punctured_constant_field_smooth (horizontal i)

theorem momentumCoordinate_mfderiv (i : Index) (x : Patch) :
    mfderiv IP IR (momentumCoordinate i) x = momentumCLM i := by
  let π : Patch → Phase := Subtype.val
  have hπ : ContMDiff IP IP ∞ π := contMDiff_subtype_val
  have h : (mfderiv IP IR (momentumCoordinate i) x : Phase →L[ℝ] ℝ) =
    (mfderiv IP IR (momentumCLM i) (π x)).comp (mfderiv IP IP π x) :=
    mfderiv_comp x ((momentumCLM i).hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
      (hπ.mdifferentiableAt (by simp))
  have he : (mfderiv IP IR (momentumCLM i) (π x) : Phase →L[ℝ] ℝ) = momentumCLM i :=
    (momentumCLM i).hasFDerivAt.hasMFDerivAt.mfderiv
  rw [he,show (mfderiv IP IP π x : Phase→L[ℝ]Phase) = ContinuousLinearMap.id ℝ Phase
    from punctured_inclusion_mfderiv x] at h
  exact h

theorem horizontal_is_actual_hamiltonian (i : Index) :
    IsHamiltonianVectorField actualFlatSymplectic (momentumCoordinate i) (actualHorizontalField i) := by
  refine ⟨(momentumCLM i).contDiff.contMDiff.comp contMDiff_subtype_val,?_⟩
  intro x v
  change standardPhaseTensor ![horizontal i,v] = mfderiv IP IR (momentumCoordinate i) x v
  rw [tensor_horizontal,momentumCoordinate_mfderiv]
  rfl

def actualPuncturedHamiltonian : ActualJointHamiltonianData 2 Phase Patch where
  form := actualFlatSymplectic
  f := momentumCoordinate
  field := actualHorizontalField
  hamiltonian := horizontal_is_actual_hamiltonian
  involution := by
    intro x i j
    have hi := actualJointHamiltonianVector_unique actualFlatSymplectic (momentumCoordinate i) x
      (horizontal i) ((horizontal_is_actual_hamiltonian i).2 x)
    have hj := actualJointHamiltonianVector_unique actualFlatSymplectic (momentumCoordinate j) x
      (horizontal j) ((horizontal_is_actual_hamiltonian j).2 x)
    unfold actualJointPoissonValue
    rw [←hi,←hj]
    exact tensor_horizontal i (horizontal j)

theorem punctured_joint_integralMap (x : Patch) :
    actualJointIntegralMap actualPuncturedHamiltonian.f x = x.val.2 := rfl

theorem actual_punctured_regular_value (x : Patch) :
    Surjective (mfderiv IP IQ (actualJointIntegralMap actualPuncturedHamiltonian.f) x) := by
  let π : Patch → Phase := Subtype.val
  let L := ContinuousLinearMap.snd ℝ Config Config
  have hπ : ContMDiff IP IP ∞ π := contMDiff_subtype_val
  have hL : (mfderiv IP IQ L (π x) : Phase →L[ℝ] Config) = L :=
    L.hasFDerivAt.hasMFDerivAt.mfderiv
  have h : (mfderiv IP IQ (actualJointIntegralMap actualPuncturedHamiltonian.f) x : Phase →L[ℝ] Config) =
    (mfderiv IP IQ L (π x)).comp (mfderiv IP IP π x) :=
    mfderiv_comp x L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      (hπ.mdifferentiableAt (by simp))
  rw [hL,show (mfderiv IP IP π x : Phase →L[ℝ]Phase) = ContinuousLinearMap.id ℝ Phase
    from punctured_inclusion_mfderiv x] at h
  intro v
  refine ⟨(0,v),?_⟩
  exact congrArg (fun G : Phase →L[ℝ] Config => G (0,v)) h

theorem punctured_phase_finrank : Module.finrank ℝ Phase = 2*2 := by
  simp [Phase,Config,Module.finrank_prod]

#print axioms standardPhaseTensor_eval
#print axioms actualFlatSymplectic
#print axioms horizontal_is_actual_hamiltonian
#print axioms actualPuncturedHamiltonian
#print axioms actual_punctured_regular_value
#print axioms punctured_phase_finrank
end CannasHarness.Smooth.Ch18SingleStartPunctured
