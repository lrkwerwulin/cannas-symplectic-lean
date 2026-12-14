import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The actual two-point rigid-rod example of Cannas §19.2.
Literal unequal-mass center, physical length-axis sphere and original
mass-weighted kinetic quadratic form, with no assumed constraint atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section
open Set Function Filter
open scoped BigOperators InnerProductSpace Topology
namespace CannasHarness.Chapter19ActualTwoMassRigidRod

abbrev Position := EuclideanSpace ℝ (Fin 3)
abbrev Pair := Position × Position

def firstMassRatio (m₁ m₂ : ℝ) : ℝ := m₁/(m₁+m₂)
def secondMassRatio (m₁ m₂ : ℝ) : ℝ := m₂/(m₁+m₂)
def reducedMass (m₁ m₂ : ℝ) : ℝ := m₁*m₂/(m₁+m₂)

def centerAxisMap (m₁ m₂ : ℝ) : Pair →L[ℝ] Pair :=
  ((firstMassRatio m₁ m₂) • ContinuousLinearMap.fst ℝ Position Position +
    (secondMassRatio m₁ m₂) • ContinuousLinearMap.snd ℝ Position Position).prod
      (ContinuousLinearMap.snd ℝ Position Position -
        ContinuousLinearMap.fst ℝ Position Position)

def restoreMassPair (m₁ m₂ : ℝ) : Pair →L[ℝ] Pair :=
  (ContinuousLinearMap.fst ℝ Position Position -
    (secondMassRatio m₁ m₂) • ContinuousLinearMap.snd ℝ Position Position).prod
  (ContinuousLinearMap.fst ℝ Position Position +
    (firstMassRatio m₁ m₂) • ContinuousLinearMap.snd ℝ Position Position)

theorem centerAxisMap_formula (m₁ m₂ : ℝ) (x : Pair) :
    centerAxisMap m₁ m₂ x =
      ((firstMassRatio m₁ m₂) • x.1+(secondMassRatio m₁ m₂) • x.2,x.2-x.1) :=
  rfl

theorem restoreMassPair_formula (m₁ m₂ : ℝ) (y : Pair) :
    restoreMassPair m₁ m₂ y =
      (y.1-(secondMassRatio m₁ m₂) • y.2,y.1+(firstMassRatio m₁ m₂) • y.2) :=
  rfl

private theorem posTotal {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) : 0 < m₁+m₂ :=
  add_pos h₁ h₂

theorem restore_centerAxis {m₁ m₂ : ℝ} (hM : m₁+m₂ ≠ 0) (x : Pair) :
    restoreMassPair m₁ m₂ (centerAxisMap m₁ m₂ x) = x := by
  rw [restoreMassPair_formula,centerAxisMap_formula]
  apply Prod.ext
  · apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    funext i
    change (m₁/(m₁+m₂))*x.1 i + (m₂/(m₁+m₂))*x.2 i - (m₂/(m₁+m₂))*(x.2 i-x.1 i) = x.1 i
    field_simp [hM]
    ring
  · apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    funext i
    change (m₁/(m₁+m₂))*x.1 i + (m₂/(m₁+m₂))*x.2 i + (m₁/(m₁+m₂))*(x.2 i-x.1 i) = x.2 i
    field_simp [hM]
    ring

theorem centerAxis_restore {m₁ m₂ : ℝ} (hM : m₁+m₂ ≠ 0) (y : Pair) :
    centerAxisMap m₁ m₂ (restoreMassPair m₁ m₂ y) = y := by
  rw [centerAxisMap_formula,restoreMassPair_formula]
  apply Prod.ext
  · apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    funext i
    change (m₁/(m₁+m₂))*(y.1 i-(m₂/(m₁+m₂))*y.2 i) +
      (m₂/(m₁+m₂))*(y.1 i+(m₁/(m₁+m₂))*y.2 i) = y.1 i
    field_simp [hM]
    ring
  · apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    funext i
    change y.1 i+(m₁/(m₁+m₂))*y.2 i-(y.1 i-(m₂/(m₁+m₂))*y.2 i) = y.2 i
    field_simp [hM]
    ring

/-- Actual native continuous linear coordinate change before
restricting to a rigid rod. -/
def centerAxisEquiv {m₁ m₂ : ℝ} (hM : m₁+m₂ ≠ 0) : Pair ≃L[ℝ] Pair :=
  ContinuousLinearEquiv.equivOfInverse (centerAxisMap m₁ m₂) (restoreMassPair m₁ m₂)
    (restore_centerAxis hM) (centerAxis_restore hM)

def rodConfigurations (ℓ : ℝ) : Set Pair := {x | ‖x.2-x.1‖ = ℓ}
def rodAxes (ℓ : ℝ) : Set Position := Metric.sphere 0 ℓ

theorem rodAxes_iff (ℓ : ℝ) (d : Position) : d ∈ rodAxes ℓ ↔ ‖d‖ = ℓ := by
  simp [rodAxes]

/-- The literal two position vectors constrained by a rod of length ℓ
give the true product of the center space and the length-ℓ axis sphere. -/
def rigidRodCoordinates {m₁ m₂ : ℝ} (hM : m₁+m₂ ≠ 0) (ℓ : ℝ) :
    rodConfigurations ℓ ≃ₜ Position × rodAxes ℓ where
  toFun x :=
    ((centerAxisMap m₁ m₂ x).1,⟨(centerAxisMap m₁ m₂ x).2,
      (rodAxes_iff ℓ _).2 x.property⟩)
  invFun y := ⟨restoreMassPair m₁ m₂ (y.1,y.2),by
    change ‖(centerAxisMap m₁ m₂ (restoreMassPair m₁ m₂ (y.1,y.2))).2‖ = ℓ
    rw [centerAxis_restore hM]
    exact (rodAxes_iff ℓ _).1 y.2.property⟩
  left_inv x := Subtype.ext (restore_centerAxis hM x.val)
  right_inv y := by
    have h := centerAxis_restore hM (y.1,(y.2:Position))
    apply Prod.ext
    · change (centerAxisMap m₁ m₂ (restoreMassPair m₁ m₂ (y.1,y.2))).1 = y.1
      exact congrArg (fun z : Pair ↦ z.1) h
    · apply Subtype.ext
      change (centerAxisMap m₁ m₂ (restoreMassPair m₁ m₂ (y.1,y.2))).2 = y.2.val
      exact congrArg (fun z : Pair ↦ z.2) h
  continuous_toFun := by
    have h : Continuous (fun x : rodConfigurations ℓ ↦ centerAxisMap m₁ m₂ x.val) :=
      (centerAxisMap m₁ m₂).continuous.comp continuous_subtype_val
    exact h.fst.prodMk (h.snd.subtype_mk _)
  continuous_invFun :=
    ((restoreMassPair m₁ m₂).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

def originalParticleKinetic (m₁ m₂ : ℝ) (v : Pair) : ℝ :=
  m₁*‖v.1‖^2/2+m₂*‖v.2‖^2/2

def centerAxisKinetic (m₁ m₂ : ℝ) (v : Pair) : ℝ :=
  (m₁+m₂)*‖v.1‖^2/2+(reducedMass m₁ m₂)*‖v.2‖^2/2

theorem reducedMass_pos {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    0 < reducedMass m₁ m₂ :=
  div_pos (mul_pos h₁ h₂) (posTotal h₁ h₂)

theorem original_kinetic_restore {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (v : Pair) :
    originalParticleKinetic m₁ m₂ (restoreMassPair m₁ m₂ v) = centerAxisKinetic m₁ m₂ v := by
  have hM := posTotal h₁ h₂
  have hα : 0 < firstMassRatio m₁ m₂ := div_pos h₁ hM
  have hβ : 0 < secondMassRatio m₁ m₂ := div_pos h₂ hM
  rw [restoreMassPair_formula]
  change m₁*‖v.1-(secondMassRatio m₁ m₂) • v.2‖^2/2+
    m₂*‖v.1+(firstMassRatio m₁ m₂) • v.2‖^2/2 =
    (m₁+m₂)*‖v.1‖^2/2+reducedMass m₁ m₂*‖v.2‖^2/2
  rw [norm_sub_sq_real,norm_add_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hα,abs_of_pos hβ,real_inner_smul_right]
  unfold reducedMass firstMassRatio secondMassRatio
  field_simp [hM.ne']
  ring

/-- Literal original two-particle kinetic form. Its mixed term
cancels at the physical mass center, with the exact reduced mass. -/
theorem original_kinetic_center_axis {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (v : Pair) :
    originalParticleKinetic m₁ m₂ v = centerAxisKinetic m₁ m₂ (centerAxisMap m₁ m₂ v) := by
  have h := original_kinetic_restore h₁ h₂ (centerAxisMap m₁ m₂ v)
  rwa [restore_centerAxis (posTotal h₁ h₂).ne'] at h

theorem actual_center_axis_hasDerivAt (m₁ m₂ : ℝ) {γ : ℝ → Pair} {v : Pair} {t : ℝ}
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun u ↦ centerAxisMap m₁ m₂ (γ u)) (centerAxisMap m₁ m₂ v) t :=
  (centerAxisMap m₁ m₂).hasFDerivAt.comp_hasDerivAt t hγ

theorem actual_path_kinetic {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    {γ : ℝ → Pair} {v : Pair} {t : ℝ} (hγ : HasDerivAt γ v t) :
    originalParticleKinetic m₁ m₂ (deriv γ t) =
      centerAxisKinetic m₁ m₂ (deriv (fun u ↦ centerAxisMap m₁ m₂ (γ u)) t) := by
  rw [hγ.deriv,(actual_center_axis_hasDerivAt m₁ m₂ hγ).deriv]
  exact original_kinetic_center_axis h₁ h₂ v


def axisVelocity (v : Pair) : Position := v.2-v.1
private def positionCoordinate (i : Fin 3) : Position →L[ℝ] ℝ :=
  PiLp.proj (p := (2:ENNReal)) (β := fun _ : Fin 3 ↦ ℝ) i

/-- Actual fixed length forces the genuine relative velocity to be
orthogonal to the actual axis. No smooth constraint atlas is assumed. -/
theorem actual_fixed_rod_axis_tangent {γ : ℝ → Pair} {v : Pair} {t ℓ : ℝ}
    (hγ : HasDerivAt γ v t) (hrod : ∀ᶠ u in 𝓝 t, γ u ∈ rodConfigurations ℓ) :
    ⟪axisVelocity (γ t),axisVelocity v⟫_ℝ = 0 := by
  let D : Pair →L[ℝ] Position := ContinuousLinearMap.snd ℝ Position Position -
    ContinuousLinearMap.fst ℝ Position Position
  have hD : HasDerivAt (fun u ↦ axisVelocity (γ u)) (axisVelocity v) t :=
    D.hasFDerivAt.comp_hasDerivAt t hγ
  have hi (i : Fin 3) : HasDerivAt (fun u ↦ axisVelocity (γ u) i)
      (axisVelocity v i) t :=
    (positionCoordinate i).hasFDerivAt.comp_hasDerivAt t hD
  have hsq (i : Fin 3) : HasDerivAt (fun u ↦ (axisVelocity (γ u) i)^2)
      (2*(axisVelocity (γ t) i*axisVelocity v i)) t := by
    rw [show (fun u ↦ (axisVelocity (γ u) i)^2) =
        (fun u ↦ axisVelocity (γ u) i*axisVelocity (γ u) i) from
      funext (fun _ ↦ pow_two _)]
    exact ((hi i).fun_mul (hi i)).congr_deriv (by ring)
  have hS := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hsq i)
  have he : (fun u ↦ ∑ i : Fin 3, (axisVelocity (γ u) i)^2) =
      (fun u ↦ ‖axisVelocity (γ u)‖^2) := by
    funext u
    exact (EuclideanSpace.real_norm_sq_eq _).symm
  have hh : (∑ i : Fin 3, 2*(axisVelocity (γ t) i*axisVelocity v i)) =
      2*⟪axisVelocity (γ t),axisVelocity v⟫_ℝ := by
    simp only [PiLp.inner_apply,Real.inner_apply,Finset.mul_sum]
  rw [he,hh] at hS
  have hc : (fun u ↦ ‖axisVelocity (γ u)‖^2) =ᶠ[𝓝 t] (fun _ ↦ ℓ^2) := by
    filter_upwards [hrod] with u hu
    exact congrArg (fun x : ℝ ↦ x^2) hu
  have hzero := hc.deriv_eq
  rw [hS.deriv,deriv_const] at hzero
  linarith

#print axioms centerAxis_restore
#print axioms rigidRodCoordinates
#print axioms original_kinetic_restore
#print axioms original_kinetic_center_axis
#print axioms actual_center_axis_hasDerivAt
#print axioms actual_path_kinetic
#print axioms actual_fixed_rod_axis_tangent
end CannasHarness.Chapter19ActualTwoMassRigidRod
