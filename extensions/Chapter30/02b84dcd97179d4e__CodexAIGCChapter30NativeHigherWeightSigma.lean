import CannasHarness.CodexAIGCChapter30NativeRadialMetricConnection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Literal signed coordinate one-form σ on the higher-dimensional
real Euclidean weight model, and its native exterior derivative. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3300000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter Module
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeHigherWeight

/-- The native ℓ² Euclidean model, with each real pair ordered x,y. -/
abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 2)

variable {n : ℕ}

def coord (i : Fin n) (k : Fin 2) : Model n →L[ℝ] ℝ := EuclideanSpace.proj (i,k)

theorem coord_apply (i : Fin n) (k : Fin 2) (z : Model n) : coord i k z = z (i,k) := rfl

/-- The radian tangent velocity of the indicated signed block rotations;
below the actual polynomial primitive is normalized against this vector. -/
def velocity (w : Fin n → ℤ) (z : Model n) : Model n :=
  WithLp.toLp 2 (fun i : Fin n × Fin 2 =>
    if i.2 = 0 then -(w i.1 : ℝ) * z (i.1,1) else (w i.1 : ℝ) * z (i.1,0))

theorem velocity_x (w : Fin n → ℤ) (z : Model n) (i : Fin n) :
    velocity w z (i,0) = -(w i : ℝ) * z (i,1) := by
  simp [velocity]

theorem velocity_y (w : Fin n → ℤ) (z : Model n) (i : Fin n) :
    velocity w z (i,1) = (w i : ℝ) * z (i,0) := by
  simp [velocity]

/-- σ = Σ_j (x_j dy_j − y_j dx_j)/w_j, as a genuine continuous
linear function taking each point to a continuous covector. -/
def sigmaCovector (w : Fin n → ℤ) : Model n →L[ℝ] Model n →L[ℝ] ℝ :=
  ∑ i, (w i : ℝ)⁻¹ •
    ((coord i 0).smulRight (coord i 1) - (coord i 1).smulRight (coord i 0))

theorem sigmaCovector_apply (w : Fin n → ℤ) (z v : Model n) :
    sigmaCovector w z v =
      ∑ i, (w i : ℝ)⁻¹ * (z (i,0)*v (i,1) - z (i,1)*v (i,0)) := by
  simp [sigmaCovector,coord_apply]

theorem sigmaCovector_skew (w : Fin n → ℤ) (x y : Model n) :
    sigmaCovector w x y = -sigmaCovector w y x := by
  rw [sigmaCovector_apply,sigmaCovector_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sigmaCovector_velocity (w : Fin n → ℤ) (hw : ∀ i, w i ≠ 0) (z : Model n) :
    sigmaCovector w z (velocity w z) = ‖z‖^2 := by
  rw [sigmaCovector_apply, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have hwi : (w i : ℝ) ≠ 0 := by exact_mod_cast hw i
  rw [velocity_x,velocity_y, Fin.sum_univ_two]
  field_simp
  ring

def sigmaField (w : Fin n → ℤ) : Model n →L[ℝ] NativeAlt (Model n) 1 :=
  let e := ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1)
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp (sigmaCovector w)

theorem sigmaField_apply (w : Fin n → ℤ) (z : Model n) (v : Fin 1 → Model n) :
    sigmaField w z v = sigmaCovector w z (v 0) := rfl

/-- σ as a native smooth differential one-form on the self-model. -/
def sigma (w : Fin n → ℤ) : Form (Model n) (Model n) 1 := fun z => sigmaField w z

theorem sigma_inChart (w : Fin n → ℤ) (p : Model n) :
    Form.inChart (sigma w) p = sigmaField w := by
  funext y
  unfold Form.inChart Form.pullback
  rw [chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
  change (sigma w y).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,Model n) (id : Model n → Model n) y) = _
  rw [mfderiv_id]
  rfl

theorem sigma_smooth (w : Fin n → ℤ) : (sigma w).IsSmooth := by
  intro p
  rw [sigma_inChart]
  exact (sigmaField w).contDiff.contDiffOn

/-- Actual derivative of the covector field, including the factor of two
from the alternating differential. No independent curvature is defined. -/
theorem sigma_extDeriv_eval (w : Fin n → ℤ) (z u v : Model n) :
    extDeriv (sigmaField w) z ![u,v] = 2*sigmaCovector w u v := by
  rw [extDeriv, (sigmaField w).fderiv, alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h0 : (0:Fin 2).removeNth (![u,v] : Fin 2 → Model n) = ![v] := by
    funext j
    fin_cases j
    rfl
  have h1 : (1:Fin 2).removeNth (![u,v] : Fin 2 → Model n) = ![u] := by
    funext j
    fin_cases j
    rfl
  rw [h0,h1,sigmaField_apply,sigmaField_apply]
  have hzero : (![u,v] : Fin 2 → Model n) 0 = u := rfl
  have hone : (![u,v] : Fin 2 → Model n) 1 = v := rfl
  rw [hzero,hone]
  have hv0 : (![v] : Fin 1 → Model n) 0 = v := rfl
  have hu0 : (![u] : Fin 1 → Model n) 0 = u := rfl
  rw [hv0,hu0]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul]
  rw [sigmaCovector_skew w v u]
  ring

theorem sigma_d_eval (w : Fin n → ℤ) (z u v : Model n) :
    Form.eval₂ (sigma w).exteriorDerivative z u v = 2*sigmaCovector w u v := by
  let c := chartAt (Model n) z
  have hz : c z ∈ c.target := c.map_source (mem_chart_source (Model n) z)
  have h := congrArg (fun A : NativeAlt (Model n) 2 => A ![u,v])
    (nativeExteriorDerivative_inChart (sigma w) (sigma_smooth w) z hz)
  have hC : c = OpenPartialHomeomorph.refl (Model n) := chartAt_self_eq
  have hI (A : Form (Model n) (Model n) 2) : Form.inChart A z z = A z := by
    unfold Form.inChart Form.pullback
    rw [chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
    change (A z).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,Model n) (id : Model n → Model n) z) = _
    rw [mfderiv_id]
    rfl
  rw [sigma_inChart] at h
  change Form.inChart (sigma w).exteriorDerivative z (c z) ![u,v] =
    extDerivWithin (sigmaField w) c.target (c z) ![u,v] at h
  rw [hC, OpenPartialHomeomorph.refl_target, OpenPartialHomeomorph.refl_apply] at h
  simp only [id_eq] at h
  rw [hI, extDerivWithin_univ] at h
  exact h.trans (sigma_extDeriv_eval w z u v)

/-- Radial transgression with the exact factor needed for the positive
outward contraction formula. -/
theorem sigma_radial_transgression (w : Fin n → ℤ) (z v : Model n) :
    Form.eval₁ (sigma w) z v = (1/2:ℝ) * Form.eval₂ (sigma w).exteriorDerivative z z v := by
  rw [sigma_d_eval]
  change sigmaCovector w z v = (1/2:ℝ) * (2*sigmaCovector w z v)
  ring

end CannasHarness.Smooth.NativeHigherWeight
