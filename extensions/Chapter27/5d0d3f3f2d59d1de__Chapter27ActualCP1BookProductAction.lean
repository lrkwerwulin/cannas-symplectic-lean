import CannasHarness.Chapter27ActualCPBookPhaseSubtorus
import CannasHarness.Chapter25ActualHW19DiagonalMoment

/-! The original independent phase action of the literal two-coordinate
torus on the actual product of the two already verified original CP¹
manifolds. The product form is the exact sum of the pullbacks. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Smooth.Ch27CPBookPolytope
open Ch21HW16 Ch25HW19 Ch25HW19Weights Ch26HW20Hopf Ch26HW20NativeCP Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch25HW19
open scoped CannasHarness.Smooth.Ch25HW19Weights
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

local notation "P" => HW20NativeCP 1
local notation "F" => HW20CPModel 1
local notation "E" => EuclideanSpace ℂ (Fin 2)
local notation "T" => Fin 2 → Circle
local notation "S" => Fin 1 → Circle
local notation "BT" => CircleProductModel (Fin 2)
local notation "BS" => CircleProductModel (Fin 1)
local notation "IT" => 𝓘(ℝ,BT)
local notation "IS" => 𝓘(ℝ,BS)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Pick one actual phase; the other coordinate acts identically on
this factor rather than coupling it to a diagonal rotation. -/
def cpProductFactorProjection (i : Fin 2) : T →* S where
  toFun g _ := g i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem cpProductFactorProjection_smooth (i : Fin 2) :
    ContMDiff IT IS ∞ (cpProductFactorProjection i) :=
  standardCircleProduct_contMDiff_of_coords (Fin 1) _ _
    (fun _ => standardCircleProduct_eval_contMDiff (Fin 2) i)

theorem cpProductFactorProjection_radianJet (i : Fin 2) (a : Fin 2 → ℝ) :
    restrictionDerivative (D := BS) (D' := BT) (cpProductFactorProjection i)
      (actualNativeRadianTangent a) = actualNativeRadianTangent (fun _ : Fin 1 => a i) := by
  let e : ℝ → T := fun t j => Circle.exp (t * a j)
  let e' : ℝ → S := fun t _ => Circle.exp (t * a i)
  have he0 : e 0 = 1 := by funext j; simp [e]
  have he : HasMFDerivAt IR IT e 0 (toSpanSingleton ℝ (actualNativeRadianTangent a)) :=
    actualNativeRadianTangent_initialDerivative a
  have he' : HasMFDerivAt IR IS e' 0 (toSpanSingleton ℝ
      (actualNativeRadianTangent (fun _ : Fin 1 => a i))) :=
    actualNativeRadianTangent_initialDerivative _
  have hC : ((cpProductFactorProjection i : T → S) ∘ e) = e' := rfl
  have hi := (cpProductFactorProjection_smooth i).mdifferentiableAt (x := e 0) (by simp)
  let M : (ℝ → S) → (ℝ →L[ℝ] BS) := fun f => mfderiv IR IS f 0
  have hchain : M ((cpProductFactorProjection i : T → S) ∘ e) =
      (show BT →L[ℝ] BS from mfderiv IT IS (cpProductFactorProjection i) (e 0)).comp
        (toSpanSingleton ℝ (actualNativeRadianTangent a)) :=
    (hi.hasMFDerivAt.comp (0 : ℝ) he).mfderiv
  have hE : M e' = toSpanSingleton ℝ (actualNativeRadianTangent (fun _ : Fin 1 => a i)) :=
    he'.mfderiv
  have h := hchain.symm.trans ((congrArg M hC).trans hE)
  rw [he0] at h
  have h' := congrArg (fun C : ℝ →L[ℝ] BS => C 1) h
  change restrictionDerivative (D := BS) (D' := BT) (cpProductFactorProjection i)
    ((1:ℝ) • actualNativeRadianTangent a) =
      (1:ℝ) • actualNativeRadianTangent (fun _ : Fin 1 => a i) at h'
  simpa only [one_smul] using h'

def cpProductFactorAction (i : Fin 2) : SmoothAction BT T F P :=
  restrictedAction (cpBookPhaseAction 1) (cpProductFactorProjection i)
    (cpProductFactorProjection_smooth i)

def cpProductFactorMoment (i : Fin 2) (p : P) : BT →L[ℝ] ℝ :=
  restrictedMoment (D' := BT) (cpBookPhaseMoment 1) (cpProductFactorProjection i) p

theorem cpProductFactor_isMomentMap (i : Fin 2) :
    IsMomentMap (cpProductFactorAction i) (hw20OriginalFubiniStudy 1) (cpProductFactorMoment i) :=
  restricted_isMomentMap _ _ _ _ _ (cpBookPhaseMoment_isMomentMap 1)

theorem cpProductFactor_isSymplectic (i : Fin 2) :
    (cpProductFactorAction i).IsSymplectic (hw20OriginalFubiniStudy 1) :=
  restricted_symplectic _ _ _ _ (cpBookPhaseAction_isHamiltonian 1).1

def cpBookProductSymplectic : SymplecticForm (F × F) (P × P) :=
  actualProductSymplectic (hw20OriginalFubiniStudy 1) (hw20OriginalFubiniStudy 1)

theorem cpBookProductSymplectic_eval (p : P × P) (u v : F × F) :
    Form.eval₂ cpBookProductSymplectic.form p u v =
      Form.eval₂ (hw20OriginalFubiniStudy 1).form p.1 u.1 v.1 +
      Form.eval₂ (hw20OriginalFubiniStudy 1).form p.2 u.2 v.2 :=
  actualProductSymplectic_eval₂ _ _ p u v

/-- Both factors are acted on by the same original T², but the two
actually used projections are different and carry independent phases. -/
def cpBookProductAction : SmoothAction BT T (F × F) (P × P) :=
  actualDiagonalAction (cpProductFactorAction 0) (cpProductFactorAction 1)

def cpBookProductMoment : P × P → BT →L[ℝ] ℝ :=
  actualDiagonalMoment (cpProductFactorMoment 0) (cpProductFactorMoment 1)

theorem cpBookProduct_isMomentMap :
    IsMomentMap cpBookProductAction cpBookProductSymplectic cpBookProductMoment :=
  actualDiagonalSum_isMomentMap (cpProductFactor_isMomentMap 0) (cpProductFactor_isMomentMap 1)

theorem cpBookProduct_isHamiltonian : cpBookProductAction.IsHamiltonian cpBookProductSymplectic :=
  ⟨actualDiagonalAction_isSymplectic (cpProductFactor_isSymplectic 0) (cpProductFactor_isSymplectic 1),
    cpBookProductMoment,cpBookProduct_isMomentMap⟩

def cpBookRotateSecond (g : Circle) (z : E) : E :=
  WithLp.toLp 2 ![z 0,(g : ℂ) * z 1]

theorem cpProductFactor_action_on_ray (i : Fin 2) (g : T) (z : E) (hz : z ≠ 0) :
    (cpProductFactorAction i).action g (hw20CPProjection 1 z) =
      hw20CPProjection 1 (cpBookRotateSecond (g i) z) := by
  change (cpBookPhaseAction 1).action (cpProductFactorProjection i g) (hw20CPProjection 1 z) = _
  rw [cpBookPhaseAction_on_ray 1 _ z hz]
  apply congrArg (hw20CPProjection 1)
  apply WithLp.ofLp_injective
  funext j
  fin_cases j <;> rfl

theorem cpBookProductAction_on_rays (g : T) (z w : E) (hz : z ≠ 0) (hw : w ≠ 0) :
    cpBookProductAction.action g (hw20CPProjection 1 z,hw20CPProjection 1 w) =
      (hw20CPProjection 1 (cpBookRotateSecond (g 0) z),
       hw20CPProjection 1 (cpBookRotateSecond (g 1) w)) :=
  Prod.ext (cpProductFactor_action_on_ray 0 g z hz) (cpProductFactor_action_on_ray 1 g w hw)

/-- In original real angles the factor's scalar moment couples only to
the selected coordinate of the original two-dimensional Lie algebra. -/
theorem cpProductFactorMoment_radian_formula (i : Fin 2) (p : P) (a : Fin 2 → ℝ) :
    cpProductFactorMoment i p (actualNativeRadianTangent a) =
      cpBookMomentCoordinates 1 p 0 * a i := by
  obtain ⟨z,hz,rfl⟩ := hw20CPProjection_exists_nonzero p
  change cpBookPhaseMoment 1 (hw20CPProjection 1 z)
    (restrictionDerivative (D := BS) (D' := BT) (cpProductFactorProjection i)
      (actualNativeRadianTangent a)) = _
  rw [cpProductFactorProjection_radianJet,cpBookPhaseMoment_radian_formula 1 z hz,
    cpBookMomentCoordinates_formula 1 z hz,Fin.sum_univ_one]

theorem cpBookProductMoment_radian_formula (p : P × P) (a : Fin 2 → ℝ) :
    cpBookProductMoment p (actualNativeRadianTangent a) =
      cpBookMomentCoordinates 1 p.1 0 * a 0 + cpBookMomentCoordinates 1 p.2 0 * a 1 := by
  exact congrArg₂ (· + ·) (cpProductFactorMoment_radian_formula 0 p.1 a)
    (cpProductFactorMoment_radian_formula 1 p.2 a)

#print axioms cpProductFactorProjection_radianJet
#print axioms cpBookProductSymplectic_eval
#print axioms cpBookProduct_isMomentMap
#print axioms cpBookProduct_isHamiltonian
#print axioms cpBookProductAction_on_rays
#print axioms cpBookProductMoment_radian_formula
end CannasHarness.Smooth.Ch27CPBookPolytope
