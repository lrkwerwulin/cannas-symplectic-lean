import CannasHarness.Chapter26ActualHW20GlobalCPTorusMoment
import CannasHarness.Chapter27ActualRestrictedMomentMap

/-! The literal torus that fixes the first homogeneous coordinate in
Cannas §27.3. Its genuine native restriction derivative inserts zero
radian velocity in that coordinate. The Hamiltonian action is on the
same original projective variety and already verified Fubini--Study form. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Smooth.Ch27CPBookPolytope
open Ch21HW16 Ch25HW19Weights Ch26HW20Hopf Ch26HW20NativeCP Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch25HW19Weights
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

variable (n : ℕ)
local notation "N" => Fin (n+1)
local notation "E" => EuclideanSpace ℂ N
local notation "P" => HW20NativeCP n
local notation "F" => HW20CPModel n
local notation "T" => Fin n → Circle
local notation "U" => N → Circle
local notation "BD" => CircleProductModel (Fin n)
local notation "B" => CircleProductModel N
local notation "IT" => 𝓘(ℝ,BD)
local notation "IU" => 𝓘(ℝ,B)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The printed torus homomorphism, not an effective-quotient assumption. -/
def cpBookPhaseEmbedding : T →* U where
  toFun g := Fin.cons (α := fun _ : N => Circle) 1 g
  map_one' := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact Fin.cons_zero _ _
    · exact Fin.cons_succ _ _ i
  map_mul' g h := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

theorem cpBookPhaseEmbedding_zero (g : T) :
    cpBookPhaseEmbedding n g 0 = 1 :=
  Fin.cons_zero (α := fun _ : N => Circle) 1 g

theorem cpBookPhaseEmbedding_succ (g : T) (j : Fin n) :
    cpBookPhaseEmbedding n g j.succ = g j :=
  Fin.cons_succ (α := fun _ : N => Circle) 1 g j

theorem cpBookPhaseEmbedding_injective : Injective (cpBookPhaseEmbedding n) := by
  intro g h he
  funext i
  simpa only [cpBookPhaseEmbedding_succ] using congrFun he i.succ

theorem cpBookPhaseEmbedding_smooth : ContMDiff IT IU ∞ (cpBookPhaseEmbedding n) := by
  apply standardCircleProduct_contMDiff_of_coords N _ _
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [cpBookPhaseEmbedding_zero] using
      (contMDiff_const : ContMDiff IT (𝓡 1) ∞ (fun _ : T => (1 : Circle)))
  · simpa only [cpBookPhaseEmbedding_succ] using standardCircleProduct_eval_contMDiff (Fin n) i

/-- The literal projective action rotating coordinates 1 through n. -/
def cpBookPhaseAction : SmoothAction BD T F P :=
  restrictedAction (hw20OriginalCPTorusAction n) (cpBookPhaseEmbedding n)
    (cpBookPhaseEmbedding_smooth n)

def cpBookPhaseMoment (p : P) : BD →L[ℝ] ℝ :=
  restrictedMoment (D' := BD) (hw20OriginalCPTorusMoment n) (cpBookPhaseEmbedding n) p

theorem cpBookPhaseMoment_isMomentMap :
    IsMomentMap (cpBookPhaseAction n) (hw20OriginalFubiniStudy n) (cpBookPhaseMoment n) :=
  restricted_isMomentMap _ _ _ _ _ (hw20OriginalCPTorusMoment_isMomentMap n)

theorem cpBookPhaseAction_isHamiltonian :
    (cpBookPhaseAction n).IsHamiltonian (hw20OriginalFubiniStudy n) :=
  ⟨restricted_symplectic _ _ _ _ (hw20OriginalCPTorus_isHamiltonian n).1,
    cpBookPhaseMoment n,cpBookPhaseMoment_isMomentMap n⟩

def cpBookPhaseOnVector (g : T) (z : E) : E :=
  WithLp.toLp 2 (Fin.cons (z 0) (fun j : Fin n => (g j : ℂ) * z j.succ))

theorem cpBookPhaseAction_on_ray (g : T) (z : E) (hz : z ≠ 0) :
    (cpBookPhaseAction n).action g (hw20CPProjection n z) =
      hw20CPProjection n (cpBookPhaseOnVector n g z) := by
  change (hw20OriginalCPTorusAction n).action (cpBookPhaseEmbedding n g)
    (hw20CPProjection n z) = _
  rw [hw20OriginalCPTorusAction_on_ray _ z hz]
  apply congrArg (hw20CPProjection n)
  apply WithLp.ofLp_injective
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change hw20TorusDiagonalLinear (cpBookPhaseEmbedding n g) z 0 = _
    rw [hw20TorusDiagonalLinear_apply,cpBookPhaseEmbedding_zero,Circle.coe_one,one_mul]
    exact (Fin.cons_zero (α := fun _ : N => ℂ) (z 0) (fun j => (g j : ℂ) * z j.succ)).symm
  · change hw20TorusDiagonalLinear (cpBookPhaseEmbedding n g) z j.succ = _
    rw [hw20TorusDiagonalLinear_apply,cpBookPhaseEmbedding_succ]
    exact (Fin.cons_succ (α := fun _ : N => ℂ) (z 0) (fun j => (g j : ℂ) * z j.succ) j).symm

/-- The genuine identity derivative of the actual inclusion, calibrated
by the real radian exponential curves in both actual circle products. -/
theorem cpBookPhaseEmbedding_radianJet (a : Fin n → ℝ) :
    restrictionDerivative (D := B) (D' := BD) (cpBookPhaseEmbedding n)
      (actualNativeRadianTangent a) = actualNativeRadianTangent (Fin.cons (α := fun _ : N => ℝ) 0 a) := by
  let e : ℝ → T := fun t i => Circle.exp (t * a i)
  let e' : ℝ → U := fun t i => Circle.exp (t * (Fin.cons (α := fun _ : N => ℝ) 0 a) i)
  have he0 : e 0 = 1 := by funext i; simp [e]
  have he : HasMFDerivAt IR IT e 0 (toSpanSingleton ℝ (actualNativeRadianTangent a)) :=
    actualNativeRadianTangent_initialDerivative a
  have he' : HasMFDerivAt IR IU e' 0 (toSpanSingleton ℝ
      (actualNativeRadianTangent (Fin.cons (α := fun _ : N => ℝ) 0 a))) :=
    actualNativeRadianTangent_initialDerivative (Fin.cons (α := fun _ : N => ℝ) 0 a)
  have hC : ((cpBookPhaseEmbedding n : T → U) ∘ e) = e' := by
    funext t j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [e',cpBookPhaseEmbedding_zero]
    · simp [e,e',cpBookPhaseEmbedding_succ]
  have hi := (cpBookPhaseEmbedding_smooth n).mdifferentiableAt (x := e 0) (by simp)
  let M : (ℝ → U) → (ℝ →L[ℝ] B) := fun f => mfderiv IR IU f 0
  have hchain : M ((cpBookPhaseEmbedding n : T → U) ∘ e) =
      (show BD →L[ℝ] B from mfderiv IT IU (cpBookPhaseEmbedding n) (e 0)).comp
        (toSpanSingleton ℝ (actualNativeRadianTangent a)) :=
    (hi.hasMFDerivAt.comp (0 : ℝ) he).mfderiv
  have hE : M e' = toSpanSingleton ℝ
      (actualNativeRadianTangent (Fin.cons (α := fun _ : N => ℝ) 0 a)) := he'.mfderiv
  have h := hchain.symm.trans ((congrArg M hC).trans hE)
  rw [he0] at h
  have h' := congrArg (fun C : ℝ →L[ℝ] B => C 1) h
  change (restrictionDerivative (D := B) (D' := BD) (cpBookPhaseEmbedding n))
    ((1:ℝ) • actualNativeRadianTangent a) = (1:ℝ) • actualNativeRadianTangent (Fin.cons (α := fun _ : N => ℝ) 0 a) at h'
  simpa only [one_smul] using h'

/-- Textbook radian-coordinate dual vector, obtained from the proven
native moment map, rather than an unrelated expression with desired range. -/
def cpBookMomentCoordinates (p : P) (j : Fin n) : ℝ :=
  cpBookPhaseMoment n p (actualNativeRadianTangent (Pi.single j 1))

theorem cpBookPhaseMoment_radian_formula (z : E) (hz : z ≠ 0) (a : Fin n → ℝ) :
    cpBookPhaseMoment n (hw20CPProjection n z) (actualNativeRadianTangent a) =
      ∑ j : Fin n, (-(1/2 : ℝ) * Complex.normSq (z j.succ) / bookSquareNorm z) * a j := by
  change hw20OriginalCPTorusMoment n (hw20CPProjection n z)
    (restrictionDerivative (D := B) (D' := BD) (cpBookPhaseEmbedding n)
      (actualNativeRadianTangent a)) = _
  rw [cpBookPhaseEmbedding_radianJet,hw20OriginalCPTorusMoment_radian_formula z hz,
    Fin.sum_univ_succ,Fin.cons_zero,mul_zero,zero_add]
  simp only [Fin.cons_succ]

theorem cpBookMomentCoordinates_formula (z : E) (hz : z ≠ 0) (j : Fin n) :
    cpBookMomentCoordinates n (hw20CPProjection n z) j =
      -(1/2 : ℝ) * Complex.normSq (z j.succ) / bookSquareNorm z := by
  classical
  rw [cpBookMomentCoordinates,cpBookPhaseMoment_radian_formula n z hz]
  simp [Pi.single_apply,mul_ite]

#print axioms cpBookPhaseEmbedding_smooth
#print axioms cpBookPhaseAction_isHamiltonian
#print axioms cpBookPhaseAction_on_ray
#print axioms cpBookPhaseEmbedding_radianJet
#print axioms cpBookMomentCoordinates_formula
end CannasHarness.Smooth.Ch27CPBookPolytope
