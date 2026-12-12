import CannasHarness.Chapter22ActualHW17AdjointGenerator
import CannasHarness.Chapter22ActualHW17KksCoadjointVelocity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Independently test the native group differential through a line in its
actual extended chart, and the KKS source with a different explicit
nonabelian Lie algebra from the earlier affine Poisson RAW. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch22HW17
open CannasHarness.Smooth.Ch22HW17.NativeGroup
namespace CannasHW17GeneratorRAW

section Native
variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

theorem rawNativeCoadjointLineDerivative (ξ : E →L[ℝ] ℝ) (X Y : GroupLieAlgebra I G) :
    deriv (fun t : ℝ =>
      actualCoadjoint I ((extChartAt I (1 : G)).symm ((extChartAt I (1 : G)) 1 + t • (show E from X))) ξ Y) 0 =
      ξ (show E from (⁅Y,X⁆ : GroupLieAlgebra I G)) := by
  let a := (extChartAt I (1 : G)) 1
  let χ := (extChartAt I (1 : G)).symm
  let D := E →L[ℝ] ℝ
  let W : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight X
  let F : ℝ → E := fun t => a + W t
  let γ : ℝ → G := χ ∘ F
  let C : G → D := fun g => actualCoadjoint I g ξ
  let eval : D →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ Y
  have hF0 : F 0 = a := by simp [F]
  have hγ0 : γ 0 = (1 : G) := by
    change χ (F 0) = _
    rw [hF0]
    exact actualGroupChartBase (G := G) I
  have hχ : MDifferentiableAt 𝓘(ℝ,E) I χ a :=
    (actualGroupChartSymm_smoothAtBase (G := G) I).mdifferentiableAt (by simp)
  have hχD : mfderiv 𝓘(ℝ,E) I χ a = ContinuousLinearMap.id ℝ E :=
    actualGroupChartSymm_derivativeAtBase (G := G) I
  have hX : HasFDerivAt F W 0 := W.hasFDerivAt.const_add a
  have hχ' : HasMFDerivAt 𝓘(ℝ,E) I χ (F 0) (ContinuousLinearMap.id ℝ E) := by
    rw [hF0,← hχD]
    exact hχ.hasMFDerivAt
  have hΓ : HasMFDerivAt 𝓘(ℝ,ℝ) I γ 0 W := by
    have h := hχ'.comp (0 : ℝ) hX.hasMFDerivAt
    exact h
  have hc : ContMDiff I 𝓘(ℝ,D) ∞ C :=
    (actualCoadjoint_smooth (G := G) I).comp (contMDiff_id.prodMk contMDiff_const)
  have hs : MDifferentiableAt I 𝓘(ℝ,D) C (γ 0) :=
    hc.contMDiffAt.mdifferentiableAt (by simp)
  have hC := (hs.hasMFDerivAt.comp (0 : ℝ) hΓ).hasFDerivAt
  have ht := (eval.hasFDerivAt.comp (0 : ℝ) hC).hasDerivAt.deriv
  change deriv ((eval : D → ℝ) ∘ (C ∘ γ)) 0 = _
  refine ht.trans ?_
  let Q : E →L[ℝ] D := mfderiv I 𝓘(ℝ,D) C (γ 0)
  change Q ((1 : ℝ) • (show E from X)) Y = _
  have hQ : Q = actualCoadjointOrbitDerivative (G := G) I ξ := by
    change mfderiv I 𝓘(ℝ,D) C (γ 0) = _
    rw [hγ0]
    rfl
  rw [one_smul,hQ]
  exact homework17_2_actual_coadjoint_generator I ξ X Y
end Native

section Heisenberg
local notation "H3" => (ℝ × ℝ × ℝ)

def bracket3 (x y : H3) : H3 := (0,0,x.1*y.2.1-y.1*x.2.1)

local instance : LieRing H3 where
  toAddCommGroup := inferInstance
  bracket := bracket3
  add_lie x y z := by
    change bracket3 (x+y) z = bracket3 x z + bracket3 y z
    ext <;> simp [bracket3]
    ring
  lie_add x y z := by
    change bracket3 x (y+z) = bracket3 x y + bracket3 x z
    ext <;> simp [bracket3]
    ring
  lie_self x := by
    change bracket3 x x = 0
    ext <;> simp [bracket3]
  leibniz_lie x y z := by
    change bracket3 x (bracket3 y z) = bracket3 (bracket3 x y) z + bracket3 y (bracket3 x z)
    ext <;> simp [bracket3]

local instance : LieAlgebra ℝ H3 where
  toModule := inferInstance
  lie_smul r x y := by
    change bracket3 x (r • y) = r • bracket3 x y
    ext <;> simp [bracket3,smul_eq_mul]
    ring

def centerValue : Module.Dual ℝ H3 :=
  (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem rawHeisenbergActualKksSign :
    Kks.form H3 centerValue (Kks.actualVelocity H3 centerValue (1,0,0))
      (Kks.actualVelocity H3 centerValue (0,1,0)) = 1 := by
  rw [Kks.form_on_generators]
  change (1:ℝ)*1 - 0*0 = 1
  norm_num

theorem rawHeisenbergActualKksSignReversed :
    Kks.form H3 centerValue (Kks.actualVelocity H3 centerValue (0,1,0))
      (Kks.actualVelocity H3 centerValue (1,0,0)) = -1 := by
  rw [Kks.form_on_generators]
  change (0:ℝ)*0 - 1*1 = -1
  norm_num

theorem rawHeisenbergCentralStabilizer :
    Kks.coadjointVelocityMap H3 centerValue (0,0,1) = 0 := by
  apply LinearMap.ext
  intro z
  change z.1*0 - 0*z.2.1 = 0
  simp
end Heisenberg

#print axioms rawNativeCoadjointLineDerivative
#print axioms rawHeisenbergActualKksSign
#print axioms rawHeisenbergActualKksSignReversed
#print axioms rawHeisenbergCentralStabilizer
end CannasHW17GeneratorRAW
