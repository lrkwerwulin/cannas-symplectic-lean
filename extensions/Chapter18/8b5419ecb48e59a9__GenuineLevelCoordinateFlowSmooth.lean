import CannasHarness.CannasSix.Ch18.ChosenFlowAmbientJointSmooth
import CannasHarness.CannasSix.Ch18.ImmersedLevelSmoothReflection
import CannasHarness.CannasSix.Ch18.JointOrbitC1FromCoordinateFlows
import CannasHarness.CannasSix.Ch18.HamiltonianLevelCanonicalCylinder
import CannasHarness.CannasSix.Ch18.ArnoldLiouvilleLagrangianLevel

/-! Cannas Lemma 18.11: the C¹ input of the verified component
conclusion really follows from actual complete coordinate flows
on the whole level. Reflection through the actual immersion
upgrades into the exact regular-level atlas. What remains is
global commutation of these true time maps; no geometry or C¹
hypothesis is added to that remaining obligation. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000

noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch18RegularCoordinateFlow

open Ch18RegularIntegralLevel Ch18ChosenFlowAmbient Ch18ImmersedLevel

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] {n : ℕ}

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Vn" => IntegralCoordinates n
local notation "IV" => 𝓘(ℝ,Vn)

/-- For the actual immersed regular level, the chosen time maps
are jointly C∞ at real time zero and every initial level point. -/
theorem genuineCoordinateFlow_contMDiffAt_zero
    (sys : HamiltonianSystem E M) (f : Fin n → M → ℝ) (c : Vn)
    (hc : CompleteCoordinateFamily sys f c) (hi : IsIntegrableFamily sys f)
    [ChartedSpace Vn (integralLevel f c)]
    [IsManifold 𝓘(ℝ,Vn) ∞ (integralLevel f c)]
    (hImm : CannasHarness.Smooth.IsImmersion (E := E) (F := Vn)
      (Subtype.val : integralLevel f c → M))
    (i : Fin n) (q : integralLevel f c) :
    ContMDiffAt (ModelWithCorners.prod IR IV) IV ∞
      (fun z : ℝ × integralLevel f c => completeCoordinateFlow sys f c hc hi i z.1 z.2)
      (0,q) := by
  let Y : SmoothVectorField E M := ⟨hamiltonianVector sys.symplectic (f i),
    Ch18IntegralMotion.canonicalHamiltonian_smooth sys.symplectic (f i) (hi.2.2.1 i)⟩
  let Φ : ℝ → integralLevel f c → M := fun t p =>
    (completeCoordinateFlow sys f c hc hi i t p).val
  have hG := chosenCompleteFlow_contMDiffAt_zero Y
    (Subtype.val : integralLevel f c → M) hImm.1 Φ
    (fun p => congrArg Subtype.val (completeCoordinateFlow_zero sys f c hc hi i p))
    (fun p => completeCoordinateFlow_integral sys f c hc hi i p) q
  letI : ChartedSpace (ℝ × Vn) (ℝ × integralLevel f c) :=
    (show ChartedSpace (ModelProd ℝ Vn) (ℝ × integralLevel f c) from inferInstance)
  let g : ℝ × integralLevel f c → integralLevel f c := fun z =>
    completeCoordinateFlow sys f c hc hi i z.1 z.2
  have hG' : ContMDiffAt 𝓘(ℝ,ℝ × Vn) IE ∞
      ((Subtype.val : integralLevel f c → M) ∘ g) (0,q) := by
    rw [modelWithCornersSelf_prod]
    exact hG
  have h := contMDiffAt_subtype_of_ambient_immersion (F := ℝ × Vn) g (0,q)
    hImm.1.contMDiffAt (hImm.2 _) hG'
  rw [← modelWithCornersSelf_prod]
  exact h

/-- Exact original cylinder conclusion with only one remaining
analytic input, pairwise commutation of the actual chosen complete
time maps. The actual native level atlas is constructed by the
regular-value theorem, and its joint C¹ regularity is proved. -/
theorem nativeRegularComponent_hasLinearFlowCoordinates_of_commutation
    (sys : HamiltonianSystem E M) (f : Fin n → M → ℝ) (c : Vn)
    (hc : CompleteCoordinateFamily sys f c) (hi : IsIntegrableFamily sys f)
    (hr : IsRegularIntegralValue (E := E) f c)
    (hcomm : ActualCoordinateFlowsCommute sys f c hc hi)
    (p : integralLevel f c) :
    HasLinearFlowCoordinates sys.symplectic f (connectedComponentIn (integralLevel f c) p.val) := by
  obtain ⟨a,b,L,hL,_⟩ := arnoldLiouville_regularLevel_lagrangian sys f c hi hr
  letI := a
  letI := b
  have hImm : CannasHarness.Smooth.IsImmersion (E := E) (F := Vn)
      (Subtype.val : integralLevel f c → M) :=
    hL ▸ L.closedEmbedding.1
  have hC₁ : ActualCoordinateFlowsC1AtZero sys f c hc hi :=
    fun i q => (genuineCoordinateFlow_contMDiffAt_zero sys f c hc hi hImm i q).of_le (by simp)
  have hJoint := actualJointOrbitC1AtZero_of_coordinateC1 sys f c hc hi hcomm hC₁
  exact nativeHamiltonianComponent_hasLinearFlowCoordinates sys f c hc hi hcomm hr
    hImm.1 hJoint p

end CannasHarness.Smooth.Ch18RegularCoordinateFlow
