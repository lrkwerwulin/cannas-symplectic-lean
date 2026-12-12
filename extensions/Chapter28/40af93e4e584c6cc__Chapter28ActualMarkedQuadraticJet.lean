import CannasHarness.Chapter28ActualMarkedFreeMomentumShift
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedQuadraticJet
open CannasHarness.Chapter28ActualMarkedAnnihilatorCoordinates
open CannasHarness.Chapter28ActualMarkedFreeMomentumShift

variable {I J D W : Type} [Fintype J] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (R : Basis (I⊕J) ℝ D) (K : Submodule ℝ D) (hK : K=actualMarkedLeftPeriodSpan R)
  (P : D→L[ℝ] K) (A : K→W→L[ℝ]W) (B : W→L[ℝ]W→L[ℝ]ℝ) (x₀ : D→L[ℝ]ℝ)
-- Expose the already canonical operator norm to elaboration on
-- the continuous covector space and its subtype. No replacement norm.
local instance markedJetCovectorNormGroup : NormedAddCommGroup (D→L[ℝ]ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance markedJetCovectorNormSpace : NormedSpace ℝ (D→L[ℝ]ℝ) :=
  ContinuousLinearMap.toNormedSpace

local notation "Λ" => actualMarkedContinuousAnnihilator K
local notation "X" => (J→ℝ)
local notation "L" => actualMarkedAnnihilatorCoordinates R K hK
local notation "Lc" => (LinearMap.toContinuousLinearMap (𝕜:=ℝ) (E:=Λ) (F':=X) (L).toLinearEquiv.toLinearMap)
local notation "v" => (fun j : J↦R (Sum.inr j))
local notation "Q" => actualMarkedFreeQuadratic R K P A B x₀

/-- Actual derivative of the signed source-model quadratic moment
coefficient in the chosen free period directions. -/
def actualMarkedQuadraticJet (w : W) : W→L[ℝ]X :=
  ContinuousLinearMap.pi (fun j : J↦
    let C := B.comp (A (P (v j)))
    (1/2 : ℝ) • (C w+C.flip w))
local notation "dq" => actualMarkedQuadraticJet R K P A B

omit [Fintype J] [FiniteDimensional ℝ D] in
theorem actualMarkedQuadraticJet_eval (w u : W) (j : J) :
    dq w u j=(1/2 : ℝ)*(B (A (P (v j)) w) u+B (A (P (v j)) u) w) := rfl

omit [Fintype J] [FiniteDimensional ℝ D] in
theorem actualMarkedFreeQuadratic_hasFDerivAt (w : W) :
    HasFDerivAt Q (dq w) w := by
  apply hasFDerivAt_pi'.mpr
  intro j
  let C := B.comp (A (P (v j)))
  have hC : HasFDerivAt C C w := C.hasFDerivAt
  have hw := hC.clm_apply (hasFDerivAt_id w)
  rw [ContinuousLinearMap.comp_id] at hw
  have hF := (hasFDerivAt_const (x₀ (v j)) w).add (hw.const_mul (1/2 : ℝ))
  exact hF.congr_fderiv (by
    rw [zero_add]
    ext u
    rfl)

/-- The literal smooth phase-space shift has the full original
Fréchet jet, with the mixed derivative of the quadratic coefficient
kept rather than thrown away. -/
def actualMarkedMomentumShiftJet (w : W) : (Λ×W)→L[ℝ](X×W) :=
  (((Lc).comp (ContinuousLinearMap.fst ℝ Λ W))+
    (dq w).comp (ContinuousLinearMap.snd ℝ Λ W)).prod (ContinuousLinearMap.snd ℝ Λ W)

theorem actualMarkedFreeMomentumShift_hasFDerivAt (z : Λ×W) :
    HasFDerivAt (actualMarkedFreeMomentumShift R K hK P A B x₀)
      (actualMarkedMomentumShiftJet R K hK P A B z.2) z := by
  have h₁ : HasFDerivAt (fun x : Λ×W↦L x.1)
      ((Lc).comp (ContinuousLinearMap.fst ℝ Λ W)) z :=
    ((Lc).comp (ContinuousLinearMap.fst ℝ Λ W)).hasFDerivAt
  have h₂ : HasFDerivAt (fun x : Λ×W↦Q x.2)
      ((dq z.2).comp (ContinuousLinearMap.snd ℝ Λ W)) z :=
    (actualMarkedFreeQuadratic_hasFDerivAt R K P A B x₀ z.2).comp z
      (ContinuousLinearMap.snd ℝ Λ W).hasFDerivAt
  exact (h₁.add h₂).prodMk (ContinuousLinearMap.snd ℝ Λ W).hasFDerivAt

end CannasHarness.Chapter28ActualMarkedQuadraticJet
