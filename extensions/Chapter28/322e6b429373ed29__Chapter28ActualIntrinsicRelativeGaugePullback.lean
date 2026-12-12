import CannasHarness.Chapter28ActualIntrinsicRelativeGaugeJet
import CannasHarness.Chapter28ActualRelativeClosedPhaseDefect
import CannasHarness.Chapter28ActualConvexRadialTwoFormData
import CannasHarness.CodexAIGCChapter01Manifold
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ContinuousAlternatingMap
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualIntrinsicRelativeGaugePullback
open CannasHarness.Chapter28ActualIntrinsicRelativeGaugeJet
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualMarkedPhaseCurvature
open CannasHarness.Chapter28ActualRelativeClosedPhaseDefect
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28CornerNativeRadialData
open CannasHarness.Chapter29StandardCircleProductManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "B₂" => (E [⋀^Fin 2]→L[ℝ] ℝ)

theorem actualNativeTwoForm_add_first (B : B₂) (u u' v : E) :
    B ![u+u',v]=B ![u,v]+B ![u',v] := by
  have h := congrArg (fun C : (E [⋀^Fin 1]→L[ℝ] ℝ)↦C ![v]) (map_add B.curryLeft u u')
  exact h

theorem actualNativeTwoForm_add_second (B : B₂) (u v v' : E) :
    B ![u,v+v']=B ![u,v]+B ![u,v'] := by
  have h1 := actualRadialTwoForm_swap B u (v+v')
  have h2 := actualRadialTwoForm_swap B u v
  have h3 := actualRadialTwoForm_swap B u v'
  rw [actualNativeTwoForm_add_first] at h1
  linarith

theorem actualNativeForm_pullback_apply_pair
    {F M N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    (f : M→N) (Ω : CannasHarness.Smooth.Form F N 2) (x : M) (u v : E) :
    CannasHarness.Smooth.Form.pullback f Ω x ![u,v] =
      Ω (f x) ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x v] := by
  unfold CannasHarness.Smooth.Form.pullback
  change Ω (f x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x ∘ ![u,v]) = _
  congr 1
  funext j
  fin_cases j <;> rfl

variable {K M : Type} [Fintype K] [TopologicalSpace M] [ChartedSpace E M]
  [MulAction (K→Circle) M]
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᵀ" => 𝓘(ℝ,CircleProductModel K)

omit [MulAction (K→Circle) M] in
theorem actualMarkedMomentDerivative_component (μ : M→V) (hμ : ContMDiff Iᴹ 𝓘(ℝ,V) ∞ μ)
    (r : V) (p : M) (u : E) :
    mfderiv Iᴹ 𝓘(ℝ,ℝ) (fun x↦cornerDot (μ x) r) p u=
      cornerDot (mfderiv Iᴹ 𝓘(ℝ,V) μ p u) r := by
  have he : (fun z : V↦cornerDot z r)=cornerCovector r :=
    funext fun z↦((cornerCovector_apply r z).trans (cornerDot_comm r z)).symm
  have hL : HasMFDerivAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) (fun z↦cornerDot z r) (μ p) (cornerCovector r) := by
    rw [he]
    exact (cornerCovector r).hasFDerivAt.hasMFDerivAt
  have hd := hL.comp p ((hμ p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hd' : HasMFDerivAt Iᴹ 𝓘(ℝ,ℝ) (fun x↦cornerDot (μ x) r) p
      ((cornerCovector r) ∘L mfderiv Iᴹ 𝓘(ℝ,V) μ p) := hd
  rw [hd'.mfderiv]
  exact (cornerCovector_apply r (mfderiv Iᴹ 𝓘(ℝ,V) μ p u)).trans (cornerDot_comm _ _)

/-- Intrinsic signed gauge identity for the ACTUAL native
Hamiltonian torus action and its original moment. No prescribed
Darboux/polar/orbit chart or smooth wall extension is used. -/
theorem actualIntrinsicRelativeGauge_pullback_eq_defect
    (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (Iᵀ.prod Iᴹ) Iᴹ ∞ (fun p : T×M↦p.1•p.2))
    (Ω : CannasHarness.Smooth.Form E M 2)
    (hPres : ∀ t : T,∀ x : M,CannasHarness.Smooth.Form.pullback (fun y : M↦t•y) Ω x=Ω x)
    (μ : M→V) (hμ : ContMDiff Iᴹ 𝓘(ℝ,V) ∞ μ) (hInv : ∀t : T,∀x,μ (t•x)=μ x)
    (hHam : ∀(r : V) (x : M) (w : E),mfderiv Iᴹ 𝓘(ℝ,ℝ) (fun y↦cornerDot (μ y) r) x w=
      Ω x ![actualStockPeriodGenerator (K:=K) (E:=E) x r,w])
    (D U : Set V) (hU : IsOpen U) (hMD : ∀p,μ p∈D)
    (a : V→T) (ha : ∀ k,ContDiffOn ℝ ∞ (fun x=>(a x k:ℂ)) (D∩U))
    (p : M) (hp : μ p∈U) (u v : E) :
    CannasHarness.Smooth.Form.pullback (actualNativeRelativeGauge μ a) Ω p ![u,v] =
      Ω p ![u,v] + actualRelativePhaseDefect D a (μ p)
        ![mfderiv Iᴹ 𝓘(ℝ,V) μ p u,mfderiv Iᴹ 𝓘(ℝ,V) μ p v] := by
  let dμ : E→L[ℝ]V := mfderiv Iᴹ 𝓘(ℝ,V) μ p
  let A := actualMarkedPhaseLog D a (μ p)
  let g := actualStockPeriodGenerator (K:=K) (E:=E) p
  let a0 := a (μ p)
  let C := fun y : M↦a0•y
  let dC : E→L[ℝ]E := mfderiv Iᴹ Iᴹ C p
  have hDg (w : E) :
      mfderiv Iᴹ Iᴹ (actualNativeRelativeGauge μ a) p w=dC (g (A (dμ w))+w) :=
    actualNativeRelativeGauge_mfderiv hAct μ hμ D U hU hMD a ha p hp w
  have hAt (r w : E) : Ω (C p) ![dC r,dC w]=Ω p ![r,w] := by
    have hz := congrArg (fun B : B₂↦B ![r,w]) (hPres a0 p)
    exact (actualNativeForm_pullback_apply_pair (E:=E) (F:=E) C Ω p r w).symm.trans hz
  have hEval (r : V) (w : E) : Ω p ![g r,w]=cornerDot (dμ w) r :=
    (hHam r p w).symm.trans (actualMarkedMomentDerivative_component μ hμ r p w)
  have hIso (r s : V) : Ω p ![g r,g s]=0 := by
    have hZero : dμ (g s)=0 := actualStockPeriodGenerator_momentDerivative_zero hAct μ hμ hInv p s
    rw [hEval,hZero]
    simp [cornerDot]
  rw [actualNativeForm_pullback_apply_pair (E:=E) (F:=E)]
  change Ω (C p) ![mfderiv Iᴹ Iᴹ (actualNativeRelativeGauge μ a) p u,
    mfderiv Iᴹ Iᴹ (actualNativeRelativeGauge μ a) p v]=_
  rw [hDg,hDg,hAt]
  let B : B₂ := Ω p
  have hEB (r : V) (w : E) : B ![g r,w]=cornerDot (dμ w) r := hEval r w
  have hIB (r s : V) : B ![g r,g s]=0 := hIso r s
  change B ![g (A (dμ u))+u,g (A (dμ v))+v] =
    B ![u,v]+actualRelativePhaseDefect D a (μ p) ![dμ u,dμ v]
  rw [actualNativeTwoForm_add_first B,actualNativeTwoForm_add_second B,
    actualNativeTwoForm_add_second B,hIB,hEB,
    actualRadialTwoForm_swap B (g (A (dμ v))) u,hEB]
  rw [actualRelativePhaseDefect,actualMarkedPhaseCurvature_apply]
  change 0+cornerDot (dμ v) (A (dμ u)) + (-cornerDot (dμ u) (A (dμ v))+B ![u,v]) =
    B ![u,v]+(cornerDot (dμ v) (A (dμ u))-cornerDot (dμ u) (A (dμ v)))
  ring

end CannasHarness.Chapter28ActualIntrinsicRelativeGaugePullback
