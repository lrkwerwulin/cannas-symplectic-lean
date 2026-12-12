import CannasHarness.Chapter28ActualStockAxisGeometry
import CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
import CannasHarness.Chapter28ActualBookPolarDerivative

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter28ActualStockSingleAxisJet
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookPolarDerivative
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Chapter28ActualStockAxisGeometry

section Phase
variable {K:Type} [DecidableEq K]

/-- The true period-one phase in exactly one complex coordinate. -/
def actualStockSingleAxisPhase (i:K) (t:ℝ) (j:K) : Circle :=
  if j=i then Circle.exp (2*Real.pi*t) else 1

@[simp] theorem actualStockSingleAxisPhase_zero (i:K) :
    actualStockSingleAxisPhase i 0=1 := by
  funext j
  by_cases h:j=i <;> simp [actualStockSingleAxisPhase,h]

variable [Fintype K] {N:Type} [Fintype N]

/-- The actual original stock phase matrix sends the selected one-axis
period-one clock to its **signed** integral column; no weight-jet
calibration is assumed. -/
theorem actualStockSingleAxisPhase_integerColumn (B:N→K→ℤ) (i:K) (t:ℝ) :
    integerTorusHom B (actualStockSingleAxisPhase i t)=
      actualTorusPeriodization (t•realIntegerLatticePoint (fun n↦B n i)) := by
  classical
  funext n
  change (∏ j:K,(actualStockSingleAxisPhase i t j)^(B n j)) =
    Circle.exp (2*Real.pi*(t*(B n i:ℝ)))
  rw [Finset.prod_eq_single i]
  · have hii : actualStockSingleAxisPhase i t i=Circle.exp (2*Real.pi*t) := by simp [actualStockSingleAxisPhase]
    rw [hii,←Circle.exp_intCast_mul]
    congr 1
    ring
  · intro j _hj hji
    simp [actualStockSingleAxisPhase,hji]
  · simp
end Phase

section RealJet
variable {K Y:Type} [Fintype K] [DecidableEq K] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "W" => (K→ℂ)
local notation "V" => (Y×W)
local notation "T" => actualStockTransverseRotation Y
local notation "eₐ" => actualStockMomentAxisInclude (Y:=Y)
local notation "dₐ" => actualStockMomentAxisProject (Y:=Y)

/-- The real derivative of the literal single-axis rotation through any
point, in the actual mixed stock carrier. The coefficient is exactly
2π, with the unaltered free and other complex coordinates. -/
theorem actualStockSingleAxis_hasFDerivAt (i:K) (x:V) :
    HasFDerivAt (fun t:ℝ↦T (actualStockSingleAxisPhase i t) x)
      (ContinuousLinearMap.toSpanSingleton ℝ ((2*Real.pi)•eₐ i (Complex.I*dₐ i x))) 0 := by
  let w : W := Pi.single i ((2*Real.pi)•(Complex.I*x.2 i))
  let Wjet : ℝ→L[ℝ]W := ContinuousLinearMap.toSpanSingleton ℝ w
  have hA : HasFDerivAt (fun t:ℝ↦(T (actualStockSingleAxisPhase i t) x).2) Wjet 0 := by
    apply hasFDerivAt_pi''
    intro j
    by_cases h:j=i
    · subst j
      have h0 : bookPolarAngularFactor 0=1 := by simp [bookPolarAngularFactor]
      have h := ((bookPolarAngularFactor_hasDerivAt (0:ℝ)).mul_const (x.2 i)).hasFDerivAt
      have hG : (fun t:ℝ↦(T (actualStockSingleAxisPhase i t) x).2 i)=
          fun t:ℝ↦bookPolarAngularFactor t*x.2 i := by
        funext t
        rw [actualStockTransverseRotation_axis,actualStockSingleAxisPhase,if_pos rfl]
        rfl
      rw [hG]
      rw [h0,mul_one] at h
      apply h.congr_fderiv
      apply ContinuousLinearMap.ext
      intro t
      change t•((((2*Real.pi:ℝ):ℂ)*Complex.I)*x.2 i)=t•w i
      rw [show w i=(2*Real.pi)•(Complex.I*x.2 i) by simp [w]]
      simp only [Complex.real_smul,mul_assoc]
    · have hG : (fun t:ℝ↦(T (actualStockSingleAxisPhase i t) x).2 j)=fun _ : ℝ↦x.2 j := by
        funext t
        simp [actualStockSingleAxisPhase,h]
      rw [hG]
      apply (hasFDerivAt_const (x.2 j) (0:ℝ)).congr_fderiv
      apply ContinuousLinearMap.ext
      intro t
      change 0=t•w j
      simp [w,Pi.single_eq_of_ne h]
  have hF := (hasFDerivAt_const x.1 (0:ℝ)).prodMk hA
  apply hF.congr_fderiv
  apply ContinuousLinearMap.ext
  intro t
  apply Prod.ext
  · change (0:Y)=(t•((2*Real.pi)•eₐ i (Complex.I*dₐ i x))).1
    simp
  · funext j
    change t•w j=(t•((2*Real.pi)•eₐ i (Complex.I*dₐ i x))).2 j
    by_cases h:j=i
    · subst j
      simp [w]
    · simp [w,Pi.single_eq_of_ne h]
end RealJet

section Native
variable {N K Y E M:Type} [Fintype N] [Fintype K] [DecidableEq K]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "V" => (Y×(K→ℂ))
local notation "G" => (N→Circle)
local notation "D" => CircleProductModel N
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "I𝒱" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iɢ" => 𝓘(ℝ,D)
local notation "R" => actualStockTransverseRotation Y
local notation "eₐ" => actualStockMomentAxisInclude (Y:=Y)
local notation "dₐ" => actualStockMomentAxisProject (Y:=Y)
local instance nativeStockPhaseAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

/-- In any genuinely equivariant native transverse map the actual original
fundamental vector of the literal signed integer column is the transported
2π rotation. This does not assume a suitable original generator jet,
quadratic moment or symplectic pullback. -/
theorem actualStockOriginalSingleAxisGenerator
    (ψ:SmoothAction D G E M) (B:N→K→ℤ) (f:V→M) (U:Set V) (hU:IsOpen U)
    (hf:ContMDiffOn I𝒱 Iₘ ∞ f U)
    (hEq:∀c:K→Circle,∀x∈U,f (R c x)=ψ.action (integerTorusHom B c) (f x))
    (i:K) (x:V) (hx:x∈U) :
    (mfderiv I𝒱 Iₘ f x : V→L[ℝ]E) ((2*Real.pi)•eₐ i (Complex.I*dₐ i x))=
      ψ.fundamental (actualStockPeriodExponentialJet (realIntegerLatticePoint (fun n↦B n i))) (f x) := by
  let a : N→ℝ := realIntegerLatticePoint (fun n↦B n i)
  let ξ : D := actualStockPeriodExponentialJet a
  let γ : ℝ→G := fun t↦actualTorusPeriodization (t•a)
  let v : V := (2*Real.pi)•eₐ i (Complex.I*dₐ i x)
  let β : ℝ→V := fun t↦R (actualStockSingleAxisPhase i t) x
  let o : G→M := fun g↦ψ.action g (f x)
  let H : V→L[ℝ]E := mfderiv I𝒱 Iₘ f x
  let J : D→L[ℝ]E := mfderiv Iɢ Iₘ o 1
  have hβ : β 0=x := by
    change R (actualStockSingleAxisPhase i 0) x=x
    rw [actualStockSingleAxisPhase_zero]
    apply Prod.ext
    · rfl
    · funext j
      simp
  have hγ : γ 0=1 := by
    change actualStockPeriodExp ((0:ℝ)•a)=1
    rw [zero_smul,actualStockPeriodExp_zero]
  have hfD : HasMFDerivAt I𝒱 Iₘ f (β 0) H :=
    hβ.symm ▸ ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
  have ho : ContMDiff Iɢ Iₘ ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hoD : HasMFDerivAt Iɢ Iₘ o (γ 0) J := hγ.symm ▸ (ho.mdifferentiableAt (by simp)).hasMFDerivAt
  have hL := hfD.comp (0:ℝ) (actualStockSingleAxis_hasFDerivAt i x).hasMFDerivAt
  have hR := hoD.comp (0:ℝ) (actualStockPeriodLine_hasMFDerivAt a)
  have hId : (f∘β)=o∘γ := by
    funext t
    exact (hEq (actualStockSingleAxisPhase i t) x hx).trans
      (congrArg o (actualStockSingleAxisPhase_integerColumn B i t))
  have dh : H.comp (ContinuousLinearMap.toSpanSingleton ℝ v)=
      J.comp (ContinuousLinearMap.toSpanSingleton ℝ ξ) := by
    change HasMFDerivAt Iᵣ Iₘ (f∘β) 0 (H.comp (ContinuousLinearMap.toSpanSingleton ℝ v)) at hL
    rw [hId] at hL
    exact hL.mfderiv.symm.trans hR.mfderiv
  have h := congrArg (fun F:ℝ→L[ℝ]E↦F 1) dh
  change H ((1:ℝ)•v)=J ((1:ℝ)•ξ) at h
  change H v=J ξ
  simpa only [one_smul] using h
end Native

#print axioms actualStockSingleAxisPhase_integerColumn
#print axioms actualStockSingleAxis_hasFDerivAt
#print axioms actualStockOriginalSingleAxisGenerator
end CannasHarness.Chapter28ActualStockSingleAxisJet
