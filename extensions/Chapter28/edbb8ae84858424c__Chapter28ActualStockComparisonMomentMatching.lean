import CannasHarness.Chapter28NativeChartDifferentialConstancy
import CannasHarness.Chapter28ActualStockPeriodActionJet
import CannasHarness.Chapter28RelativeCornerSymplecticShear
import CannasHarness.CodexAIGCChapter01Manifold
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter28ActualStockComparisonMomentMatching
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28NativeChartDifferentialConstancy
variable {K E F M N : Type} [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [MulAction (K→Circle) M] [MulAction (K→Circle) N]
local notation "A" => (K→Circle)
local notation "V" => (K→ℝ)
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴺ" => 𝓘(ℝ,F)
local notation "Iⱽ" => 𝓘(ℝ,V)
local notation "Iᴿ" => 𝓘(ℝ,ℝ)
local notation "Iᴬ" => 𝓘(ℝ,CircleProductModel K)
variable (φ : M→N) (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ φ)
  (hActM : letI := standardCircleProductChartedSpace K
    ContMDiff (𝓘(ℝ,CircleProductModel K).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (fun z : (K→Circle)×M↦z.1 • z.2))
  (hEqv : ∀ (a : K→Circle) (x : M),φ (a•x)=a•φ x)

include hφ hActM hEqv in
/-- Differentiate the actual signed, period-one marked action on
the same torus, not an unspecified infinitesimal intertwiner. -/
theorem actualStockComparisonGenerator_natural (x : M) (r : V) :
    (mfderiv Iᴹ Iᴺ φ x : E→L[ℝ]F) (actualStockPeriodGenerator (K:=K) (E:=E) x r)=
      actualStockPeriodGenerator (K:=K) (E:=F) (φ x) r := by
  let g : V→M := fun v↦actualStockPeriodAction (v,x)
  let h : V→N := fun v↦actualStockPeriodAction (v,φ x)
  have hg : ContMDiff Iⱽ Iᴹ ∞ g :=
    (actualStockPeriodAction_native_smooth hActM).comp
      (contMDiff_id.prodMk contMDiff_const)
  have hC := mfderiv_comp (0:V)
    (hφ.mdifferentiableAt (x:=g 0) (by simp)) (hg.mdifferentiableAt (x:=(0:V)) (by simp))
  change (mfderiv Iⱽ Iᴺ (φ ∘ g) 0 : V→L[ℝ]F) =
    (mfderiv Iᴹ Iᴺ φ (g 0) : E→L[ℝ]F).comp
      (mfderiv Iⱽ Iᴹ g 0 : V→L[ℝ]E) at hC
  have hg0 : g 0=x := actualStockPeriodAction_zero x
  have he : φ ∘ g=h := funext fun v↦hEqv (actualStockPeriodExp v) x
  have hC' := congrArg (fun U : V→L[ℝ]F↦U r) hC
  change (mfderiv Iⱽ Iᴺ (φ ∘ g) 0 : V→L[ℝ]F) r=
    (mfderiv Iᴹ Iᴺ φ (g 0) : E→L[ℝ]F) ((mfderiv Iⱽ Iᴹ g 0 : V→L[ℝ]E) r) at hC'
  rw [he,hg0] at hC'
  exact hC'.symm

omit φ hφ hActM hEqv in
theorem actualStockPairing_contDiff (r : V) :
    ContDiff ℝ ∞ (fun a : V↦cornerDot a r) := by
  unfold cornerDot
  exact ContDiff.sum (fun j _↦(contDiff_apply ℝ ℝ j).mul contDiff_const)

variable (Ω : Form E M 2) (Ψ : Form F N 2)
  (μ : M→(K→ℝ)) (ν : N→(K→ℝ))
  (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,K→ℝ) ∞ μ) (hν : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,K→ℝ) ∞ ν)
  (hPres : ∀ x,Form.pullback (E:=E) (F:=F) φ Ψ x=Ω x)
  (hHamM : ∀ (r : K→ℝ) (x : M) (w : E),
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z↦cornerDot (μ z) r) x w=
      Ω x ![actualStockPeriodGenerator (K:=K) (E:=E) x r,w])
  (hHamN : ∀ (r : K→ℝ) (y : N) (w : F),
    mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) (fun z↦cornerDot (ν z) r) y w=
      Ψ y ![actualStockPeriodGenerator (K:=K) (E:=F) y r,w])

include hφ hActM hEqv hν hPres hHamM hHamN in
/-- Native moment differential matching follows from the two full
Hamiltonian equations and pullback of the complete ambient tensor. -/
theorem actualStockComparisonMomentScalar_mfderiv (x : M) (r : V) :
    (mfderiv Iᴹ Iᴿ (fun z↦cornerDot (ν (φ z)) r) x : E→L[ℝ]ℝ)=
      mfderiv Iᴹ Iᴿ (fun z↦cornerDot (μ z) r) x := by
  let v : N→ℝ := fun z↦cornerDot (ν z) r
  let D : E→L[ℝ]F := mfderiv Iᴹ Iᴺ φ x
  let g : E := actualStockPeriodGenerator (K:=K) (E:=E) x r
  have hv : ContMDiff Iᴺ Iᴿ ∞ v := (actualStockPairing_contDiff (K:=K) r).contMDiff.comp hν
  have hC := mfderiv_comp x (hv.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))
  apply ContinuousLinearMap.ext
  intro w
  have hf := congrArg (fun B : E→L[ℝ]ℝ↦B w) hC
  change (mfderiv Iᴹ Iᴿ (v ∘ φ) x : E→L[ℝ]ℝ) w =
    (mfderiv Iᴺ Iᴿ v (φ x) : F→L[ℝ]ℝ) (D w) at hf
  have hNat : D g=actualStockPeriodGenerator (K:=K) (E:=F) (φ x) r :=
    actualStockComparisonGenerator_natural φ hφ hActM hEqv x r
  have h := congrArg (fun Q : E [⋀^Fin 2]→L[ℝ]ℝ↦Q ![g,w]) (hPres x)
  change Ψ (φ x) (D ∘ ![g,w])=Ω x ![g,w] at h
  have hVec : D ∘ ![g,w]=![D g,D w] := by
    funext i
    fin_cases i <;> rfl
  rw [hVec,hNat] at h
  change (mfderiv Iᴹ Iᴿ (v ∘ φ) x : E→L[ℝ]ℝ) w =
    (mfderiv Iᴹ Iᴿ (fun z↦cornerDot (μ z) r) x : E→L[ℝ]ℝ) w
  exact hf.trans ((hHamN r (φ x) (D w)).trans (h.trans (hHamM r x w).symm))

variable [IsManifold 𝓘(ℝ,E) 1 M] [PreconnectedSpace M]

include hφ hActM hEqv hμ hν hPres hHamM hHamN in
/-- The actual normalized marked moments fully agree under the
comparison. Only equality at one point of the true connected
carrier is required; no entire-moment matching added as a premise. -/
theorem actualStockComparisonMoment_eq_of_base
    (p : M) (hp : ν (φ p)=μ p) : ν ∘ φ=μ := by
  classical
  have hScalar (r : V) :
      (fun x↦cornerDot (ν (φ x)) r)=(fun x↦cornerDot (μ x) r) := by
    have h1 : ContMDiff Iᴹ Iᴿ ∞ (fun x↦cornerDot (ν (φ x)) r) :=
      (actualStockPairing_contDiff (K:=K) r).contMDiff.comp (hν.comp hφ)
    have h2 : ContMDiff Iᴹ Iᴿ ∞ (fun x↦cornerDot (μ x) r) :=
      (actualStockPairing_contDiff (K:=K) r).contMDiff.comp hμ
    exact actualNative_eq_of_mfderiv_eq_at_base _ _ (h1.of_le (by simp)) (h2.of_le (by simp))
      (fun x↦actualStockComparisonMomentScalar_mfderiv φ hφ hActM hEqv Ω Ψ μ ν hν hPres hHamM hHamN x r)
      p (congrArg (fun u : V↦cornerDot u r) hp)
  funext x i
  have hi := congrFun (hScalar (Pi.single i (1:ℝ))) x
  simpa [Function.comp_def,cornerDot,Pi.single_apply,mul_ite] using hi

end CannasHarness.Chapter28ActualStockComparisonMomentMatching
