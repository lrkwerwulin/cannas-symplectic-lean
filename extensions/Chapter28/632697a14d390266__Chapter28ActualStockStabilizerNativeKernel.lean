import CannasHarness.Chapter28NativeOrbitCurveJetInjective
import CannasHarness.Chapter28ActualStockPeriodExponentialJet
import CannasHarness.Chapter27ActualCirclePeriodizationSubgroup
import CannasHarness.CodexAIGCSelectedStatements

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28NativeOrbitCurveJetInjective
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type}
local notation "T" => (I→Circle)
local notation "V" => (I→ℝ)
local notation "B" => CircleProductModel I

/-- The literal period-one line with its signed real stock velocity. -/
def actualOriginalStockCircleLine (v : V) (t : ℝ) : T :=
  actualStockPeriodExp (t•v)

theorem actualOriginalStockCircleLine_periodization (v : V) (t : ℝ) :
    actualOriginalStockCircleLine v t=actualTorusPeriodization (t•v) := rfl

theorem actualOriginalStockCircleLine_zero (v : V) :
    actualOriginalStockCircleLine v 0=1 := by
  rw [actualOriginalStockCircleLine,zero_smul,actualStockPeriodExp_zero]

theorem actualOriginalStockCircleLine_add (v : V) (t s : ℝ) :
    actualOriginalStockCircleLine v (t+s)=
      actualOriginalStockCircleLine v t*actualOriginalStockCircleLine v s := by
  simp only [actualOriginalStockCircleLine,add_smul,actualStockPeriodExp_add]

variable [Fintype I]
local instance stockCharts : ChartedSpace B T := standardCircleProductChartedSpace I
local notation "Iᵀ" => 𝓘(ℝ,B)
local notation "Iⱽ" => 𝓘(ℝ,V)
local notation "Iᴿ" => 𝓘(ℝ,ℝ)

theorem actualOriginalStockCircleLine_smooth (v : V) :
    ContMDiff Iᴿ Iᵀ ∞ (actualOriginalStockCircleLine v) :=
  actualStockPeriodExp_native_smooth.comp (contDiff_id.smul contDiff_const).contMDiff

/-- Actual initial velocity in the native product atlas, not a
postulated real Lie algebra identification. -/
theorem actualOriginalStockCircleLine_hasJet (v : V) :
    HasMFDerivAt Iᴿ Iᵀ (actualOriginalStockCircleLine v) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet v)) := by
  let a : ℝ→V := fun t↦t•v
  have ha : HasMFDerivAt Iᴿ Iⱽ a 0 (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const v).hasFDerivAt).hasMFDerivAt
  have he : HasMFDerivAt Iⱽ Iᵀ (actualStockPeriodExp (K:=I)) (a 0)
      (actualStockPeriodExponentialJet (K:=I)) := by
    have h₀ : a 0=0 := zero_smul _ _
    rw [h₀]
    exact ((actualStockPeriodExp_native_smooth (K:=I)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hC := he.comp (0:ℝ) ha
  have heq : (actualStockPeriodExponentialJet (K:=I)).comp (ContinuousLinearMap.toSpanSingleton ℝ v)=
      ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet v) := by
    apply ContinuousLinearMap.ext
    intro t
    exact map_smul (actualStockPeriodExponentialJet (K:=I)) t v
  exact heq ▸ hC

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iᴹ" => 𝓘(ℝ,E)
variable (ψ : SmoothAction (CircleProductModel I) (I→Circle) E M) (p : M)

/-- The original native derivative at the group identity, not
the derivative of a fitted subgroup or a model action. -/
def actualOriginalStockOrbitJet : B→L[ℝ]E :=
  mfderiv Iᵀ Iᴹ (fun g : T↦ψ.action g p) (1:T)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The original native orbit kernel is EXACTLY the real full-line
space of the original full stabilizer's stock period lift. No
connectedness/smooth structure on the stabilizer, symplectic
hypotheses, effective action, or dimension condition are used. -/
theorem actualOriginalStockCircleLine_fixes_iff (v : V) :
    (∀ t : ℝ,ψ.action (actualOriginalStockCircleLine v t) p=p) ↔
      actualOriginalStockOrbitJet ψ p (actualStockPeriodExponentialJet v)=0 := by
  let g := actualOriginalStockCircleLine v
  let o : T→M := fun h↦ψ.action h p
  have ho : ContMDiff Iᵀ Iᴹ ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have h0 : g 0=1 := actualOriginalStockCircleLine_zero v
  have hg := actualOriginalStockCircleLine_hasJet v
  constructor
  · intro h
    have hoD := (ho.mdifferentiableAt (x:=g 0) (by simp)).hasMFDerivAt
    have hj := (hoD.comp (0:ℝ) hg).mfderiv
    change (mfderiv Iᴿ Iᴹ (o ∘ g) 0 : ℝ→L[ℝ]E)=
      (mfderiv Iᵀ Iᴹ o (g 0) : B→L[ℝ]E).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet v)) at hj
    rw [h0] at hj
    have hE : o ∘ g=fun _ : ℝ↦p := funext h
    rw [hE,mfderiv_const] at hj
    have h1 := congrArg (fun A : ℝ→L[ℝ]E↦A 1) hj.symm
    change actualOriginalStockOrbitJet ψ p ((1:ℝ)•actualStockPeriodExponentialJet v)=0 at h1
    rwa [one_smul] at h1
  · intro hz
    letI : MulAction T M := {smul := ψ.action, one_smul := ψ.one, mul_smul := ψ.mul}
    have hAct : ContMDiff (Iᵀ.prod Iᴹ) Iᴹ ∞ (fun q : T×M↦q.1•q.2) := ψ.smooth
    exact actualNativeOrbitCurve_constant_of_zero_velocity p hAct g
      (actualOriginalStockCircleLine_smooth v) h0 (actualOriginalStockCircleLine_add v)
      (actualStockPeriodExponentialJet v) hg hz

theorem actualOriginalStockStabilizer_fullLine_eq_comap_ker :
    fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))=
      (actualOriginalStockOrbitJet ψ p).ker.comap (actualStockPeriodExponentialJet (K:=I)).toLinearMap := by
  ext v
  rw [mem_fullRealLineSpace]
  change (∀ t : ℝ,ψ.action (actualTorusPeriodization (t•v)) p=p) ↔
    actualOriginalStockOrbitJet ψ p (actualStockPeriodExponentialJet v)=0
  simp only [←actualOriginalStockCircleLine_periodization]
  exact actualOriginalStockCircleLine_fixes_iff ψ p v

/-- Exact real-linear comparison between the genuine full-line space
and the actual kernel of the original native orbit derivative. -/
def actualOriginalStockStabilizerKernelEquiv :
    fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))≃ₗ[ℝ](actualOriginalStockOrbitJet ψ p).ker := by
  let P := fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))
  let Q := (actualOriginalStockOrbitJet ψ p).ker
  have hP : P=Q.comap (actualStockPeriodExponentialJet (K:=I)).toLinearMap :=
    actualOriginalStockStabilizer_fullLine_eq_comap_ker ψ p
  let f : P→ₗ[ℝ]Q :=
    ((actualStockPeriodExponentialJet (K:=I)).toLinearMap.comp P.subtype).codRestrict Q
      (fun x↦by
        have h : x.val∈Q.comap (actualStockPeriodExponentialJet (K:=I)).toLinearMap := by
          rw [←hP]
          exact x.property
        exact h)
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext ((actualStockPeriodExponentialJet_bijective (K:=I)).1
      (congrArg Subtype.val h))
  · intro y
    obtain ⟨x,hx⟩ := (actualStockPeriodExponentialJet_bijective (K:=I)).2 y.val
    have hqx : actualStockPeriodExponentialJet (K:=I) x∈Q := hx.symm ▸ y.property
    have hp : x∈P := by
      rw [hP]
      exact hqx
    exact ⟨⟨x,hp⟩,Subtype.ext hx⟩

theorem actualOriginalStockStabilizerKernelEquiv_val
    (x : fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))) :
    (actualOriginalStockStabilizerKernelEquiv ψ p x).val=actualStockPeriodExponentialJet x.val := rfl

end CannasHarness.Chapter28ActualStockStabilizerNativeKernel
