import CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative
import CannasHarness.Chapter28CornerNativeRadialData
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ContinuousAlternatingMap
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualMarkedPhaseCurvature
open CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative
open CannasHarness.Chapter28CornerNativeRadialData
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28RelativeCornerPhaseAngle
open CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative

variable {K : Type} [Fintype K]
local notation "V" => (K→ℝ)
local notation "A₁" => (V [⋀^Fin 1]→L[ℝ] ℝ)
local notation "A₂" => (V [⋀^Fin 2]→L[ℝ] ℝ)

/-- The actual flat marking, now with values in native degree-one forms. -/
def actualMarkedOneForm : V→L[ℝ]A₁ :=
  (ofSubsingletonLIE (𝕜:=ℝ) (E:=V) (F:=ℝ) (0:Fin 1)).toLinearIsometry.toContinuousLinearMap
    ∘L cornerCovector

theorem actualMarkedOneForm_apply (a : V) (u : Fin 1→V) :
    actualMarkedOneForm a u=cornerDot (u 0) a := by
  change cornerCovector a (u 0)=cornerDot (u 0) a
  rw [cornerCovector_apply,cornerDot_comm]

/-- The *signed* alternating correction from the same marked torus
shear tensor, not an abstract cohomology class. -/
def actualMarkedPhaseCurvature : (V→L[ℝ]V)→L[ℝ]A₂ :=
  (alternatizeUncurryFinCLM (n:=1) ℝ V ℝ) ∘L
    ((ContinuousLinearMap.compL ℝ V V A₁) actualMarkedOneForm)

theorem actualMarkedPhaseCurvature_apply (A : V→L[ℝ]V) (w : Fin 2→V) :
    actualMarkedPhaseCurvature A w=cornerDot (w 1) (A (w 0))-cornerDot (w 0) (A (w 1)) := by
  change alternatizeUncurryFin (actualMarkedOneForm ∘L A) w=_
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_two]
  simp only [ContinuousLinearMap.comp_apply,actualMarkedOneForm_apply,Fin.removeNth_zero]
  have e : (1:Fin 2)=Fin.last 1 := rfl
  rw [e,Fin.removeNth_last]
  norm_num [Fin.tail,Fin.init,Fin.succ,Fin.castSucc,Fin.last]
  change _ + -cornerDot (w 0) (A (w 1)) = _
  rw [sub_eq_add_neg]

theorem actualMarkedPhaseCurvature_zero_iff (A : V→L[ℝ]V) :
    actualMarkedPhaseCurvature A=0 ↔ ∀u v,cornerDot v (A u)=cornerDot u (A v) := by
  constructor
  · intro h u v
    have hh := congrArg (fun b : A₂↦b ![u,v]) h
    simpa [actualMarkedPhaseCurvature_apply,sub_eq_zero] using hh
  · intro h
    apply ContinuousAlternatingMap.ext
    intro w
    rw [actualMarkedPhaseCurvature_apply]
    change cornerDot (w 1) (A (w 0))-cornerDot (w 0) (A (w 1))=0
    exact sub_eq_zero.mpr (h _ _)

theorem actualMarkedOneForm_extDerivWithin (a : V→V) (D : Set V) (x : V)
    (hD : UniqueDiffWithinAt ℝ D x) (ha : DifferentiableWithinAt ℝ a D x) :
    extDerivWithin (fun y↦actualMarkedOneForm (a y)) D x =
      actualMarkedPhaseCurvature (fderivWithin ℝ a D x) := by
  unfold extDerivWithin
  have h : HasFDerivWithinAt (fun y↦actualMarkedOneForm (a y))
      (actualMarkedOneForm ∘L fderivWithin ℝ a D x) D x :=
    actualMarkedOneForm.hasFDerivAt.comp_hasFDerivWithinAt x ha.hasFDerivWithinAt
  rw [h.fderivWithin hD]
  rfl

/-- The actual marked vector-valued log differential is the collection
of scalar within-log derivatives in period-one units. -/
def actualMarkedPhaseLog (D : Set V) (a : V→K→Circle) (x : V) : V→L[ℝ]V :=
  ContinuousLinearMap.pi fun k↦actualNativePhaseLogWithin D (fun y↦a y k) x

theorem actualMarkedPhaseLog_apply (D : Set V) (a : V→K→Circle) (x v : V) (k : K) :
    actualMarkedPhaseLog D a x v k=actualNativePhaseLogWithin D (fun y↦a y k) x v :=
  rfl

theorem actualMarkedPhaseLog_within_smooth (D U : Set V) (hD : UniqueDiffOn ℝ D) (hU : IsOpen U)
    (a : V→K→Circle) (ha : ∀ k,ContDiffOn ℝ ∞ (fun y=>(a y k:ℂ)) (D∩U)) :
    ContDiffOn ℝ ∞ (actualMarkedPhaseLog D a) (D∩U) := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_pi.mpr
  intro k
  exact (actualNativePhaseLogWithin_smooth D U hD hU (fun y↦a y k) (ha k)).clm_apply contDiffOn_const

theorem actualMarkedPhaseLog_eq_add (D U : Set V) (hD : UniqueDiffOn ℝ D) (hU : IsOpen U)
    (a b c : V→K→Circle) (ha : ∀ k,ContDiffOn ℝ ∞ (fun y=>(a y k:ℂ)) (D∩U))
    (hb : ∀ k,ContDiffOn ℝ ∞ (fun y=>(b y k:ℂ)) (D∩U))
    (he : ∀ y∈D∩U,∀ k,c y k=a y k*b y k) (x : V) (hx : x∈D∩U) :
    actualMarkedPhaseLog D c x=actualMarkedPhaseLog D a x+actualMarkedPhaseLog D b x := by
  have hN : D∩U∈𝓝[D] x := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx.2))
  apply ContinuousLinearMap.ext
  intro v
  funext k
  change actualNativePhaseLogWithin D (fun y↦c y k) x v =
    (actualNativePhaseLogWithin D (fun y↦a y k) x+actualNativePhaseLogWithin D (fun y↦b y k) x) v
  have hA := ((ha k x hx).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin hN
  have hB := ((hb k x hx).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin hN
  rw [actualNativePhaseLogWithin_congr hx.1 (Filter.eventuallyEq_of_mem hN (fun y hy↦he y hy k)),
     actualNativePhaseLogWithin_mul D (fun y↦a y k) (fun y↦b y k) x (hD x hx.1) hA hB]

/-- Centered relative argument has exactly the intrinsic derivative
of the original phase at each point of a smaller relative domain. -/
theorem exists_actualMarkedPhaseLocalArgument (D U : Set V) (hD : UniqueDiffOn ℝ D)
    (hU : IsOpen U) (a : V→K→Circle) (ha : ∀ k,ContDiffOn ℝ ∞ (fun y=>(a y k:ℂ)) (D∩U))
    (c : V) (hc : c∈D∩U) :
    ∃ W : Set V,IsOpen W ∧ c∈W ∧ W⊆U ∧ ∃ τ : V→V,
      ContDiffOn ℝ ∞ τ (D∩W) ∧
      ∀ x∈D∩W,fderivWithin ℝ τ (D∩W) x=actualMarkedPhaseLog D a x := by
  let z := fun (x : V) (k : K)↦(a x k:ℂ)
  have hz : ContDiffOn ℝ ∞ z (D∩U) := contDiffOn_pi.mpr ha
  have hUnit (x : V) (_hx : x∈D∩U) (k : K) : ‖z x k‖=1 := by
    simp [z]
  obtain ⟨ε,hε,hPos⟩ :=
    cornerPhaseRatio_exists_repositive_relative_ball z (D∩U) c hz hc hUnit
  let W := U∩Metric.ball c ε
  let τ := cornerPeriodOneLift z c
  have hW : IsOpen W := hU.inter Metric.isOpen_ball
  have hSub : D∩W⊆D∩U := fun _ h↦⟨h.1,h.2.1⟩
  have hR (x : V) (hx : x∈D∩W) (k : K) : 0<(cornerPhaseRatio z c x k).re :=
    hPos x ⟨hx.2.2,hSub hx⟩ k
  refine ⟨W,hW,⟨hc.2,Metric.mem_ball_self hε⟩,inter_subset_left,τ,
    cornerPeriodOneLift_smoothOn z (D∩U) c hz (D∩W) hSub hR,?_⟩
  intro x hx
  apply HasFDerivWithinAt.fderivWithin _ ((hD.inter hW) x hx)
  apply hasFDerivWithinAt_pi.mpr
  intro k
  have hd := ((((ha k).mono hSub) x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
  rw [fderivWithin_inter (hW.mem_nhds hx.2)] at hd
  exact cornerPeriodOneLift_hasFDerivWithinAt z c x k (D∩W)
    (fderivWithin ℝ (fun y↦(a y k:ℂ)) D x) hd
    (Complex.mem_slitPlane_iff.mpr (Or.inl (hR x hx k)))
end CannasHarness.Chapter28ActualMarkedPhaseCurvature
