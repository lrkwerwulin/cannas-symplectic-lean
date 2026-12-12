import CannasHarness.Chapter28ActualIntrinsicRelativeGaugePullback
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 23000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ContinuousAlternatingMap
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualRelativeGaugeSymplecticCriterion
open CannasHarness.Chapter28ActualIntrinsicRelativeGaugePullback
open CannasHarness.Chapter28ActualIntrinsicRelativeGaugeJet
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualMarkedPhaseCurvature
open CannasHarness.Chapter28ActualRelativeClosedPhaseDefect
open CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative
open CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Smooth

variable {K : Type} [Fintype K]
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)
local notation "Iᵀ" => 𝓘(ℝ,CircleProductModel K)
local notation "A₂" => (V [⋀^Fin 2]→L[ℝ] ℝ)

theorem actualRelativePhaseInv_smooth (D : Set V) (a : V→T)
    (ha : ∀ k,ContDiffOn ℝ ∞ (fun x=>(a x k:ℂ)) D) (k : K) :
    ContDiffOn ℝ ∞ (fun x=>((a x k)⁻¹:Circle).val) D := by
  refine (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (ha k)).congr ?_
  intro x _hx
  change ((a x k)⁻¹:Circle).val=star (a x k:ℂ)
  exact (Circle.coe_inv (a x k)).trans (Circle.coe_inv_eq_conj (a x k))

theorem actualMarkedPhaseLog_unit (D : Set V) (x : V) :
    actualMarkedPhaseLog D (fun _↦(1:T)) x=0 := by
  apply ContinuousLinearMap.ext
  intro v
  funext k
  rw [actualMarkedPhaseLog_apply,actualNativePhaseLogWithin,actualPeriodOneAngleDifferential_apply]
  simp

theorem actualRelativePhaseInv_defect (D U : Set V) (hD : UniqueDiffOn ℝ D) (hU : IsOpen U)
    (a : V→T) (ha : ∀ k,ContDiffOn ℝ ∞ (fun x=>(a x k:ℂ)) (D∩U)) (x : V) (hx : x∈D∩U) :
    actualRelativePhaseDefect D (fun y↦(a y)⁻¹) x= -actualRelativePhaseDefect D a x := by
  have h := actualMarkedPhaseLog_eq_add D U hD hU (fun y↦(a y)⁻¹) a (fun _↦1)
    (actualRelativePhaseInv_smooth (D∩U) a ha) ha (fun y _hy k↦(inv_mul_cancel (a y k)).symm) x hx
  rw [actualMarkedPhaseLog_unit] at h
  have hNeg := eq_neg_of_add_eq_zero_left h.symm
  unfold actualRelativePhaseDefect
  rw [hNeg,map_neg]

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [MulAction (K→Circle) M]
local notation "Iᴹ" => 𝓘(ℝ,E)

/-- The same native gauge (or its genuine inverse phase) preserves the
original tensor wherever its signed marked defect vanishes. -/
theorem actualIntrinsicRelativeGauge_pullback_eq_of_defect_zero
    (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (Iᵀ.prod Iᴹ) Iᴹ ∞ (fun p : T×M↦p.1•p.2))
    (Ω : Form E M 2) (hPres : ∀t : T,∀ p : M,Form.pullback (fun y : M↦t•y) Ω p=Ω p)
    (μ : M→V) (hμ : ContMDiff Iᴹ 𝓘(ℝ,V) ∞ μ) (hInv : ∀t : T,∀x,μ (t•x)=μ x)
    (hHam : ∀(r : V) (x : M) (w : E),mfderiv Iᴹ 𝓘(ℝ,ℝ) (fun y↦cornerDot (μ y) r) x w=
      Ω x ![actualStockPeriodGenerator (K:=K) (E:=E) x r,w])
    (D U : Set V) (hU : IsOpen U) (hMD : ∀p,μ p∈D)
    (a : V→T) (ha : ∀ k,ContDiffOn ℝ ∞ (fun x=>(a x k:ℂ)) (D∩U))
    (p : M) (hp : μ p∈U) (hZ : actualRelativePhaseDefect D a (μ p)=0) :
    Form.pullback (actualNativeRelativeGauge μ a) Ω p=Ω p := by
  apply ContinuousAlternatingMap.ext
  intro w
  have h := actualIntrinsicRelativeGauge_pullback_eq_defect hAct Ω hPres μ hμ hInv hHam
    D U hU hMD a ha p hp (w 0) (w 1)
  have hw : (![w 0,w 1] : Fin 2→E)=w := by funext i;fin_cases i<;>rfl
  rw [hZ] at h
  change Form.pullback (actualNativeRelativeGauge μ a) Ω p ![w 0,w 1]=Ω p ![w 0,w 1]+0 at h
  rwa [add_zero,hw] at h

/-- No assumption of any genuine wall submersion: honest interior
submersion witnesses and the relative smoothness of the same phase
force its true signed defect to vanish on the full original overlap. -/
theorem actualRelativeGauge_defect_zero_of_interior_submersions
    (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (Iᵀ.prod Iᴹ) Iᴹ ∞ (fun p : T×M↦p.1•p.2))
    (Ω : Form E M 2) (hPres : ∀t : T,∀ p : M,Form.pullback (fun y : M↦t•y) Ω p=Ω p)
    (μ : M→V) (hμ : ContMDiff Iᴹ 𝓘(ℝ,V) ∞ μ) (hInv : ∀t : T,∀x,μ (t•x)=μ x)
    (hHam : ∀(r : V) (x : M) (w : E),mfderiv Iᴹ 𝓘(ℝ,ℝ) (fun y↦cornerDot (μ y) r) x w=
      Ω x ![actualStockPeriodGenerator (K:=K) (E:=E) x r,w])
    (D U : Set V) (hD : Convex ℝ D) (hInt : (interior D).Nonempty)
    (hU : IsOpen U) (hMD : ∀p,μ p∈D)
    (a : V→T) (ha : ∀ k,ContDiffOn ℝ ∞ (fun x=>(a x k:ℂ)) (D∩U))
    (hSub : ∀ q∈interior D∩U,∃p : M,μ p=q ∧
      Surjective (mfderiv Iᴹ 𝓘(ℝ,V) μ p : E→L[ℝ]V))
    (hSym : ∀p,μ p∈U→Form.pullback (actualNativeRelativeGauge μ a) Ω p=Ω p) :
    ∀ q∈D∩U,actualRelativePhaseDefect D a q=0 := by
  have hZ : MapsTo (actualRelativePhaseDefect D a) (interior D∩U) ({(0:A₂)} : Set A₂) := by
    intro q hq
    obtain ⟨p,rfl,hp⟩ := hSub q hq
    apply mem_singleton_iff.mpr
    apply ContinuousAlternatingMap.ext
    intro w
    obtain ⟨u,hu⟩ := hp (w 0)
    obtain ⟨v,hv⟩ := hp (w 1)
    have h := actualIntrinsicRelativeGauge_pullback_eq_defect hAct Ω hPres μ hμ hInv hHam
      D U hU hMD a ha p hq.2 u v
    rw [hSym p hq.2,hu,hv] at h
    have hw : (![w 0,w 1] : Fin 2→V)=w := by funext i;fin_cases i<;>rfl
    rw [hw] at h
    change actualRelativePhaseDefect D a (μ p) w=0
    linarith
  intro q hq
  have hQC : q∈closure (interior D∩U) := by
    rw [inter_comm]
    apply hU.inter_closure
    refine ⟨hq.2,?_⟩
    rw [hD.closure_interior_eq_closure_of_nonempty_interior hInt]
    exact subset_closure hq.1
  have hCont := (actualRelativePhaseDefect_smooth D U (uniqueDiffOn_convex hD hInt)
    hU a ha q hq).continuousWithinAt
  have he := (hCont.mono (inter_subset_inter_left _ interior_subset)).mem_closure hQC hZ
  simpa only [isClosed_singleton.closure_eq,mem_singleton_iff] using he
end CannasHarness.Chapter28ActualRelativeGaugeSymplecticCriterion
