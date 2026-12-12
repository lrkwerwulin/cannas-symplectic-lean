import CannasHarness.Chapter18ActualNativeClosedOneFormHomotopyChart

/-! Actual native homotopy formula for closed one-forms, pointwise
on an open spatial domain. No global smoothness away from that
domain. The real scalar is the literal time-derivative integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold Interval
namespace CannasHarness.Smooth.Ch18RadialPrimitive
open Ch18ActualFlowPreservation

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IE

theorem actual_native_homotopy_one_form_endpoint_at
    (a : Form F N 1) (haS : Form.IsSmooth a) (haC : Form.IsClosed a)
    (H : ℝ×M→N) {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn IP IF ∞ H ((univ : Set ℝ)×ˢU)) (x : M) (hx : x∈U) :
    ContMDiffAt IE IR ∞ (actualNativeHomotopyClockIntegral a H) x ∧
    ∀ u : TangentSpace IE x, mfderiv IE IR (actualNativeHomotopyClockIntegral a H) x u =
      Form.eval₁ a (H (1,x)) (mfderiv IE IF (fun z : M => H (1,z)) x u) -
      Form.eval₁ a (H (0,x)) (mfderiv IE IF (fun z : M => H (0,z)) x u) := by
  let c := chartAt E x
  let y := c x
  let W := actualLocalFlowSpatialChartSet (E:=E) x U
  let A := actualHomotopyChartOneForm (E:=E) a H x
  let K := oneFormHomotopyClockIntegral A
  let G := actualNativeHomotopyClockIntegral a H
  have hyT : y∈c.target := mem_chart_target E x
  have hcy : c.symm y=x := c.left_inv (mem_chart_source E x)
  have hyU : c.symm y∈U := by rw [hcy]; exact hx
  have hy : y∈W := ⟨hyT,hyU⟩
  have hW := actual_local_flow_spatial_chart_open (E:=E) x U hU
  obtain ⟨hA,hC⟩ := actual_homotopy_chart_pullback_smooth_and_closed a haS haC H hU hH x
  obtain ⟨hK,hD⟩ := actual_closed_one_form_clock_integral_endpoint A hW hA hC
  have hE : G =ᶠ[𝓝 x] K ∘ c := by
    have hv : x∈c.source ∩ c ⁻¹' W := ⟨mem_chart_source E x,hy⟩
    filter_upwards [(c.isOpen_inter_preimage hW).mem_nhds hv] with z hz
    have hz' : z∈c.source ∩ c ⁻¹' W := hz
    have he : c.symm (c z)=z := c.left_inv hz'.1
    change (∫ t in (0:ℝ)..1, actualNativeHomotopyClockKernel a H z t)=
      ∫ t in (0:ℝ)..1, oneFormHomotopyClockFunction A (c z,t)
    apply intervalIntegral.integral_congr
    intro t _
    have hr := actual_homotopy_chart_clock_readout a H hU hH x (c z) hz'.2 t
    change oneFormHomotopyClockFunction A (c z,t)=actualNativeHomotopyClockKernel a H (c.symm (c z)) t at hr
    rw [he] at hr
    exact hr.symm
  have hKS : ContMDiffAt IE IR ∞ K y := hK.contMDiffOn.contMDiffAt (hW.mem_nhds hy)
  have hcS : ContMDiffAt IE IE ∞ c x :=
    (contMDiffOn_chart (I:=IE) (x:=x)).contMDiffAt (c.open_source.mem_nhds (mem_chart_source E x))
  refine ⟨(hKS.comp x hcS).congr_of_eventuallyEq hE,?_⟩
  intro u
  let B : E→L[ℝ]E := mfderiv IE IE c.symm y
  let D : E→L[ℝ]E := mfderiv IE IE c x
  let Tr := oneFormHomotopyHorizontalTrace A
  have hBD : B (D u)=u := DFunLike.congr_fun (actual_center_chart_inverse_derivatives x) u
  have hKD : (mfderiv IE IR K y : E→L[ℝ]ℝ)=Tr 1 y-Tr 0 y := by
    rw [mfderiv_eq_fderiv,(hD y hy).fderiv]
  have hChain : mfderiv IE IR (K ∘ c) x=(mfderiv IE IR K y).comp D :=
    mfderiv_comp x (hKS.mdifferentiableAt (by simp)) (hcS.mdifferentiableAt (by simp))
  have hTrace (t : ℝ) : Tr t y (D u)=
      Form.eval₁ a (H (t,x)) (mfderiv IE IF (fun z : M => H (t,z)) x u) := by
    have hh := actual_homotopy_chart_horizontal_readout a H hU hH x y hy t (D u)
    change Tr t y (D u)=Form.eval₁ a (H (t,c.symm y))
      (mfderiv IE IF (fun z : M => H (t,z)) (c.symm y) (B (D u))) at hh
    rw [hBD,hcy] at hh
    exact hh
  change mfderiv IE IR G x u=_
  rw [hE.mfderiv_eq (I:=IE) (I':=IR),hChain,hKD]
  change Tr 1 y (D u)-Tr 0 y (D u)=_
  rw [hTrace 1,hTrace 0]

theorem actual_native_homotopy_one_form_endpoint_onOpen
    (a : Form F N 1) (haS : Form.IsSmooth a) (haC : Form.IsClosed a)
    (H : ℝ×M→N) {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn IP IF ∞ H ((univ : Set ℝ)×ˢU)) :
    ContMDiffOn IE IR ∞ (actualNativeHomotopyClockIntegral a H) U ∧
    ∀ x∈U, ∀ u : TangentSpace IE x, mfderiv IE IR (actualNativeHomotopyClockIntegral a H) x u =
      Form.eval₁ a (H (1,x)) (mfderiv IE IF (fun z : M => H (1,z)) x u) -
      Form.eval₁ a (H (0,x)) (mfderiv IE IF (fun z : M => H (0,z)) x u) := by
  constructor
  · intro x hx
    exact (actual_native_homotopy_one_form_endpoint_at a haS haC H hU hH x hx).1.contMDiffWithinAt
  · intro x hx
    exact (actual_native_homotopy_one_form_endpoint_at a haS haC H hU hH x hx).2

#print axioms actual_native_homotopy_one_form_endpoint_at
#print axioms actual_native_homotopy_one_form_endpoint_onOpen
end CannasHarness.Smooth.Ch18RadialPrimitive
