import CannasHarness.Chapter18ActualTimeHamiltonianCylinderClock
import Mathlib.Analysis.Calculus.MeanValue

/-! Preservation by any actual nonautonomous Hamiltonian two-time
flow. No compactness, Cartan evolution, or flow-preservation input.
The theorem only supposes a genuine joint flow object at this layer. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Filter Topology Bundle Manifold MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18ActualFlowPreservation
open Ch06ActualTimeFlow Ch30ActualTopWedge

section Native
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Z" => (ℝ×E)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IE
local notation "xslot" => (fun u : E => ((0,u):Z))

theorem actual_time_hamiltonian_cylinder_horizontal_constant
    (w : SymplecticForm E M) (H : ℝ×M→ℝ) (hH : ContMDiff IP IR ∞ H)
    {V : ActualTimeField E M} (hHam : ActualTimeHamiltonianEquation w H V)
    (P : ActualGlobalTimeFlow V) (s : ℝ) (p : M) (y : E)
    (hy : y∈(chartAt E p).target) (u v : E) (t r : ℝ) :
    actualFlowChartCylinderForm w (actualGlobalTimeFlowSlice P s) p (t,y) ![xslot u,xslot v] =
      actualFlowChartCylinderForm w (actualGlobalTimeFlowSlice P s) p (r,y) ![xslot u,xslot v] := by
  let U := (univ : Set ℝ)×ˢ(chartAt E p).target
  let Φ := actualGlobalTimeFlowSlice P s
  let A := actualFlowChartCylinderForm w Φ p
  let K : Z→ℝ := actualTimedHamiltonianCylinderScalar (E:=E) H Φ p
  have hΦ := actual_global_flow_slice_smooth P s
  have hU : IsOpen U := isOpen_univ.prod (chartAt E p).open_target
  have hAC (q : Z) (hq : q∈U) : ContDiffAt ℝ ∞ A q ∧ extDeriv A q=0 :=
    actual_flow_chart_cylinder_form_smooth_closed w Φ hΦ p q hq.2
  have hK (q : Z) (hq : q∈U) : ContDiffAt ℝ ∞ K q := by
    obtain ⟨τ,z⟩ := q
    exact (actual_timed_hamiltonian_cylinder_scalar_smooth_and_spatial H hH Φ hΦ p τ z hq.2).1
  have hD (τ : ℝ) : HasDerivAt (fun a : ℝ => A (a,y) ![xslot u,xslot v]) 0 τ :=
    actual_spacetime_closed_exact_clock_zero_temporal_derivative A K U hU
      (fun q hq => (hAC q hq).1.differentiableAt (by simp)) (fun q hq => (hAC q hq).2)
      hK (fun q hq a => actual_time_hamiltonian_global_flow_exact_clock w H hH hHam P s p q.1 q.2 hq.2 a)
      τ y u v ⟨mem_univ _,hy⟩
  exact is_const_of_deriv_eq_zero (fun τ => (hD τ).differentiableAt) (fun τ => (hD τ).deriv) t r

/-- Exact original two-form, for genuine time-dependent Hamiltonian
equation, not just the earlier autonomous/compact case. -/
theorem actual_time_hamiltonian_global_flow_pullback_eq
    (w : SymplecticForm E M) (H : ℝ×M→ℝ) (hH : ContMDiff IP IR ∞ H)
    {V : ActualTimeField E M} (hHam : ActualTimeHamiltonianEquation w H V)
    (P : ActualGlobalTimeFlow V) (s t : ℝ) :
    Form.pullback (P.eval t s) w.form=w.form := by
  let Φ := actualGlobalTimeFlowSlice P s
  have hΦ := actual_global_flow_slice_smooth P s
  have hId : (fun x : M => Φ (s,x))=id := funext (P.diagonal s)
  have h0 : Form.pullback (id : M→M) w.form=w.form := by
    funext x
    apply ContinuousAlternatingMap.ext
    intro z
    change w.form x (mfderiv IE IE (id : M→M) x ∘ z)=w.form x z
    rw [mfderiv_id]
    rfl
  funext p
  apply ContinuousAlternatingMap.ext
  intro z
  let c := chartAt E p
  let y := c p
  let B : E→L[ℝ]E := mfderiv IE IE c.symm y
  have hy : y∈c.target := mem_chart_target E p
  have hp : c.symm y=p := c.left_inv (mem_chart_source E p)
  have hB : Surjective B :=
    (Ch30LiteralLiouville.actual_original_inverse_chart_derivative_bijective p y hy).2
  obtain ⟨u,hu⟩ := hB (z 0)
  obtain ⟨v,hv⟩ := hB (z 1)
  have hz : ![B u,B v]=z := by
    funext i
    fin_cases i
    · exact hu
    · exact hv
  have hT := actual_flow_chart_cylinder_horizontal_readout w Φ hΦ p t y hy u v
  have hS := actual_flow_chart_cylinder_horizontal_readout w Φ hΦ p s y hy u v
  change actualFlowChartCylinderForm w Φ p (t,y) ![xslot u,xslot v] =
    Form.pullback (fun x : M => Φ (t,x)) w.form (c.symm y) ![B u,B v] at hT
  change actualFlowChartCylinderForm w Φ p (s,y) ![xslot u,xslot v] =
    Form.pullback (fun x : M => Φ (s,x)) w.form (c.symm y) ![B u,B v] at hS
  rw [hp,hz] at hT hS
  rw [hId,h0] at hS
  exact hT.symm.trans ((actual_time_hamiltonian_cylinder_horizontal_constant w H hH hHam P s p y hy u v t s).trans hS)

theorem actual_time_hamiltonian_global_flow_isSymplectomorphism [T2Space M]
    (w : SymplecticForm E M) (H : ℝ×M→ℝ) (hH : ContMDiff IP IR ∞ H)
    {V : ActualTimeField E M} (hHam : ActualTimeHamiltonianEquation w H V)
    (hV : SmoothTimeField V) (P : ActualGlobalTimeFlow V) (s t : ℝ) :
    IsSymplectomorphism w w (P.diffeo hV t s) :=
  actual_time_hamiltonian_global_flow_pullback_eq w H hH hHam P s t

end Native

section MappedMeasure
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [LindelofSpace M]
  [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IE

theorem actual_time_hamiltonian_global_flow_preserves_original_liouville
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (H : ℝ×M→ℝ) (hH : ContMDiff IP IR ∞ H)
    {V : ActualTimeField ES M} (hHam : ActualTimeHamiltonianEquation w H V)
    (hV : SmoothTimeField V) (P : ActualGlobalTimeFlow V) (s t : ℝ) :
    IsSymplectomorphism w w (P.diffeo hV t s) ∧
      Form.pullback (P.eval t s) (actualOriginalSmoothSymplecticVolume w)=actualOriginalSmoothSymplecticVolume w ∧
      Measure.map (P.eval t s) η.measure=η.measure := by
  let φ := P.diffeo hV t s
  have hφ : IsSymplectomorphism w w φ :=
    actual_time_hamiltonian_global_flow_isSymplectomorphism w H hH hHam hV P s t
  exact ⟨hφ,actual_original_symplectomorphism_preserves_normalized_top_volume w w φ hφ,
    actual_original_symplectomorphism_liouville_map_eq w w η η φ hφ⟩

end MappedMeasure
#print axioms actual_time_hamiltonian_cylinder_horizontal_constant
#print axioms actual_time_hamiltonian_global_flow_pullback_eq
#print axioms actual_time_hamiltonian_global_flow_isSymplectomorphism
#print axioms actual_time_hamiltonian_global_flow_preserves_original_liouville
end CannasHarness.Smooth.Ch18ActualFlowPreservation
