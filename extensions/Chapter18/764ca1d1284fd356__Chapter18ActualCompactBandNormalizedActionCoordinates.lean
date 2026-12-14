import CannasHarness.Chapter18ActualCompactBandPeriodCovectorClosed
import CannasHarness.Chapter18ActualCompactBandExactSmoothPeriodFrame
import CannasHarness.Chapter18ActualStarRadialCovectorPrimitive
import CannasHarness.Chapter06RiemannianSmoothLocalIFT

/-! Actual normalized local action coordinates in the corrected compact
regular-band setting. The exact integral periods come from the original
Hamiltonian flows and the primitive is the genuine radial line integral.
No coordinates or normal form on the angle variables are supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice Ch18RadialPrimitive

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

/-- The row indexed by the period column is the actual period covector. -/
def actualActionJacobian (v : Fin n → Y) : Y →L[ℝ] Y :=
  ContinuousLinearMap.pi (fun i => originalPeriodPoincareCovectorMap n (v i))

theorem actualActionJacobian_apply (v : Fin n → Y) (u : Y) (i : Fin n) :
    actualActionJacobian v u i = ∑ j : Fin n, v i j * u j :=
  originalPeriodPoincareCovectorMap_eval (v i) u

private theorem periodCovector_at_standard_unit (i : Fin n) (u : Y) :
    originalPeriodPoincareCovectorMap n (standardPeriodCoordinateVector i) u = u i := by
  rw [originalPeriodPoincareCovectorMap_eval,Finset.sum_eq_single i]
  · simp [standardPeriodCoordinateVector]
  · intro j _ hj
    simp only [standardPeriodCoordinateVector,Pi.single_eq_of_ne hj,zero_mul]
  · simp

theorem actualActionJacobian_invertible (v : Fin n → Y) (hv : (periodFrameCLM v).IsInvertible) :
    (actualActionJacobian v).IsInvertible := by
  let J := actualActionJacobian v
  let A := originalPeriodPoincareCovectorMap n
  have hInj : Injective J := by
    intro x y h
    have hi (i : Fin n) : A (v i) x = A (v i) y := congrFun h i
    have hoe (w : Y) : A w x = A w y := by
      obtain ⟨z,hz⟩ := hv.surjective w
      rw [←hz,periodFrameCLM_apply,map_sum]
      simp only [sum_apply,map_smul,smul_apply,hi]
    funext i
    simpa only [A,periodCovector_at_standard_unit] using hoe (standardPeriodCoordinateVector i)
  have hSurj : Surjective J :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl (f := J.toLinearMap)).mp hInj
  let L : Y ≃ₗ[ℝ] Y := LinearEquiv.ofBijective J.toLinearMap ⟨hInj,hSurj⟩
  exact ⟨L.toContinuousLinearEquiv, rfl⟩

/-- Value zero at the chosen reference value, defined without choosing any
closed-loop primitive or adding constants by hand. -/
def normalizedActualAction (v : Y → Fin n → Y) (c b : Y) : Y :=
  fun i => starRadialPotential (originalPeriodPoincareCovector (fun x => v x i)) c b

theorem normalizedActualAction_of_symmetric_covectors (v : Y → Fin n → Y)
    (c : Y) {U : Set Y} (hU : IsOpen U) (hStar : StarConvex ℝ c U)
    (hS : ∀ i, ContDiffOn ℝ ∞ (fun b => v b i) U)
    (hSym : ∀ i b, b ∈ U → ∀ u w : Y,
      fderiv ℝ (originalPeriodPoincareCovector (fun x => v x i)) b u w =
        fderiv ℝ (originalPeriodPoincareCovector (fun x => v x i)) b w u) :
    ContDiffOn ℝ ∞ (normalizedActualAction v c) U ∧
      normalizedActualAction v c c = 0 ∧
      ∀ b∈U, HasFDerivAt (normalizedActualAction v c) (actualActionJacobian (v b)) b := by
  have hRad (i : Fin n) := actual_star_radial_potential_smooth_and_normalized
    (originalPeriodPoincareCovector (fun x => v x i)) c hU hStar
    (originalPeriodPoincareCovector_smooth (hS i)) (hSym i)
  refine ⟨contDiffOn_pi.2 (fun i => (hRad i).1),funext (fun i => (hRad i).2.1),?_⟩
  intro b hb
  exact hasFDerivAt_pi.2 (fun i => (hRad i).2.2 b hb)

private theorem actionColumn_is_integer_unit (v : Fin n → Y) (i : Fin n) :
    v i = periodFrameCLM v (castBlock (Pi.single i (1:ℤ))) := by
  have h : castBlock (Pi.single i (1:ℤ) : IntPeriodBlock n) = standardPeriodCoordinateVector i := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [castBlock,standardPeriodCoordinateVector]
    · simp only [castBlock,standardPeriodCoordinateVector,Pi.single_eq_of_ne hj,Int.cast_zero]
  rw [h,periodFrameCLM_apply,Finset.sum_eq_single i]
  · simp [standardPeriodCoordinateVector]
  · intro j _ hj
    simp only [standardPeriodCoordinateVector,Pi.single_eq_of_ne hj,zero_smul]
  · simp

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

/-- The actual integral period columns give closed one-forms, and the
normalized action map is an actual local diffeomorphism of the original
regular-value base. The component is the one chosen by the real section. -/
theorem actual_compact_regular_band_normalized_action_coordinates {c : Y}
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (p : H.level c) (C : Opens Y) (hc : c∈C)
    (hC : ∀ b∈C, CompactSpace (H.level b))
    (hdim : Module.finrank ℝ E = 2*n)
    (hReg : ∀ b ∈ C, ∀ q : H.level b, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val)) :
    ∃ ε > (0:ℝ), ∃ v : Y → Fin n → Y,
      Metric.ball c ε ⊆ C ∧
      Metric.ball c ε ⊆ D.actualNearbyLevelSectionDomain p ∧
      (∀ i, ContDiffOn ℝ ∞ (fun b => v b i) (Metric.ball c ε)) ∧
      (∀ b ∈ Metric.ball c ε, (periodFrameCLM (v b)).IsInvertible) ∧
      (∀ b ∈ Metric.ball c ε, ∀ (q r : H.level b) (hb : H.CompleteOnLevel b),
        q.val = D.actualNearbyLevelSection p b → r ∈ connectedComponent q →
        ∀ t : Y, t ∈ H.periodGroup hb r ↔ ∃ z : IntPeriodBlock n, t=periodFrameCLM (v b) (castBlock z)) ∧
      (∀ i b, b ∈ Metric.ball c ε → extDeriv (originalPeriodPoincareOneForm (fun x => v x i)) b=0) ∧
      ContDiffOn ℝ ∞ (normalizedActualAction v c) (Metric.ball c ε) ∧
      normalizedActualAction v c c=0 ∧
      (∀ b ∈ Metric.ball c ε, HasFDerivAt (normalizedActualAction v c) (actualActionJacobian (v b)) b) ∧
      ∃ e : PartialDiffeomorph IY IY Y Y ∞,
        c ∈ e.source ∧ e.source ⊆ Metric.ball c ε ∧ e.toFun = normalizedActualAction v c ∧ 0 ∈ e.target := by
  obtain ⟨O,hcO,hOC,hOS,v,hV,hInv,hExact⟩ :=
    H.actual_compact_regular_band_exact_smooth_period_frame D p C hc hC hdim hReg
  have hOra (i : Fin n) : ContDiffOn ℝ ∞ (fun b => v b i) (O : Set Y) :=
    contMDiffOn_iff_contDiffOn.mp (hV i)
  have hRet (i : Fin n) (b : Y) (hb : b∈O) :
      H.actualAmbientJointEndpoint (v b i) (D.actualNearbyLevelSection p b) =
        D.actualNearbyLevelSection p b := by
    let q : H.level b :=
      ⟨D.actualNearbyLevelSection p b, (D.actualNearbyLevelSection_smooth_section p).2 b (hOS hb)⟩
    letI := hC b (hOC hb)
    let hcb := H.compact_whole_level_original_complete (c := b)
    have hMem := (hExact b hb q q hcb rfl mem_connectedComponent (v b i)).mpr
      ⟨Pi.single i (1:ℤ),actionColumn_is_integer_unit (v b) i⟩
    have heq := (H.mem_periodGroup hcb q (v b i)).mp hMem
    change H.actualAmbientJointEndpoint (v b i) q.val = q.val
    rw [H.actualAmbientJointEndpoint_agrees_levelOrbit hcb q (v b i)]
    exact congrArg Subtype.val heq
  have hSym (i : Fin n) (b : Y) (hb : b∈O) :=
    H.actual_compact_true_period_covector_symmetric D p C hC O hOC hOS
      (fun x => v x i) (hOra i) (hRet i) b hb
  have hClosed (i : Fin n) (b : Y) (hb : b∈O) :=
    H.actual_compact_true_period_one_form_closed D p C hC O hOC hOS
      (fun x => v x i) (hOra i) (hRet i) b hb
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp O.isOpen c hcO
  have hcε : c ∈ Metric.ball c ε := Metric.mem_ball_self hε
  have hSm (i : Fin n) := (hOra i).mono hεO
  obtain ⟨hAct,hAct₀,hDer⟩ := normalizedActualAction_of_symmetric_covectors v c
    Metric.isOpen_ball ((convex_ball c ε).starConvex hcε) hSm (fun i b hb => hSym i b (hεO hb))
  have hDc : (fderiv ℝ (normalizedActualAction v c) c).IsInvertible := by
    rw [(hDer c hcε).fderiv]
    exact actualActionJacobian_invertible (v c) (hInv c hcO)
  obtain ⟨e,hce,heU,he⟩ := Ch06RiemannianCoordinates.real_smooth_ift_on_open
    Metric.isOpen_ball hAct hcε hDc
  have hzero : 0 ∈ e.target := by
    rw [←hAct₀,←he]
    exact e.toPartialEquiv.map_source hce
  exact ⟨ε,hε,v,(fun _ hz => hOC (hεO hz)),(fun _ hz => hOS (hεO hz)),hSm,fun b hb => hInv b (hεO hb),
    fun b hb => hExact b (hεO hb),fun i b hb => hClosed i b (hεO hb),
    hAct,hAct₀,hDer,e,hce,heU,he,hzero⟩

end ActualJointHamiltonianData

#print axioms actualActionJacobian_apply
#print axioms actualActionJacobian_invertible
#print axioms normalizedActualAction_of_symmetric_covectors
#print axioms ActualJointHamiltonianData.actual_compact_regular_band_normalized_action_coordinates
end CannasHarness.Smooth.Ch18JointRegular
