import CannasHarness.Chapter18ActualJointLevelHomogeneousComponents
import CannasHarness.Chapter18ActualCompactLevelCompleteness

/-! Independent raw-scope audit: original symplectic form, smooth
functions, actual Hamiltonian fields and their real native ODEs. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
noncomputable section
open Set Function Manifold Bundle
open scoped ContDiff Manifold Topology
namespace RawOriginalJointHamiltonianAction

open CannasHarness.Smooth CannasHarness.Smooth.Ch18JointRegular
open CannasHarness.Smooth.Ch06ActualTimeFlow

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

private def originalData (w : SymplecticForm E M) (f : Fin n → M → ℝ)
    (hf : ∀ i, ContMDiff IM IR ∞ (f i)) (X : Fin n → SmoothVectorField E M)
    (hX : ∀ i p (v : E), Form.eval₂ w.form p ((X i).atPoint p) v = mfderiv IM IR (f i) p v)
    (hcomm : ∀ p i j, Form.eval₂ w.form p ((X i).atPoint p) ((X j).atPoint p) = 0) :
    ActualJointHamiltonianData n E M := by
  refine ⟨w,f,X,fun i => ⟨hf i,hX i⟩,?_⟩
  have h (i : Fin n) (p : M) : (X i).atPoint p = actualJointHamiltonianVector w (f i) p :=
    actualJointHamiltonianVector_unique w (f i) p _ (hX i p)
  intro p i j
  simpa only [actualJointPoissonValue,← h] using hcomm p i j

theorem raw_original_regular_fiber_homogeneous
    (w : SymplecticForm E M) (f : Fin n → M → ℝ)
    (hf : ∀ i, ContMDiff IM IR ∞ (f i)) (X : Fin n → SmoothVectorField E M)
    (hX : ∀ i p (v : E), Form.eval₂ w.form p ((X i).atPoint p) v = mfderiv IM IR (f i) p v)
    (hcomm : ∀ p i j, Form.eval₂ w.form p ((X i).atPoint p) ((X j).atPoint p) = 0)
    (c : Y) (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : JointLevel (actualJointIntegralMap f) c,
      Surjective (mfderiv IM IY (actualJointIntegralMap f) p.val))
    (hcomplete : ∀ (i : Fin n) (p : JointLevel (actualJointIntegralMap f) c),
      ∃ γ : ℝ → M, γ 0=p.val ∧ IsMIntegralCurve (I := IM) γ (X i).atPoint) :
    let Z := JointLevel (actualJointIntegralMap f) c
    ∃ C : ChartedSpace Y Z,
      letI := C
      ∃ (_ : IsManifold IY ∞ Z) (a : AddAction Y Z),
        ContMDiff (ModelWithCorners.prod IY IY) IY ∞ (fun z : Y×Z => a.vadd z.1 z.2) ∧
        (∀ p : Z, range (fun s : Y => a.vadd s p) = connectedComponent p) ∧
        ∀ (i : Fin n) (p : Z),
          IsMIntegralCurve (I := IM) (fun t => (a.vadd (Pi.single i t) p).val) (X i).atPoint := by
  let H := originalData w f hf X hX hcomm
  have hY : Module.finrank ℝ Y = n := by simp
  have hD : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by
    rw [hdim,hY,two_mul]
  let D := actualJointRegularAtlas (Q := Y) (actualJointIntegralMap f) c
    (actualJointIntegralMap_smooth f hf) hreg hD
  have hc : H.CompleteOnLevel c := hcomplete
  letI := D.chartedSpace
  letI := D.isManifold
  refine ⟨D.chartedSpace,D.isManifold,H.flowAction hc,H.flowAction_smooth hc D,
    H.flowOrbit_eq_connectedComponent hc D hdim hreg,fun i p => ?_⟩
  have he : (fun t : ℝ => ((H.flowAction hc).vadd (Pi.single i t) p).val) =
      (fun t => H.clock i t p.val) :=
    funext (fun t => congrArg Subtype.val (H.flowAction_single hc i t p))
  rw [he]
  exact fun t => H.clock_ode i p.val (H.clock_complete hc i p ▸ mem_univ t)

theorem raw_compact_actual_component_hamiltonian_curves
    (w : SymplecticForm E M) (f : Fin n → M → ℝ)
    (hf : ∀ i, ContMDiff IM IR ∞ (f i)) (X : Fin n → SmoothVectorField E M)
    (hX : ∀ i p (v : E), Form.eval₂ w.form p ((X i).atPoint p) v = mfderiv IM IR (f i) p v)
    (hcomm : ∀ p i j, Form.eval₂ w.form p ((X i).atPoint p) ((X j).atPoint p) = 0)
    (c : Y) (p : JointLevel (actualJointIntegralMap f) c)
    (hC : IsCompact (connectedComponent p)) (i : Fin n) :
    ∃ γ : ℝ → M, γ 0=p.val ∧ IsMIntegralCurve (I := IM) γ (X i).atPoint :=
  (originalData w f hf X hX hcomm).compact_component_original_complete p hC i

#print axioms raw_original_regular_fiber_homogeneous
#print axioms raw_compact_actual_component_hamiltonian_curves
end RawOriginalJointHamiltonianAction
