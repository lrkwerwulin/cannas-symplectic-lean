import CannasHarness.Chapter27ActualEquivariantMomentCoordinates
import CannasHarness.Chapter27NativeMomentCriticalComponents

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27ActualRealMorse
open Ch27ActualMomentCoordinates Ch27MorseGenerator Ch27MorseFixed Ch27GeneralConvexity

variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A genuine native equivariant moment chart with its exact local critical
slice determines the GLOBAL kernel of its linearized generator. The argument
rescales each vector into the actual chart target. This does not require any
claim about a dense lift in an auxiliary covering torus. -/
theorem actual_generator_kernel_of_critical_slice
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (X : D)
    (R : G →* (E ≃L[ℝ] E))
    (hR : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E →L[ℝ] E) ∞
      (fun g => (R g).toContinuousLinearMap))
    (e : OpenPartialHomeomorph M E) (h0 : (0 : E) ∈ e.target)
    (he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target)
    (hEq : ∀ (g : G) (q : M), q ∈ e.source → e (ψ.action g q) = R g (e q))
    (hl : ∀ q ∈ e.source, q ∈ momentCriticalSet (E := E) μ X ↔ e q ∈ fixedVectorSubspace R) :
    ∀ u : E, nativeLinearGenerator R X u = 0 ↔ u ∈ fixedVectorSubspace R := by
  let L := nativeLinearGenerator R X
  let F := fixedVectorSubspace R
  have hLocal (y : E) (hy : y ∈ e.target) : L y = 0 ↔ y ∈ F := by
    let q := e.symm y
    have hq : q ∈ e.source := e.map_target hy
    have hInv := actual_inverse_fundamental ψ R hR e he hi hEq X y hy
    let U : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q
    let V : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
    have hInv' : V (L y) = ψ.fundamental X q := hInv
    have hFwd : U (ψ.fundamental X q) = L y :=
      actual_forward_fundamental ψ R hR e he hEq X y hy
    have hCrit : q ∈ momentCriticalSet (E := E) μ X ↔ ψ.fundamental X q = 0 :=
      moment_component_critical_iff ψ w μ hμ X q
    have hEq' : e q = y := e.right_inv hy
    constructor
    · intro hz
      have hf : ψ.fundamental X q = 0 := hInv'.symm.trans ((congrArg V hz).trans V.map_zero)
      exact hEq' ▸ (hl q hq).mp (hCrit.mpr hf)
    · intro hyF
      have hf : ψ.fundamental X q = 0 := hCrit.mp ((hl q hq).mpr (hEq'.symm ▸ hyF))
      exact hFwd.symm.trans ((congrArg U hf).trans U.map_zero)
  intro u
  let K : Set ℝ := (fun t : ℝ => t • u) ⁻¹' e.target
  have hK : IsOpen K := e.open_target.preimage (continuous_id.smul continuous_const)
  have hK0 : (0 : ℝ) ∈ K := by simpa [K] using h0
  obtain ⟨ε,hε,hεK⟩ := Metric.isOpen_iff.mp hK 0 hK0
  let s := ε/2
  have hs : 0 < s := by dsimp [s]; linarith
  have hsu : s • u ∈ e.target := hεK (by
    change dist s (0 : ℝ) < ε
    rw [Real.dist_eq,sub_zero,abs_of_pos hs]
    dsimp [s]
    linarith)
  change L u = 0 ↔ u ∈ F
  constructor
  · intro hu
    have hsc : L (s • u) = 0 := by rw [map_smul,hu,smul_zero]
    have hmem := F.smul_mem s⁻¹ ((hLocal (s • u) hsu).mp hsc)
    simpa only [smul_smul,inv_mul_cancel₀ (ne_of_gt hs),one_smul] using hmem
  · intro hu
    have hsc : L (s • u) = 0 := (hLocal (s • u) hsu).mpr (F.smul_mem s hu)
    rw [map_smul] at hsc
    exact (smul_eq_zero.mp hsc).resolve_left (ne_of_gt hs)

#print axioms actual_generator_kernel_of_critical_slice
end CannasHarness.Smooth.Ch27ActualRealMorse
