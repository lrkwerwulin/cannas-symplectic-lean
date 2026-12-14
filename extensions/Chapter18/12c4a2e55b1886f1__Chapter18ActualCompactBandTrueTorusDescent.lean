import CannasHarness.Chapter18ActualCompactBandSmoothPhaseDescent
import CannasHarness.Chapter18ActualCompactBandPeriodAngleKernel
import CannasHarness.Chapter18ActualCompactBandAllEndpointLocalDiffeo

/-! The actual period-angle Hamiltonian endpoint descends to the
standard product torus, on the same original compact regular fibers.
The resulting partial diffeomorphism has precisely the literal open
selected level-component band as target. Its actual symplectic
pullback, pulled back again to the real angle cover, retains the full
verified section and action-angle terms. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice CannasHarness.Chapter29StandardCircleProductManifold
variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)
local notation "IYY" => 𝓘(ℝ,(Fin n→ℝ) × (Fin n→ℝ))
local notation "T" => (NativePeriodTorusProduct n n)
local notation "IT" => (nativePeriodTorusModel n n)
local notation "K" => ((Fin n→ℝ) × CircleProductModel (Fin n))
local notation "IK" => 𝓘(ℝ,((Fin n→ℝ) × CircleProductModel (Fin n)))

omit [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E] in
private theorem actualStandardPhaseCover_pullback_after_descent
    (G : Y×Y→M) {U : Set Y} (hU : IsOpen U) (Ω : Form E M 2) :
    letI := standardCircleProductChartedSpace (Fin n)
    letI : ChartedSpace K T := prodChartedSpace Y Y (CircleProductModel (Fin n)) (Fin n→Circle)
    ∀ (e : PartialDiffeomorph IT IM T M ∞),
      e.source=Prod.fst⁻¹' U →
      (∀ x : Y×Y, x.1∈U → e (actualStandardPeriodPhaseCover x)=G x) →
      ∀ x : Y×Y, x.1∈U →
        Form.pullback (E := Y×Y) (F := K) actualStandardPeriodPhaseCover
          (Form.pullback (E := K) (F := E) e Ω) x =
        Form.pullback (E := Y×Y) (F := E) G Ω x := by
  letI := standardCircleProductChartedSpace (Fin n)
  letI : ChartedSpace K T := prodChartedSpace Y Y (CircleProductModel (Fin n)) (Fin n→Circle)
  intro e he hEq x hx
  let P : (Y×Y)→T := actualStandardPeriodPhaseCover
  have hMod : IK=IT := modelWithCornersSelf_prod
  have hp : MDifferentiableAt IYY IK P x := by
    rw [hMod]
    exact actualStandardPeriodPhaseCover_contMDiff.mdifferentiableAt (by simp)
  have hxP : P x∈e.source := by rw [he]; exact hx
  have hd : MDifferentiableAt IK IM e (P x) := by
    rw [hMod]
    exact (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hxP)).mdifferentiableAt (by simp)
  have hWo : IsOpen (Prod.fst ⁻¹' U : Set (Y×Y)) := hU.preimage continuous_fst
  have hG : (e : T→M) ∘ P =ᶠ[𝓝 x] G :=
    Filter.eventuallyEq_of_mem (hWo.mem_nhds hx) (fun x' hx' => hEq x' hx')
  exact (actualCompactPeriod_pullback_chain_at (E := Y×Y) (F := K) (G := E) P e Ω x hp hd).symm.trans
    (actualCompactPeriod_pullback_germ (E := Y×Y) (F := E) x hG Ω)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)
variable {c : Fin n → ℝ}
variable (D : JointRegularAtlasData (E := E) (Fin n → ℝ) (actualJointIntegralMap H.f) c)

theorem actual_compact_regular_band_genuine_torus_descent (p : H.level c)
    (C : Opens Y) (hc : c∈C) (hC : ∀ b∈C, CompactSpace (H.level b))
    (hdim : Module.finrank ℝ E=2*n)
    (hReg : ∀ b∈C, ∀ q : H.level b, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val)) :
    letI := standardCircleProductChartedSpace (Fin n)
    letI : ChartedSpace K T := prodChartedSpace Y Y (CircleProductModel (Fin n)) (Fin n→Circle)
    ∃ ε > (0:ℝ), Metric.ball c ε ⊆ C ∧ Metric.ball c ε ⊆ D.actualNearbyLevelSectionDomain p ∧
      ∃ v : Y → Fin n → Y, ∃ e : PartialDiffeomorph IT IM T M ∞,
        e.source = Prod.fst⁻¹' Metric.ball c ε ∧
        e.target = H.actualSelectedConnectedLevelBand D p (Metric.ball c ε) ∧
        normalizedActualAction v c c=0 ∧
        (∀ x : Y×Y, x.1∈Metric.ball c ε → e (actualStandardPeriodPhaseCover x)=H.actualPeriodAngleEndpoint D p v x) ∧
        ∀ x : Y×Y, x.1∈Metric.ball c ε →
          (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E := Y×Y) (F := K) actualStandardPeriodPhaseCover
            (Form.pullback (E := K) (F := E) e H.form.form) x) =
          (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E := Y×Y) (F := Y)
            (Prod.fst : Y×Y→Y) (H.actualRegularSectionSymplecticPullback D p) x) +
            ∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i)
                (actualBaseActionCoordinateCLM (normalizedActualAction v c) x.1 i) := by
  letI := standardCircleProductChartedSpace (Fin n)
  letI : ChartedSpace K T := prodChartedSpace Y Y (CircleProductModel (Fin n)) (Fin n→Circle)
  obtain ⟨ε,hε,v,hUC,hUS,hV,hInv,hExact,_,hIs,hI₀,hI,_⟩ :=
    H.actual_compact_regular_band_normalized_action_coordinates D p C hc hC hdim hReg
  let U := Metric.ball c ε
  let G := H.actualPeriodAngleEndpoint D p v
  have hU : IsOpen U := Metric.isOpen_ball
  have hLoc := H.actualPeriodAngleEndpoint_localDiffeomorph_on_band D p C hC hU hUC hUS hdim v hV hInv
  have hKer := H.actualPeriodAngleEndpoint_eq_iff_integral_diff D p C hC hUC hUS hdim hReg v hInv hExact
  have hRel (x y : Y×Y) (hx : x.1∈U) (hy : y.1∈U) :
      G x=G y ↔ actualStandardPeriodPhaseCover x=actualStandardPeriodPhaseCover y :=
    (hKer x y hx hy).trans (actualStandardPeriodPhaseCover_fibers x y).symm
  obtain ⟨e,hSrc,hTgt,hG⟩ := actualStandardPeriodPhaseCover_smooth_descent G hU hLoc hRel
  have hBranch := H.actualPeriodAngleEndpoint_image_eq_selected_component_band D p C hC hUC hUS hdim hReg v hInv
  refine ⟨ε,hε,hUC,hUS,v,e,hSrc,hTgt.trans hBranch,hI₀,hG,?_⟩
  intro z hz
  have hPb := actualStandardPhaseCover_pullback_after_descent G hU H.form.form e hSrc hG z hz
  change _ = H.actualPeriodAngleSymplecticPullback D p v z at hPb
  exact hPb.trans (H.actualPeriodAngleSymplecticPullback_normalized_tensor D p C hC hU hUC hUS
    v hV (normalizedActualAction v c) hIs hI z hz)

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.actual_compact_regular_band_genuine_torus_descent
end CannasHarness.Smooth.Ch18JointRegular
