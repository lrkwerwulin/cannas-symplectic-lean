import CannasHarness.Chapter18ActualCompactBandPhaseGaugeExterior
import CannasHarness.Chapter18ActualCompactBandNormalizedAnglePullback

/-! A true real phase translation in the original Hamiltonian clocks
removes exactly the actual section two-form. The shift is computed from
the original closed section term and the actual action coordinate chart.
The resulting genuine endpoint pullback has no horizontal remainder. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualClosedConvexTwoFormPrimitive
variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)
local notation "IYY" => 𝓘(ℝ,(Fin n→ℝ) × (Fin n→ℝ))
local notation "A₁" => (Y [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (Y [⋀^Fin 2]→L[ℝ]ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)
variable {c : Fin n → ℝ}
variable (D : JointRegularAtlasData (E := E) (Fin n → ℝ) (actualJointIntegralMap H.f) c)

def actualPeriodGaugedRealEndpoint (p : H.level c) (v : Y→Fin n→Y) (γ : Y→Y) : Y×Y→M :=
  H.actualPeriodAngleEndpoint D p v ∘ actualBaseTimeShift γ

theorem actualPeriodGaugedRealEndpoint_canonical_eval (p : H.level c)
    (C : Opens Y) (hC : ∀ b∈C, CompactSpace (H.level b))
    {U : Set Y} (hU : IsOpen U) (hUC : U⊆C) (hUS : U⊆D.actualNearbyLevelSectionDomain p)
    (v : Y→Fin n→Y) (hV : ∀ i, ContDiffOn ℝ ∞ (fun b => v b i) U)
    (e : PartialDiffeomorph IY IY Y Y ∞) (hUE : U⊆e.source)
    (hI : ∀ b∈U, HasFDerivAt (e : Y→Y) (actualActionJacobian (v b)) b)
    (A : Y→A₁) (hA : ContDiffOn ℝ ∞ A U)
    (hNeg : ∀ b∈U, extDeriv A b = -(show A₂ from H.actualRegularSectionSymplecticPullback D p b))
    (z : Y×Y) (hz : z.1∈U) (u w : Y×Y) :
    Form.eval₂ (Form.pullback (E := Y×Y) (F := E)
        (H.actualPeriodGaugedRealEndpoint D p v (actualPhaseTranslationFromActionChart e A)) H.form.form)
      z u w =
        ∑ i : Fin n, (u.2 i * fderiv ℝ (fun b => e b i) z.1 w.1 -
          w.2 i * fderiv ℝ (fun b => e b i) z.1 u.1) := by
  let γ := actualPhaseTranslationFromActionChart e A
  let T := actualBaseTimeShift γ
  let G := H.actualPeriodAngleEndpoint D p v
  let B : A₂ := H.actualRegularSectionSymplecticPullback D p z.1
  let L := fderiv ℝ γ z.1
  let Q : Fin n→Y→L[ℝ]ℝ := fun i => fderiv ℝ (fun b=>e b i) z.1
  have hγ := actualPhaseTranslationFromActionChart_smoothOn e A hUE hA
  have hγd : DifferentiableAt ℝ γ z.1 := (hγ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hT := (actualBaseTimeShift_hasFDerivAt γ z hγd).hasMFDerivAt
  have hWo : IsOpen (Prod.fst ⁻¹' U : Set (Y×Y)) := hU.preimage continuous_fst
  have hGT := (H.actualPeriodAngleEndpoint_smooth_and_integral_law D p C hC hUC hUS v hV).1
  have hzT : T z ∈ (Prod.fst ⁻¹' U : Set (Y×Y)) := hz
  have hdG : MDifferentiableAt IYY IM G (T z) :=
    (hGT.contMDiffAt (hWo.mem_nhds hzT)).mdifferentiableAt (by simp : (∞:WithTop ℕ∞)≠0)
  have hChain := actualCompactPeriod_pullback_chain_at (E := Y×Y) (F := Y×Y) (G := E)
    T G H.form.form z hT.mdifferentiableAt hdG
  have hE := congrArg (fun W : (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ => W ![u,w]) hChain
  refine hE.trans ?_
  change Form.eval₂ (Form.pullback (E := Y×Y) (F := Y×Y) T
    (Form.pullback (E := Y×Y) (F := E) G H.form.form)) z u w = _
  rw [actualCompactPeriod_pullback_eval₂]
  change Form.eval₂ (H.actualPeriodAngleSymplecticPullback D p v) (T z)
      (mfderiv IYY IYY T z u) (mfderiv IYY IYY T z w) = _
  rw [actualBaseTimeShift_mfderiv_apply γ z u hγd,actualBaseTimeShift_mfderiv_apply γ z w hγd]
  have hIS : ContDiffOn ℝ ∞ (e : Y→Y) U :=
    (contMDiffOn_iff_contDiffOn.mp e.contMDiffOn_toFun).mono hUE
  rw [H.actualPeriodAngleSymplecticPullback_normalized_eval D p C hC hU hUC hUS v hV
    (e : Y→Y) hIS hI (T z) hz]
  change B ![u.1,w.1] + (∑ i : Fin n, ((u.2+L u.1) i * Q i w.1 -
      (w.2+L w.1) i * Q i u.1)) = ∑ i : Fin n, (u.2 i*Q i w.1-w.2 i*Q i u.1)
  have hSum : (∑ i : Fin n, ((u.2+L u.1) i * Q i w.1 -
      (w.2+L w.1) i * Q i u.1)) =
      (∑ i : Fin n, (u.2 i*Q i w.1-w.2 i*Q i u.1)) +
      (∑ i : Fin n, (L u.1 i*Q i w.1-L w.1 i*Q i u.1)) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    ring
  have hγCoord (i : Fin n) (x : Y) : fderiv ℝ (fun b=>γ b i) z.1 x=L x i := by
    let π : Y→L[ℝ]ℝ := ContinuousLinearMap.proj i
    exact DFunLike.congr_fun (π.hasFDerivAt.comp z.1 hγd.hasFDerivAt).fderiv x
  have hExt := actualPhaseTranslationFromActionChart_exterior_eq e A hU hUE hA z.1 hz u.1 w.1
  change extDeriv A z.1 ![u.1,w.1] =
    ∑ i : Fin n, (fderiv ℝ (fun b=>γ b i) z.1 u.1*Q i w.1-fderiv ℝ (fun b=>γ b i) z.1 w.1*Q i u.1) at hExt
  simp only [hγCoord] at hExt
  have hNS : extDeriv A z.1 ![u.1,w.1] = -B ![u.1,w.1] :=
    congrArg (fun W : A₂ => W ![u.1,w.1]) (hNeg z.1 hz)
  rw [hSum,←hExt,hNS]
  ring

theorem actualPeriodGaugedRealEndpoint_canonical_tensor (p : H.level c)
    (C : Opens Y) (hC : ∀ b∈C, CompactSpace (H.level b))
    {U : Set Y} (hU : IsOpen U) (hUC : U⊆C) (hUS : U⊆D.actualNearbyLevelSectionDomain p)
    (v : Y→Fin n→Y) (hV : ∀ i, ContDiffOn ℝ ∞ (fun b => v b i) U)
    (e : PartialDiffeomorph IY IY Y Y ∞) (hUE : U⊆e.source)
    (hI : ∀ b∈U, HasFDerivAt (e : Y→Y) (actualActionJacobian (v b)) b)
    (A : Y→A₁) (hA : ContDiffOn ℝ ∞ A U)
    (hNeg : ∀ b∈U, extDeriv A b = -(show A₂ from H.actualRegularSectionSymplecticPullback D p b))
    (z : Y×Y) (hz : z.1∈U) :
    (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E := Y×Y) (F := E)
        (H.actualPeriodGaugedRealEndpoint D p v (actualPhaseTranslationFromActionChart e A)) H.form.form z) =
        ∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i)
          (actualBaseActionCoordinateCLM (e : Y→Y) z.1 i) := by
  apply realTwoTensor_ext_pair (V := Y×Y)
  intro u w
  change Form.eval₂ (Form.pullback (E := Y×Y) (F := E)
    (H.actualPeriodGaugedRealEndpoint D p v (actualPhaseTranslationFromActionChart e A)) H.form.form)
    z u w = _
  rw [H.actualPeriodGaugedRealEndpoint_canonical_eval D p C hC hU hUC hUS v hV e hUE hI A hA hNeg z hz u w,
    ContinuousAlternatingMap.sum_apply]
  exact Finset.sum_congr rfl (fun i _ =>
    (realCovectorWedge_eval (actualTimeCoordinateCLM i) (actualBaseActionCoordinateCLM (e : Y→Y) z.1 i) u w).symm)

/-- The actual phase gauge is derived, not an input. After a smaller
real window of the genuine value band, the full original tensor on the
real phase cover is the signed canonical action-angle tensor. -/
theorem actual_compact_regular_band_canonical_real_phase_gauge (p : H.level c)
    (C : Opens Y) (hc : c∈C) (hC : ∀ b∈C, CompactSpace (H.level b))
    (hdim : Module.finrank ℝ E=2*n)
    (hReg : ∀ b∈C, ∀ q : H.level b, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val)) :
    ∃ r > (0:ℝ), Metric.ball c r ⊆ C ∧ Metric.ball c r ⊆ D.actualNearbyLevelSectionDomain p ∧
      ∃ v : Y→Fin n→Y, ∃ γ : Y→Y,
        (∀ i, ContDiffOn ℝ ∞ (fun b => v b i) (Metric.ball c r)) ∧
        (∀ b∈Metric.ball c r, (periodFrameCLM (v b)).IsInvertible) ∧
        (∀ b∈Metric.ball c r, ∀ (q s : H.level b) (hb : H.CompleteOnLevel b),
          q.val=D.actualNearbyLevelSection p b → s∈connectedComponent q →
          ∀ t : Y, t∈H.periodGroup hb s ↔ ∃ z : IntPeriodBlock n, t=periodFrameCLM (v b) (castBlock z)) ∧
        ContDiffOn ℝ ∞ γ (Metric.ball c r) ∧ γ c=0 ∧
        (∃ e : PartialDiffeomorph IY IY Y Y ∞, Metric.ball c r⊆e.source ∧ e.toFun=normalizedActualAction v c) ∧
        ∀ z : Y×Y, z.1∈Metric.ball c r →
          (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E := Y×Y) (F := E)
            (H.actualPeriodGaugedRealEndpoint D p v γ) H.form.form z) =
            ∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i)
              (actualBaseActionCoordinateCLM (normalizedActualAction v c) z.1 i) := by
  obtain ⟨ε,hε,v,hUC,hUS,hV,hInv,hExact,_,_,_,hI,e,hce,hEε,he,_⟩ :=
    H.actual_compact_regular_band_normalized_action_coordinates D p C hc hC hdim hReg
  let U := e.source
  obtain ⟨r,hr,hWU,hA,hA₀,hNeg⟩ :=
    H.actualRegularSection_negativeRadialPrimitive D p e.open_source hce (hEε.trans hUS)
  let B : Y→A₂ := fun b => H.actualRegularSectionSymplecticPullback D p b
  let A : Y→A₁ := actualConvexRadialOneForm (-B) c
  let V := Metric.ball c r
  let γ := actualPhaseTranslationFromActionChart e A
  have hvE : V⊆U := Metric.ball_subset_closedBall.trans hWU
  have hvε : V⊆Metric.ball c ε := hvE.trans hEε
  have hγ : ContDiffOn ℝ ∞ γ V := actualPhaseTranslationFromActionChart_smoothOn e A hvE hA
  have hγ₀ : γ c=0 := by
    funext i
    change A c ![_] = (0:ℝ)
    rw [show A c=0 from hA₀]
    rfl
  have hIe (b : Y) (hb : b∈V) : HasFDerivAt (e : Y→Y) (actualActionJacobian (v b)) b := by
    rw [he]
    exact hI b (hvε hb)
  refine ⟨r,hr,hvε.trans hUC,hvε.trans hUS,v,γ,fun i => (hV i).mono hvε,
    fun b hb => hInv b (hvε hb),fun b hb => hExact b (hvε hb),hγ,hγ₀,⟨e,hvE,he⟩,?_⟩
  intro z hz
  have h := H.actualPeriodGaugedRealEndpoint_canonical_tensor D p C hC Metric.isOpen_ball
    (hvε.trans hUC) (hvε.trans hUS) v (fun i => (hV i).mono hvε) e hvE hIe A hA hNeg z hz
  exact h.trans (congrArg (fun I : Y→Y => ∑ i : Fin n, realCovectorWedge
    (actualTimeCoordinateCLM i) (actualBaseActionCoordinateCLM I z.1 i)) he)

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.actualPeriodGaugedRealEndpoint_canonical_eval
#print axioms ActualJointHamiltonianData.actualPeriodGaugedRealEndpoint_canonical_tensor
#print axioms ActualJointHamiltonianData.actual_compact_regular_band_canonical_real_phase_gauge
end CannasHarness.Smooth.Ch18JointRegular
