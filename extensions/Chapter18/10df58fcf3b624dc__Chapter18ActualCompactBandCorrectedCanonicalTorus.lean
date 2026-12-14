import CannasHarness.Chapter18ActualCompactBandCanonicalRealPhaseGauge
import CannasHarness.Chapter18ActualCompactBandTrueTorusDescent

/-! The corrected compact-band action-angle chart is the genuine
standard torus descent of the actual rephased Hamiltonian endpoint.
The real shift preserves the actual selected components and integer
equivalence; its verified canonical form transfers through the same
standard phase covering. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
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

def actualOpenBandRealPhaseShift (γ : Y→Y) {U : Set Y} (hU : IsOpen U)
    (hγ : ContDiffOn ℝ ∞ γ U) : PartialDiffeomorph IYY IYY (Y×Y) (Y×Y) ∞ := by
  let W : Set (Y×Y) := Prod.fst ⁻¹' U
  have hW : IsOpen W := hU.preimage continuous_fst
  have hSm (g : Y→Y) (hg : ContDiffOn ℝ ∞ g U) :
      ContMDiffOn IYY IYY ∞ (actualBaseTimeShift g) W := by
    apply contMDiffOn_iff_contDiffOn.mpr
    have h₁ : ContDiffOn ℝ ∞ (Prod.fst : Y×Y→Y) W :=
      (ContinuousLinearMap.fst ℝ Y Y).contDiff.contDiffOn
    have h₂ : ContDiffOn ℝ ∞ (Prod.snd : Y×Y→Y) W :=
      (ContinuousLinearMap.snd ℝ Y Y).contDiff.contDiffOn
    exact h₁.prodMk (h₂.add (hg.comp h₁ (fun _ hx => hx)))
  exact
    { toPartialEquiv :=
        { toFun := actualBaseTimeShift γ
          invFun := actualBaseTimeShift (-γ)
          source := W
          target := W
          map_source' := fun _ hx => hx
          map_target' := fun _ hx => hx
          left_inv' := by
            intro z _
            apply Prod.ext
            · rfl
            · change z.2+γ z.1 + -γ z.1=z.2
              rw [add_neg_cancel_right]
          right_inv' := by
            intro z _
            apply Prod.ext
            · rfl
            · change z.2 + -γ z.1 + γ z.1=z.2
              rw [neg_add_cancel_right] }
      open_source := hW
      open_target := hW
      contMDiffOn_toFun := hSm γ hγ
      contMDiffOn_invFun := hSm (-γ) hγ.neg }

private theorem actualStandardPhaseCover_shift_fibers (γ : Y→Y) (x y : Y×Y) :
    actualStandardPeriodPhaseCover (actualBaseTimeShift γ x)=
        actualStandardPeriodPhaseCover (actualBaseTimeShift γ y) ↔
      actualStandardPeriodPhaseCover x=actualStandardPeriodPhaseCover y := by
  rw [actualStandardPeriodPhaseCover_fibers,actualStandardPeriodPhaseCover_fibers]
  change (x.1=y.1 ∧ ∃ k : IntPeriodBlock n, x.2+γ x.1-(y.2+γ y.1)=castBlock k) ↔
    (x.1=y.1 ∧ ∃ k : IntPeriodBlock n,x.2-y.2=castBlock k)
  exact ⟨fun ⟨h,k,hk⟩ => ⟨h,k,by rwa [h,add_sub_add_right_eq_sub] at hk⟩,
    fun ⟨h,k,hk⟩ => ⟨h,k,by rwa [h,add_sub_add_right_eq_sub]⟩⟩

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)
variable {c : Fin n → ℝ}
variable (D : JointRegularAtlasData (E := E) (Fin n → ℝ) (actualJointIntegralMap H.f) c)

/-- Genuine standard torus action-angle chart with canonical symplectic
pullback on its true angular cover, in the corrected compact-band case.
The original hypotheses of an unrestricted theorem are not asserted. -/
theorem actual_compact_regular_band_canonical_torus_action_angle (p : H.level c)
    (C : Opens Y) (hc : c∈C) (hC : ∀ b∈C, CompactSpace (H.level b))
    (hdim : Module.finrank ℝ E=2*n)
    (hReg : ∀ b∈C, ∀ q : H.level b, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val)) :
    letI := standardCircleProductChartedSpace (Fin n)
    letI : ChartedSpace K T := prodChartedSpace Y Y (CircleProductModel (Fin n)) (Fin n→Circle)
    ∃ ε > (0:ℝ), Metric.ball c ε⊆C ∧ Metric.ball c ε⊆D.actualNearbyLevelSectionDomain p ∧
      ∃ v : Y→Fin n→Y, ∃ γ : Y→Y,
        ContDiffOn ℝ ∞ γ (Metric.ball c ε) ∧ γ c=0 ∧
        (∃ a : PartialDiffeomorph IY IY Y Y ∞,
          Metric.ball c ε⊆a.source ∧ a.toFun=normalizedActualAction v c) ∧
        ∃ e : PartialDiffeomorph IT IM T M ∞,
          e.source=Prod.fst⁻¹' Metric.ball c ε ∧
          e.target=H.actualSelectedConnectedLevelBand D p (Metric.ball c ε) ∧
          (∀ z : Y×Y, z.1∈Metric.ball c ε →
            e (actualStandardPeriodPhaseCover z)=H.actualPeriodGaugedRealEndpoint D p v γ z) ∧
          ∀ z : Y×Y, z.1∈Metric.ball c ε →
            (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from
              Form.pullback (E := Y×Y) (F := K) actualStandardPeriodPhaseCover
                  (Form.pullback (E := K) (F := E) e H.form.form) z) =
              ∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i)
                (actualBaseActionCoordinateCLM (normalizedActualAction v c) z.1 i) := by
  letI := standardCircleProductChartedSpace (Fin n)
  letI : ChartedSpace K T := prodChartedSpace Y Y (CircleProductModel (Fin n)) (Fin n→Circle)
  obtain ⟨ε,hε,hUC,hUS,v,γ,hV,hInv,hExact,hγ,hγc,heI,hTensor⟩ :=
    H.actual_compact_regular_band_canonical_real_phase_gauge D p C hc hC hdim hReg
  let U := Metric.ball c ε
  let W : Set (Y×Y) := Prod.fst⁻¹' U
  let Tγ := actualOpenBandRealPhaseShift γ Metric.isOpen_ball hγ
  let G := H.actualPeriodAngleEndpoint D p v
  let F := H.actualPeriodGaugedRealEndpoint D p v γ
  let P : Y×Y→T := actualStandardPeriodPhaseCover
  have hF : F=G ∘ Tγ := rfl
  have hTγ (z : Y×Y) (hz : z.1∈U) : (Tγ z).1∈U := hz
  have hLG := H.actualPeriodAngleEndpoint_localDiffeomorph_on_band D p C hC Metric.isOpen_ball
    hUC hUS hdim v hV hInv
  have hLF (z : Y×Y) (hz : z.1∈U) : IsLocalDiffeomorphAt IYY IM ∞ F z := by
    rw [hF]
    exact IsLocalDiffeomorphAt.comp («K» := IM) («P» := M)
      (Tγ.isLocalDiffeomorphAt IYY IYY ∞ (show z∈Tγ.source from hz)) (hLG (Tγ z) (hTγ z hz))
  have hKer := H.actualPeriodAngleEndpoint_eq_iff_integral_diff D p C hC hUC hUS hdim hReg v hInv hExact
  have hRel (z w : Y×Y) (hz : z.1∈U) (hw : w.1∈U) : F z=F w ↔ P z=P w := by
    change G (Tγ z)=G (Tγ w) ↔ _
    exact ((hKer (Tγ z) (Tγ w) (hTγ z hz) (hTγ w hw)).trans
      (actualStandardPeriodPhaseCover_fibers (Tγ z) (Tγ w)).symm).trans
      (actualStandardPhaseCover_shift_fibers γ z w)
  have hTW : Tγ '' W=W := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hz
      exact ⟨Tγ.invFun z,Tγ.map_target hz,Tγ.right_inv hz⟩
  have hBranch : F '' W=H.actualSelectedConnectedLevelBand D p U := by
    calc
      F '' W = G '' (Tγ '' W) := (Set.image_image G (Tγ : Y×Y→Y×Y) W).symm
      _ = _ := by
        rw [hTW]
        exact H.actualPeriodAngleEndpoint_image_eq_selected_component_band D p C hC hUC hUS hdim hReg v hInv
  obtain ⟨e,heS,heT,heF⟩ := actualStandardPeriodPhaseCover_smooth_descent F Metric.isOpen_ball hLF hRel
  refine ⟨ε,hε,hUC,hUS,v,γ,hγ,hγc,heI,e,heS,heT.trans hBranch,heF,?_⟩
  intro z hz
  have hMod : IK=IT := modelWithCornersSelf_prod
  have hp : MDifferentiableAt IYY IK P z := by
    rw [hMod]
    exact actualStandardPeriodPhaseCover_contMDiff.mdifferentiableAt (by simp)
  have hzP : P z∈e.source := by rw [heS]; exact hz
  have hd : MDifferentiableAt IK IM e (P z) := by
    rw [hMod]
    exact (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hzP)).mdifferentiableAt (by simp)
  have hW : IsOpen W := Metric.isOpen_ball.preimage continuous_fst
  have hEq : (e : T→M) ∘ P =ᶠ[𝓝 z] F :=
    Filter.eventuallyEq_of_mem (hW.mem_nhds hz) (fun x hx => heF x hx)
  have hChain := actualCompactPeriod_pullback_chain_at (E := Y×Y) (F := K) (G := E) P e H.form.form z hp hd
  exact hChain.symm.trans ((actualCompactPeriod_pullback_germ (E := Y×Y) (F := E) z hEq H.form.form).trans
    (hTensor z hz))

end ActualJointHamiltonianData

#print axioms actualOpenBandRealPhaseShift
#print axioms ActualJointHamiltonianData.actual_compact_regular_band_canonical_torus_action_angle
end CannasHarness.Smooth.Ch18JointRegular
