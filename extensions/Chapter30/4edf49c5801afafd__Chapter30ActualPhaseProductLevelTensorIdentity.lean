import CannasHarness.Chapter30ActualPhaseProductLevelOrbitJets
import CannasHarness.Chapter30ActualNativeFiniteCoverHamiltonian

/-! The genuine product level has the literal pullback of the unit
slice form, not just pointwise equality at representatives. The
signed moment equation kills all vertical entries, and preservation
by the actual phase action transports the horizontal entries. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3250000
noncomputable section
open Function Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualProductLevelForm
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualSliceLevelAtlas
open Ch30ActualSliceReducedForm Ch30ActualPhaseTangentReduction Ch30FiniteCoverVolume Ch30ActualTopWedge

private theorem bilinear_product_vertical_annihilation
    {D K E : Type*} [AddCommGroup D] [Module ℝ D] [AddCommGroup K] [Module ℝ K]
    [AddCommGroup E] [Module ℝ E]
    (L : (D×K)→ₗ[ℝ]E) (b : LinearMap.BilinForm ℝ E) (hAlt : b.IsAlt)
    (hV : ∀ (z : D) (v : D×K),b (L (z,0)) (L v)=0) (u v : D×K) :
    b (L u) (L v)=b (L (0,u.2)) (L (0,v.2)) := by
  have hSplit (a : D×K) : L a=L (a.1,0)+L (0,a.2) := by
    have h : a=((a.1,0) : D×K)+(0,a.2) :=
      Prod.ext (add_zero a.1).symm (zero_add a.2).symm
    exact (congrArg L h).trans (map_add L (a.1,0) (0,a.2))
  have hV' : b (L (0,u.2)) (L (v.1,0))=0 := by
    rw [←hAlt.neg_eq (L (v.1,0)) (L (0,u.2)), hV v.1 (0,u.2),neg_zero]
  calc
    b (L u) (L v) = b (L (0,u.2)) (L v) := by
      rw [hSplit u,map_add,LinearMap.add_apply,hV u.1 v,zero_add]
    _ = b (L (0,u.2)) (L (0,v.2)) := by rw [hSplit v,map_add,hV',zero_add]

variable {G D B K X E N : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "IT" => 𝓘(ℝ,D×K)
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)

theorem actual_phase_product_level_native_tensor_pullback
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (f : G×X→TD) (m : X→TD) (c : TD) (hFact : f=m∘(Prod.snd : G×X→X))
    [ChartedSpace K (ActualNativeFixedLevel m c)]
    (hi : ContMDiff IK IB ∞ (Subtype.val : ActualNativeFixedLevel m c→X))
    (w : letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
         letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
         SymplecticForm E (G×X)) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
    letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    IsMomentMap Ψ w f → Ψ.IsSymplectic w →
      Form.pullback (E:=D×K) (actualPhaseProductLevelInclusion (G:=G) m c) w.form =
        Form.pullback (E:=D×K) (Prod.snd : G×ActualNativeFixedLevel m c→ActualNativeFixedLevel m c)
          (Form.pullback (E:=K) (actualFixedLevelUnit (G:=G) m c) w.form) := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
  letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  let Ψ := actualPhaseCoverSmoothAction hmul q hq
  let a := actualPhaseProductLevelInclusion (G:=G) m c
  let σ := actualFixedLevelUnit (G:=G) m c
  let s : G×ActualNativeFixedLevel m c→ActualNativeFixedLevel m c := Prod.snd
  change IsMomentMap Ψ w f → Ψ.IsSymplectic w →
    Form.pullback (E:=D×K) a w.form=Form.pullback (E:=D×K) s (Form.pullback (E:=K) σ w.form)
  intro hHam hPres
  funext t
  let p := a t
  let L : (D×K)→L[ℝ]E := mfderiv IT IE a t
  let b := actualNativePhaseTwoBilinear w p
  have hJ (v : D×K) : actualNativePhaseMomentJet (E:=E) f p (L v)=0 :=
    DFunLike.congr_fun (actual_product_level_inclusion_jet_in_moment_kernel q hq f m c hFact hi hHam.smooth t) v
  have hV (z : D) (v : D×K) : b (L (z,0)) (L v)=0 := by
    obtain ⟨u,hu⟩ := actual_phase_product_level_vertical_is_orbit hmul q hq m c hi t.1 t.2 z
    change actualNativePhaseTwoBilinear w p (L (z,0)) (L v)=0
    have he : actualNativePhaseOrbitJet Ψ p u=L (z,0) := hu
    rw [←he,←actual_native_phase_signed_moment_jet Ψ w f hHam p u (L v),hJ,zero_apply]
  have hAlt : b.IsAlt := actual_alternating_two_bilin_isAlt (w.form p).toAlternatingMap
  let J : K→L[ℝ]E := mfderiv IK IE σ t.2
  let Q : E→L[ℝ]E := mfderiv IE IE (Ψ.action t.1) (σ t.2)
  have hP : Ψ.action t.1 (σ t.2)=p := Prod.ext (mul_one t.1) rfl
  have hH (v : K) : L (0,v)=Q (J v) :=
    actual_phase_product_level_horizontal_is_anchor_translate hmul q hq m c hi t.1 t.2 v
  have hEval (u v : D×K) :
      Form.eval₂ (Form.pullback (E:=D×K) a w.form) t u v =
        Form.eval₂ (Form.pullback (E:=D×K) s (Form.pullback (E:=K) σ w.form)) t u v := by
    rw [actual_cover_native_form_pullback_eval₂ a w.form t u v,
      actual_cover_native_form_pullback_eval₂ s (Form.pullback (E:=K) σ w.form) t u v,
      actual_phase_product_level_snd_jet m c t]
    change b (L u) (L v)=Form.eval₂ (Form.pullback (E:=K) σ w.form) t.2 u.2 v.2
    have hB : b (L u) (L v)=b (L (0,u.2)) (L (0,v.2)) :=
      bilinear_product_vertical_annihilation L.toLinearMap b hAlt hV u v
    refine hB.trans ?_
    change Form.eval₂ w.form p (L (0,u.2)) (L (0,v.2))=
      Form.eval₂ (Form.pullback (E:=K) σ w.form) t.2 u.2 v.2
    have hSlot := congrArg₂ (fun r s : E=>Form.eval₂ w.form p r s) (hH u.2) (hH v.2)
    have hPt := congrArg (fun y : G×X=>Form.eval₂ w.form y (Q (J u.2)) (Q (J v.2))) hP.symm
    have hAction := actual_cover_native_form_pullback_eval₂ (Ψ.action t.1) w.form (σ t.2) (J u.2) (J v.2)
    have hInvariant := congrArg (fun η : Form E (G×X) 2=>Form.eval₂ η (σ t.2) (J u.2) (J v.2)) (hPres t.1)
    have hUnit := actual_cover_native_form_pullback_eval₂ σ w.form t.2 u.2 v.2
    exact hSlot.trans (hPt.trans (hAction.symm.trans (hInvariant.trans hUnit.symm)))
  apply ContinuousAlternatingMap.ext
  intro z
  have hZ : z=![z 0,z 1] := by funext i; fin_cases i <;> rfl
  exact (congrArg (Form.pullback (E:=D×K) a w.form t) hZ).trans
    ((hEval (z 0) (z 1)).trans
      (congrArg (Form.pullback (E:=D×K) s (Form.pullback (E:=K) σ w.form) t) hZ.symm))

#print axioms actual_phase_product_level_native_tensor_pullback
end CannasHarness.Smooth.Ch30ActualProductLevelForm
