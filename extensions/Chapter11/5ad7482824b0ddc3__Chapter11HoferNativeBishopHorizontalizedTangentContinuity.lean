import CannasHarness.Chapter11HoferNativeActualCylindricalJSmooth
import CannasHarness.Chapter11HoferNativeBubbleCRClosure

/-! The smooth original horizontal action, not an unjustified
smoothness assumption on an arbitrary extension of J, supplies
the continuous total tangent action needed for the genuine orbit
theorem. The extension used here agrees literally with the
original J on every actual contact vector. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20200000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

def nativeBishopHorizontalizedJ
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E) (p : M) : E→L[ℝ]E :=
  (J p).comp (reebProjection α R p)

theorem native_bishop_horizontalized_J_same_on_contact
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (p : M) (w : E) (h : Form.eval₁ α p w=0) :
    nativeBishopHorizontalizedJ α R J p w=J p w := by
  change J p (reebProjection α R p w)=J p w
  rw [reebProjection_apply,h,zero_smul,sub_zero]

theorem native_bishop_horizontalized_preserves_actual_CR
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E) (u : P→M) (a : P→ℝ) (z : P)
    (h : CylindricalCRAt α R (J (u z)) u a z) :
    CylindricalCRAt α R (nativeBishopHorizontalizedJ α R J (u z)) u a z := by
  refine ⟨h.real_s,h.real_t,?_⟩
  rw [native_bishop_horizontalized_J_same_on_contact α R J _ _
    (reebProjection_in_contact_plane α R hR _ _)]
  exact h.horizontal_t

theorem native_bishop_actual_horizontalized_total_J_continuous
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (hJs : ∀ p : M,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α R J p) (extChartAt IE p).target) :
    Continuous (fun w : TB=>(⟨w.proj,nativeBishopHorizontalizedJ α R J w.proj w.2⟩ : TB)) := by
  apply continuous_iff_continuousAt.mpr
  intro w₀
  let p := w₀.proj
  let c := extChartAt IE p
  let e := trivializationAt E (TangentSpace IE) p
  let U := {w : TB | w.proj∈(chartAt E p).source}
  let F : TB→TB := fun w=>⟨w.proj,nativeBishopHorizontalizedJ α R J w.proj w.2⟩
  let A := nativeHoferChartHorizontalAction α R J p
  have hp : Continuous (fun w : TB=>w.proj) := FiberBundle.continuous_proj E (TangentSpace IE)
  have hU : IsOpen U := (chartAt E p).open_source.preimage hp
  have hw₀ : w₀∈U := mem_chart_source E p
  have hSrc (w : TB) (hw : w∈U) : w.proj∈c.source := by
    change w.proj∈(chartAt E p).source at hw
    simpa [c] using hw
  have hc : ContinuousOn (fun w : TB=>c w.proj) U :=
    (continuousOn_extChartAt (I:=IE) p).comp hp.continuousOn hSrc
  have hA : ContinuousOn (fun w : TB=>A (c w.proj)) U :=
    (hJs p).continuousOn.comp hc (fun w hw=>c.map_source (hSrc w hw))
  have he : ContinuousOn (fun w : TB=>(e w).2) U := by
    refine e.continuousOn.snd.mono ?_
    intro w hw
    change w∈(trivializationAt E (TangentSpace IE) p).source
    rw [TangentBundle.trivializationAt_source (I:=IE) p]
    exact hw
  have hEv : ContinuousOn (fun w : TB=>A (c w.proj) (e w).2) U := hA.clm_apply he
  have hEq (w : TB) (hw : w∈U) : (e (F w)).2=A (c w.proj) (e w).2 := by
    let D := nativeHoferTargetDChart (E:=E) p w.proj
    have hD : D.IsInvertible := isInvertible_mfderiv_extChartAt (hSrc w hw)
    have hDer : D=(show E→L[ℝ]E from mfderiv IE IE (chartAt E p) w.proj) :=
      (hasMFDerivAt_extChartAt (I:=IE) (show w.proj∈(chartAt E p).source from hw)).mfderiv
    have hVec (q : E) : (e (⟨w.proj,q⟩ : TB)).2=D q := by
      rw [hDer]
      have hDchart := (mdifferentiable_chart (I:=IE) p).mdifferentiableAt
        (show w.proj∈(chartAt E p).source from hw)
      rw [TangentBundle.trivializationAt_apply,mfderiv,if_pos hDchart]
      rfl
    have hP : (extChartAt IE p).symm (c w.proj)=w.proj := c.left_inv (hSrc w hw)
    have hAction : A (c w.proj) (e w).2=
        D (J w.proj (reebProjection α R w.proj (D.inverse (e w).2))) := by
      simpa only [hP] using
        actual_native_hofer_same_horizontal_action_formula α R J p (c w.proj) (e w).2
          (c.map_source (hSrc w hw))
    change (e (⟨w.proj,nativeBishopHorizontalizedJ α R J w.proj w.2⟩ : TB)).2=
      A (c w.proj) (e (⟨w.proj,w.2⟩ : TB)).2
    rw [hAction,hVec,hVec,hD.inverse_apply_self]
    rfl
  change ContinuousAt F w₀
  refine (FiberBundle.continuousAt_totalSpace E F).mpr ⟨hp.continuousAt,?_⟩
  have hh := (hEv w₀ hw₀).continuousAt (hU.mem_nhds hw₀)
  exact hh.congr_of_eventuallyEq (Filter.Eventually.mono (hU.mem_nhds hw₀) hEq)

#print axioms native_bishop_horizontalized_J_same_on_contact
#print axioms native_bishop_horizontalized_preserves_actual_CR
#print axioms native_bishop_actual_horizontalized_total_J_continuous
end CannasHarness.Smooth.Ch11HoferNativeBubble
