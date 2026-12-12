import CannasHarness.Chapter30ActualLiteralPhaseProductLevel
import CannasHarness.Chapter30ActualNativeFiniteCoverHamiltonian

/-! The two true phase sections give the same physical map when
related by a deck element. The already verified product pullback,
not an assumed quotient form, therefore implies preservation of
the same slice form by the actual level transformation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2950000
noncomputable section
open Function Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction
open Ch30ActualSliceLevelAtlas Ch30ActualProductLevelForm Ch30FiniteCoverVolume

variable {G D K E X M Y : Type*} [One G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IK" => 𝓘(ℝ,K)
local notation "IT" => 𝓘(ℝ,D×K)
local notation "IE" => 𝓘(ℝ,E)

private theorem actual_fixed_level_pullback_id
    (m : X→Y) (c : Y) [ChartedSpace K (ActualNativeFixedLevel m c)]
    (β : Form K (ActualNativeFixedLevel m c) 2) :
    Form.pullback (id : ActualNativeFixedLevel m c→ActualNativeFixedLevel m c) β=β := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  change β x ((mfderiv IK IK (id : ActualNativeFixedLevel m c→ActualNativeFixedLevel m c) x : K→L[ℝ]K)∘v)
    =β x v
  rw [mfderiv_id]
  rfl

omit [One G] in
theorem actual_native_level_phase_section_smooth
    (m : X→Y) (c : Y) [ChartedSpace K (ActualNativeFixedLevel m c)]
    (g : G) (d : ActualNativeFixedLevel m c→ActualNativeFixedLevel m c)
    (hd : ContMDiff IK IK ∞ d) :
    letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
    ContMDiff IK IT ∞ (fun x : ActualNativeFixedLevel m c=>(g,d x)) := by
  letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
  rw [modelWithCornersSelf_prod]
  exact contMDiff_const.prodMk hd

theorem actual_product_level_same_phase_map_preserves_slice_form
    (m : X→Y) (c : Y) [ChartedSpace K (ActualNativeFixedLevel m c)]
    (η₀ : Form E M 2) (β : Form K (ActualNativeFixedLevel m c) 2)
    (b : G×ActualNativeFixedLevel m c→M)
    (hb : letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c; ContMDiff IT IE ∞ b)
    (hProd : letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
      Form.pullback (E:=D×K) b η₀ =
        Form.pullback (E:=D×K) (Prod.snd : G×ActualNativeFixedLevel m c→ActualNativeFixedLevel m c) β)
    (g : G) (d : ActualNativeFixedLevel m c→ActualNativeFixedLevel m c)
    (hd : ContMDiff IK IK ∞ d)
    (hEq : ∀ x,b (g,d x)=b (1,x)) :
    Form.pullback d β=β := by
  letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
  let i : ActualNativeFixedLevel m c→G×ActualNativeFixedLevel m c := fun x=>(1,x)
  let j : ActualNativeFixedLevel m c→G×ActualNativeFixedLevel m c := fun x=>(g,d x)
  let s : G×ActualNativeFixedLevel m c→ActualNativeFixedLevel m c := Prod.snd
  have hi : ContMDiff IK IT ∞ i :=
    actual_native_level_phase_section_smooth m c (1:G) id contMDiff_id
  have hj : ContMDiff IK IT ∞ j := actual_native_level_phase_section_smooth m c g d hd
  have hs : ContMDiff IT IK ∞ s := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have he : b∘j=b∘i := funext hEq
  calc
    Form.pullback d β=Form.pullback (E:=K) j (Form.pullback (E:=D×K) s β) :=
      actual_native_cover_form_pullback_comp j s hj hs β
    _=Form.pullback (E:=K) j (Form.pullback (E:=D×K) b η₀) :=
      congrArg (fun η : Form (D×K) (G×ActualNativeFixedLevel m c) 2=>Form.pullback (E:=K) j η) hProd.symm
    _=Form.pullback (E:=K) (b∘j) η₀ :=
      (actual_native_cover_form_pullback_comp j b hj hb η₀).symm
    _=Form.pullback (E:=K) (b∘i) η₀ :=
      congrArg (fun y : ActualNativeFixedLevel m c→M=>Form.pullback (E:=K) y η₀) he
    _=Form.pullback (E:=K) i (Form.pullback (E:=D×K) b η₀) :=
      actual_native_cover_form_pullback_comp i b hi hb η₀
    _=Form.pullback (E:=K) i (Form.pullback (E:=D×K) s β) :=
      congrArg (fun η : Form (D×K) (G×ActualNativeFixedLevel m c) 2=>Form.pullback (E:=K) i η) hProd
    _=Form.pullback (E:=K) (id : ActualNativeFixedLevel m c→ActualNativeFixedLevel m c) β :=
      (actual_native_cover_form_pullback_comp i s hi hs β).symm
    _=β := actual_fixed_level_pullback_id m c β

#print axioms actual_native_level_phase_section_smooth
#print axioms actual_product_level_same_phase_map_preserves_slice_form
end CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction
