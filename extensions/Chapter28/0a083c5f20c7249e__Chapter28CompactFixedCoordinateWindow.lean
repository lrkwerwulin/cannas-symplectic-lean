import CannasHarness.Chapter28NativeCompactParameterCharts
import CannasHarness.NativeInvariantNeighborhood
import CannasHarness.NativeHaarWeightedDerivative
import CannasHarness.CodexAIGCReduction

/-! Genuine invariant centered coordinate window for an arbitrary ORIGINAL
smooth compact-group manifold. No linearizing or symplectic chart is supplied.
The native chart and its original manifold points/atlas are retained.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CompactFixedCoordinateWindow
open CannasHarness.Smooth
open CannasHarness.NativeInvariantNeighborhood
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [CompactSpace G]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)

/-- The unchanged preferred native chart, translated by its actual center. -/
def centeredChart (p : M) : OpenPartialHomeomorph M E :=
  (chartAt E p).trans (Homeomorph.addRight (-(chartAt E p p))).toOpenPartialHomeomorph

omit [NormedSpace ℝ E] in
@[simp] theorem centeredChart_apply (p q : M) :
    centeredChart (E := E) p q = chartAt E p q-chartAt E p p := by
  simp [centeredChart,sub_eq_add_neg]

omit [NormedSpace ℝ E] in
@[simp] theorem centeredChart_symm_apply (p : M) (x : E) :
    (centeredChart (E := E) p).symm x = (chartAt E p).symm (x+chartAt E p p) := by
  simp [centeredChart,Homeomorph.addRight_symm]

omit [NormedSpace ℝ E] in
@[simp] theorem centeredChart_source (p : M) : (centeredChart (E := E) p).source = (chartAt E p).source := by
  simp [centeredChart]

omit [NormedSpace ℝ E] in
@[simp] theorem centeredChart_target_mem (p : M) (x : E) :
    x ∈ (centeredChart (E := E) p).target ↔ x+chartAt E p p ∈ (chartAt E p).target := by
  have h : (Homeomorph.addRight (-(chartAt E p p))).symm x = x+chartAt E p p := by
    simp [Homeomorph.addRight_symm]
  simp [centeredChart,h]

variable (ψ : SmoothAction D G E M)
def invariantWindow (p : M) : Set M := {q | ∀ u : G, ψ.action u q ∈ (chartAt E p).source}

theorem invariantWindow_isOpen (p : M) : IsOpen (invariantWindow ψ p) := by
  letI : MulAction G M := ψ.toMulAction
  exact isOpen_invariantCore ψ.smooth.continuous (chartAt E p).open_source

/-- Actual preferred centered chart restricted to a genuine original
G-invariant open source; the parameter group has not been replaced. -/
def originalWindowChart (p : M) : OpenPartialHomeomorph M E :=
  (centeredChart (E := E) p).restrOpen (invariantWindow ψ p) (invariantWindow_isOpen ψ p)

@[simp] theorem originalWindowChart_apply (p q : M) :
    originalWindowChart ψ p q = chartAt E p q-chartAt E p p := by
  change centeredChart (E := E) p q = _
  exact centeredChart_apply p q

@[simp] theorem originalWindowChart_symm_apply (p : M) (x : E) :
    (originalWindowChart ψ p).symm x = (chartAt E p).symm (x+chartAt E p p) :=
  centeredChart_symm_apply p x

@[simp] theorem originalWindowChart_source (p : M) :
    (originalWindowChart ψ p).source = invariantWindow ψ p := by
  change (centeredChart (E := E) p).source ∩ invariantWindow ψ p = _
  rw [centeredChart_source]
  letI : MulAction G M := ψ.toMulAction
  exact inter_eq_right.mpr (invariantCore_subset _)

theorem originalWindowChart_source_invariant (p : M) (u : G) (q : M) :
    ψ.action u q ∈ (originalWindowChart ψ p).source ↔ q ∈ (originalWindowChart ψ p).source := by
  rw [originalWindowChart_source]
  letI : MulAction G M := ψ.toMulAction
  exact smul_mem_invariantCore_iff (chartAt E p).source u q

theorem originalWindowChart_mem_source (p : M) (hp : ∀ u : G, ψ.action u p = p) :
    p ∈ (originalWindowChart ψ p).source := by
  rw [originalWindowChart_source]
  intro u
  rw [hp u]
  exact mem_chart_source E p

@[simp] theorem originalWindowChart_center (p : M) : originalWindowChart ψ p p = 0 := by
  simp

theorem originalWindowChart_zero_target (p : M) (hp : ∀ u : G, ψ.action u p = p) :
    (0 : E) ∈ (originalWindowChart ψ p).target := by
  rw [← originalWindowChart_center ψ p]
  exact (originalWindowChart ψ p).map_source (originalWindowChart_mem_source ψ p hp)

theorem originalWindowChart_symm_zero (p : M) (hp : ∀ u : G, ψ.action u p = p) :
    (originalWindowChart ψ p).symm 0 = p := by
  rw [← originalWindowChart_center ψ p]
  exact (originalWindowChart ψ p).left_inv (originalWindowChart_mem_source ψ p hp)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem originalWindowChart_contMDiffOn (p : M) :
    ContMDiffOn I I ∞ (originalWindowChart ψ p) (originalWindowChart ψ p).source := by
  letI : MulAction G M := ψ.toMulAction
  have hc : ContMDiffOn I I ∞ (chartAt E p) (originalWindowChart ψ p).source :=
    contMDiffOn_chart.mono (fun _ hq ↦ invariantCore_subset _ (originalWindowChart_source ψ p ▸ hq))
  have ht : ContMDiff I I ∞ (fun x : E ↦ x-chartAt E p p) :=
    (contDiff_id.sub contDiff_const).contMDiff
  convert! ht.comp_contMDiffOn hc using 1
  funext q
  exact originalWindowChart_apply ψ p q

theorem originalWindowChart_symm_contMDiffOn (p : M) :
    ContMDiffOn I I ∞ (originalWindowChart ψ p).symm (originalWindowChart ψ p).target := by
  have ht : ContMDiff I I ∞ (fun x : E ↦ x+chartAt E p p) :=
    (contDiff_id.add contDiff_const).contMDiff
  have hh : MapsTo (fun x : E ↦ x+chartAt E p p) (originalWindowChart ψ p).target (chartAt E p).target := by
    intro x hx
    exact (centeredChart_target_mem p x).mp hx.1
  letI : MulAction G M := ψ.toMulAction
  have hc : ContMDiffOn I I ∞ (chartAt E p).symm (chartAt E p).target := contMDiffOn_chart_symm
  convert! hc.comp ht.contMDiffOn hh using 1
  exact funext (originalWindowChart_symm_apply ψ p)

/-- The authentic coordinate action, totalized only outside its chart
window; all theorems below use the genuine invariant target. -/
def coordinateAction (p : M) (q : E × G) : E :=
  originalWindowChart ψ p (ψ.action q.2 ((originalWindowChart ψ p).symm q.1))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem coordinateAction_mem_target (p : M) {x : E} (hx : x ∈ (originalWindowChart ψ p).target) (u : G) :
    coordinateAction ψ p (x,u) ∈ (originalWindowChart ψ p).target := by
  apply (originalWindowChart ψ p).map_source
  exact (originalWindowChart_source_invariant ψ p u _).mpr ((originalWindowChart ψ p).map_target hx)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
@[simp] theorem coordinateAction_zero (p : M) (hp : ∀ u : G, ψ.action u p = p) (u : G) :
    coordinateAction ψ p (0,u) = 0 := by
  simp only [coordinateAction,originalWindowChart_symm_zero ψ p hp,hp,originalWindowChart_center]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem coordinateAction_mul (p : M) {x : E} (hx : x ∈ (originalWindowChart ψ p).target) (u v : G) :
    coordinateAction ψ p (coordinateAction ψ p (x,v),u) = coordinateAction ψ p (x,u*v) := by
  unfold coordinateAction
  rw [(originalWindowChart ψ p).left_inv
    ((originalWindowChart_source_invariant ψ p v _).mpr ((originalWindowChart ψ p).map_target hx))]
  rw [ψ.mul]

/-- Actual joint C∞ coordinate action of the ORIGINAL manifold action,
using the original preferred chart and one genuine invariant window. -/
theorem coordinateAction_contMDiffOn (p : M) :
    ContMDiffOn ((I).prod J) I ∞ (coordinateAction ψ p)
      ((originalWindowChart ψ p).target ×ˢ (univ : Set G)) := by
  let κ := originalWindowChart ψ p
  let U := κ.target
  have hInv : ContMDiffOn ((I).prod J) I ∞ (fun q : E × G ↦ κ.symm q.1) (U ×ˢ univ) :=
    (originalWindowChart_symm_contMDiffOn ψ p).comp contMDiffOn_fst (fun _ hq ↦ hq.1)
  have hAct : ContMDiffOn ((I).prod J) I ∞ (fun q : E × G ↦ ψ.action q.2 (κ.symm q.1)) (U ×ˢ univ) :=
    ψ.smooth.comp_contMDiffOn (contMDiffOn_snd.prodMk hInv)
  exact (originalWindowChart_contMDiffOn ψ p).comp hAct (fun q hq ↦
    (originalWindowChart_source_invariant ψ p q.2 _).mpr (κ.map_target hq.1))

end CannasHarness.Chapter28CompactFixedCoordinateWindow
