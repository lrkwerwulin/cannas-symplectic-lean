import CannasHarness.Chapter28RestrictedNativeParameterCharts
import CannasHarness.Chapter28CompactFixedCoordinateWindow

/-! Arbitrary original orbit point, possibly NONFIXED by G. The actual
compact stabilizer gets one invariant preferred coordinate window.
Smoothness is proved in AMBIENT G before continuous restriction to H;
no Lie atlas on H and no fixed-point assumption for all G is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStabilizerCoordinateWindow
open CannasHarness.Smooth
open CannasHarness.Chapter28CompactFixedCoordinateWindow
open CannasHarness.Chapter28RestrictedNativeParameterCharts
open CannasHarness.Chapter28CompactSmoothParameterAverage
open CannasHarness.NativeInvariantNeighborhood
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)
variable (ψ : SmoothAction D G E M) (p : M)

/-- Native actual closed stabilizer, with its induced topology unchanged. -/
instance actualStabilizer_compact : CompactSpace ↥(ψ.stabilizer p) := by
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_eq (ψ.smooth.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const).isCompact

instance actualStabilizerAction : MulAction ↥(ψ.stabilizer p) M where
  smul := fun h q ↦ ψ.action h.val q
  one_smul := ψ.one
  mul_smul := fun h k q ↦ ψ.mul h.val k.val q

/-- Actual H-invariant domain inside the original preferred chart. -/
def stabilizerWindow : Set M :=
  {q | ∀ h : ↥(ψ.stabilizer p), ψ.action h.val q ∈ (chartAt E p).source}

theorem stabilizerWindow_isOpen : IsOpen (stabilizerWindow ψ p) := by
  let H := ↥(ψ.stabilizer p)
  have hc : Continuous (fun q : H × M ↦ ψ.action q.1.val q.2) :=
    ψ.smooth.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact isOpen_invariantCore (G := H) hc (chartAt E p).open_source

omit [CompactSpace G] [T2Space M] in
theorem stabilizerWindow_subset : stabilizerWindow ψ p ⊆ (chartAt E p).source := by
  intro q hq
  have hh := hq (1 : ↥(ψ.stabilizer p))
  simpa only [Subgroup.coe_one,ψ.one] using hh

def stabilizerWindowChart : OpenPartialHomeomorph M E :=
  (centeredChart (E := E) p).restrOpen (stabilizerWindow ψ p) (stabilizerWindow_isOpen ψ p)

@[simp] theorem stabilizerWindowChart_apply (q : M) :
    stabilizerWindowChart ψ p q = chartAt E p q-chartAt E p p := centeredChart_apply p q

@[simp] theorem stabilizerWindowChart_symm_apply (x : E) :
    (stabilizerWindowChart ψ p).symm x = (chartAt E p).symm (x+chartAt E p p) := centeredChart_symm_apply p x

@[simp] theorem stabilizerWindowChart_source :
    (stabilizerWindowChart ψ p).source = stabilizerWindow ψ p := by
  change (centeredChart (E := E) p).source ∩ stabilizerWindow ψ p = _
  rw [centeredChart_source]
  exact inter_eq_right.mpr (stabilizerWindow_subset ψ p)

theorem stabilizerWindowChart_source_invariant (h : ↥(ψ.stabilizer p)) (q : M) :
    ψ.action h.val q ∈ (stabilizerWindowChart ψ p).source ↔ q ∈ (stabilizerWindowChart ψ p).source := by
  rw [stabilizerWindowChart_source]
  exact smul_mem_invariantCore_iff (G := ↥(ψ.stabilizer p)) (chartAt E p).source h q

theorem stabilizerWindowChart_mem_source : p ∈ (stabilizerWindowChart ψ p).source := by
  rw [stabilizerWindowChart_source]
  intro h
  rw [h.property]
  exact mem_chart_source E p

@[simp] theorem stabilizerWindowChart_center : stabilizerWindowChart ψ p p = 0 := by simp

theorem stabilizerWindowChart_zero_target : (0 : E) ∈ (stabilizerWindowChart ψ p).target := by
  rw [← stabilizerWindowChart_center ψ p]
  exact (stabilizerWindowChart ψ p).map_source (stabilizerWindowChart_mem_source ψ p)

@[simp] theorem stabilizerWindowChart_symm_zero : (stabilizerWindowChart ψ p).symm 0 = p := by
  rw [← stabilizerWindowChart_center ψ p]
  exact (stabilizerWindowChart ψ p).left_inv (stabilizerWindowChart_mem_source ψ p)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem stabilizerWindowChart_smooth :
    ContMDiffOn I I ∞ (stabilizerWindowChart ψ p) (stabilizerWindowChart ψ p).source := by
  have hc : ContMDiffOn I I ∞ (chartAt E p) (stabilizerWindowChart ψ p).source :=
    contMDiffOn_chart.mono (fun q hq ↦ stabilizerWindow_subset ψ p (stabilizerWindowChart_source ψ p ▸ hq))
  have ht : ContMDiff I I ∞ (fun x : E ↦ x-chartAt E p p) := (contDiff_id.sub contDiff_const).contMDiff
  convert! ht.comp_contMDiffOn hc using 1
  funext q
  exact stabilizerWindowChart_apply ψ p q

theorem stabilizerWindowChart_inverse_smooth :
    ContMDiffOn I I ∞ (stabilizerWindowChart ψ p).symm (stabilizerWindowChart ψ p).target := by
  have ht : ContMDiff I I ∞ (fun x : E ↦ x+chartAt E p p) := (contDiff_id.add contDiff_const).contMDiff
  have hm : MapsTo (fun x : E ↦ x+chartAt E p p) (stabilizerWindowChart ψ p).target (chartAt E p).target :=
    fun x hx ↦ (centeredChart_target_mem p x).mp hx.1
  have hc : ContMDiffOn I I ∞ (chartAt E p).symm (chartAt E p).target := contMDiffOn_chart_symm
  convert! hc.comp ht.contMDiffOn hm using 1
  exact funext (stabilizerWindowChart_symm_apply ψ p)

/-- Native family before restriction: totalized only beyond its genuine
open action/coordinate domain, not assumed defined in one global box. -/
def ambientCoordinateFamily (q : E × G) : E :=
  stabilizerWindowChart ψ p (ψ.action q.2 ((stabilizerWindowChart ψ p).symm q.1))

def ambientCoordinateDomain : Set (E × G) :=
  ((stabilizerWindowChart ψ p).target ×ˢ univ) ∩
    (fun q : E × G ↦ ψ.action q.2 ((stabilizerWindowChart ψ p).symm q.1)) ⁻¹' (stabilizerWindowChart ψ p).source

private theorem ambientAction_smooth :
    ContMDiffOn ((I).prod J) I ∞
      (fun q : E × G ↦ ψ.action q.2 ((stabilizerWindowChart ψ p).symm q.1))
      ((stabilizerWindowChart ψ p).target ×ˢ univ) :=
  ψ.smooth.comp_contMDiffOn (contMDiffOn_snd.prodMk
    ((stabilizerWindowChart_inverse_smooth ψ p).comp contMDiffOn_fst (fun _ hq ↦ hq.1)))

theorem ambientCoordinateDomain_isOpen : IsOpen (ambientCoordinateDomain ψ p) :=
  (ambientAction_smooth ψ p).continuousOn.isOpen_inter_preimage
    ((stabilizerWindowChart ψ p).open_target.prod isOpen_univ) (stabilizerWindowChart ψ p).open_source

theorem ambientCoordinateFamily_smooth :
    ContMDiffOn ((I).prod J) I ∞ (ambientCoordinateFamily ψ p) (ambientCoordinateDomain ψ p) :=
  (stabilizerWindowChart_smooth ψ p).comp ((ambientAction_smooth ψ p).mono inter_subset_left) (fun _ hq ↦ hq.2)

variable [LieGroup 𝓘(ℝ,D) ∞ G]

/-- Genuine smooth spatial charts for actual stabilizer parameters. The
map H→G is only the continuous native subtype inclusion; H has NO
assumed charted space or Lie group instance. -/
theorem actualStabilizer_parameter_charts
    (j : ↥(ψ.stabilizer p) → G) (hj : Continuous j)
    (hjPreserves : ∀ h : ↥(ψ.stabilizer p), ∀ q ∈ (stabilizerWindowChart ψ p).source,
      ψ.action (j h) q ∈ (stabilizerWindowChart ψ p).source)
    (q : E × ↥(ψ.stabilizer p)) (hq : q.1 ∈ (stabilizerWindowChart ψ p).target) :
    Nonempty (SmoothParameterChart (P := D) (fun z : E × ↥(ψ.stabilizer p) ↦ ambientCoordinateFamily ψ p (z.1,j z.2)) q) := by
  apply exists_restrictedNativeParameterChart (ambientCoordinateFamily ψ p) (ambientCoordinateDomain_isOpen ψ p)
    (ambientCoordinateFamily_smooth ψ p) j hj q
  exact ⟨⟨hq,mem_univ _⟩,hjPreserves q.2 _ ((stabilizerWindowChart ψ p).map_target hq)⟩

end CannasHarness.Chapter28ActualStabilizerCoordinateWindow
