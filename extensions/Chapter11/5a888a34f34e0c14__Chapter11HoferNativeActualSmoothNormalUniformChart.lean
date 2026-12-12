import CannasHarness.Chapter11HoferNativeVaryingNormalUniformJet

/-! The actual geometric normal-coordinate map is no longer frozen.
Its varying complementary direction is the true charted cylindrical
J applied to the actual disk derivative. Given actual coordinate
smoothness along the genuine disk, obtain a uniform whole-ball
smooth inverse while preserving the original compact regular block. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 645000
noncomputable section
open Set Function Metric Manifold
open scoped ContDiff Topology Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "Z" => P×P
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "F" => ℝ×E

def nativeHoferActualSmoothNormalField
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P) : P→L[ℝ]F :=
  (nativeHoferChartedCylindricalJ α R J anchor (ι p)).comp
    (nativeHoferChartDiskDerivative (E:=E) anchor ι height p)

def nativeHoferActualSmoothAlignedChart
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P) (z : Z) : F :=
  nativeHoferVaryingNormalChart (nativeHoferChartedHeightDisk (E:=E) anchor ι height)
    (nativeHoferActualSmoothNormalField α R J anchor ι height) p z

/-- Sufficient intrinsic-to-coordinates interface: differentiability
is given for the actual ambient coordinate representative, not just
some matrix field or a continuity bound on the centers. -/
theorem actual_native_hofer_charted_disk_J_smooth_of_ambient
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) {U : Set P}
    (hι : ContMDiffOn IP IE ∞ ι U) (hMap : MapsTo ι U (extChartAt IE anchor).source)
    (hAmb : ContDiffOn ℝ ∞ (nativeHoferAmbientCoordinateJ α R J anchor)
      (nativeHoferTargetExit (E:=E) anchor).source) :
    ContDiffOn ℝ ∞ (fun p=>nativeHoferChartedCylindricalJ α R J anchor (ι p)) U := by
  let H := nativeHoferChartedHeightDisk (E:=E) anchor ι height
  let G := nativeHoferTargetExit (E:=E) anchor
  have hH : ContDiffOn ℝ ∞ H U := native_hofer_charted_height_disk_contDiffOn anchor ι height hι hMap
  have hM : MapsTo H U G.source := fun _ h=>⟨mem_univ _,(extChartAt IE anchor).map_source (hMap h)⟩
  refine (hAmb.comp hH hM).congr ?_
  intro p hp
  exact (native_hofer_ambient_coordinate_J_on_target α R J anchor (height,ι p) ⟨mem_univ _,hMap hp⟩).symm

theorem actual_native_hofer_smooth_normal_field_contDiffOn
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) {U : Set P} (hU : IsOpen U)
    (hι : ContMDiffOn IP IE ∞ ι U) (hMap : MapsTo ι U (extChartAt IE anchor).source)
    (hJc : ContDiffOn ℝ ∞ (fun p=>nativeHoferChartedCylindricalJ α R J anchor (ι p)) U) :
    ContDiffOn ℝ ∞ (nativeHoferActualSmoothNormalField α R J anchor ι height) U := by
  have hH := native_hofer_charted_height_disk_contDiffOn anchor ι height hι hMap
  exact hJc.clm_comp (hH.fderiv_of_isOpen hU (by simp))

variable [FiniteDimensional ℝ E]

theorem actual_native_hofer_smooth_aligned_uniform_ball_chart
    (he : Module.finrank ℝ E=3) (α : Form E M 1) (hα : α.IsSmooth)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) {U K : Set P} (hU : IsOpen U)
    (hι : ContMDiffOn IP IE ∞ ι U) (hMap : MapsTo ι U (extChartAt IE anchor).source)
    (hInj : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (hJc : ContDiffOn ℝ ∞ (fun p=>nativeHoferChartedCylindricalJ α R J anchor (ι p)) U)
    (hK : IsCompact K) (hReg : K⊆nativeCharacteristicRegularPatch α ι U) :
    let Φ := nativeHoferActualSmoothAlignedChart α R J anchor ι height
    let A := nativeHoferChartAdaptedMatrix α R J anchor ι height
    let H := nativeHoferChartedHeightDisk (E:=E) anchor ι height
    let G := nativeHoferTargetExit (E:=E) anchor
    ∃ r b η : ℝ,0<r ∧ 0<b ∧ 0<η ∧ ∀ p∈K,
      ∃ q : NativeHoferControlledOpenBallChart (Φ p) (A p) r b,
        MapsTo q.chart q.chart.source G.source ∧
        ∀ s∈ball (0:P) r,p+s∈U ∧ η≤nativeCharacteristicColumnMax α ι (p+s) ∧
          q.chart (s,0)=H (p+s) ∧ fderiv ℝ q.chart (s,0)=A (p+s) := by
  let Φ := nativeHoferActualSmoothAlignedChart α R J anchor ι height
  let A := nativeHoferChartAdaptedMatrix α R J anchor ι height
  let B := nativeHoferActualSmoothNormalField α R J anchor ι height
  let H := nativeHoferChartedHeightDisk (E:=E) anchor ι height
  let G := nativeHoferTargetExit (E:=E) anchor
  have hKU : K⊆U := fun _ hp=>(hReg hp).1
  have hH : ContDiffOn ℝ ∞ H U := native_hofer_charted_height_disk_contDiffOn anchor ι height hι hMap
  have hB : ContDiffOn ℝ ∞ B U := actual_native_hofer_smooth_normal_field_contDiffOn α R J anchor ι height hU hι hMap hJc
  obtain ⟨b,hb,hA⟩ := actual_native_hofer_compact_regular_chart_inverse_bound he α R hR J hJ hJ₂
    anchor ι height hU hι hMap hInj (hJc.continuousOn.mono hKU) hK hReg
  obtain ⟨η,hη,V,hV,hKV,hVU,hMargin⟩ := actual_native_compact_characteristic_column_margin α hα
    ι hU hι hK hReg
  have hCenters : H '' K⊆G.source := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨mem_univ _,(extChartAt IE anchor).map_source (hMap (hKU hp))⟩
  obtain ⟨δ,hδ,hPad⟩ := (hK.image_of_continuousOn (hH.continuousOn.mono hKU)).exists_thickening_subset_open
    G.open_source hCenters
  obtain ⟨r,hr,hD⟩ := native_hofer_varying_normal_uniform_actual_jet H B hV hK hKV
    (hH.mono hVU) (hB.mono hVU) (half_pos hb) hδ
  refine ⟨r,b,η,hr,hb,hη,fun p hp=>?_⟩
  obtain ⟨hLower,e₀,he₀,hI⟩ := hA p hp
  have hDim : Module.finrank ℝ Z=Module.finrank ℝ F := by simp [CylinderModel,Module.finrank_prod,he]
  have heLower (z : Z) : b*‖z‖≤‖e₀ z‖ := by
    change b*‖z‖≤‖e₀.toContinuousLinearMap z‖
    rw [he₀]
    exact hLower z
  have hSmooth (z : Z) (hz : z∈ball (0:Z) r) : ContDiffAt ℝ ∞ (Φ p) z := (hD p hp z hz).2.1
  have hDer (z : Z) (hz : z∈ball (0:Z) r) : ‖fderiv ℝ (Φ p) z-e₀.toContinuousLinearMap‖≤b/2 := by
    rw [he₀]
    exact (hD p hp z hz).2.2.1
  let q₀ := native_hofer_controlled_nonlinear_ball_chart hDim (Φ p) e₀ hr hb heLower hI hSmooth hDer
  let q : NativeHoferControlledOpenBallChart (Φ p) (A p) r b := by
    change NativeHoferControlledOpenBallChart (Φ p) (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b
    rw [←he₀]
    exact q₀
  have hIm : MapsTo q.chart q.chart.source G.source := by
    intro z hz
    have hz' : z∈ball (0:Z) r := q.source_eq ▸ hz
    rw [q.map_eq]
    exact hPad (mem_thickening_iff.mpr ⟨H p,⟨p,hp,rfl⟩,(hD p hp z hz').2.2.2⟩)
  refine ⟨q,hIm,?_⟩
  intro s hs
  have hs' : (s,0)∈ball (0:Z) r := by
    rw [mem_ball_zero_iff,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
    exact mem_ball_zero_iff.mp hs
  have hxV : p+s∈V := (hD p hp (s,0) hs').1
  have hx := hVU hxV
  have hSlice : q.chart (s,0)=H (p+s) := by
    rw [q.map_eq]
    exact native_hofer_varying_normal_chart_slice H B p s
  have hDslice : fderiv ℝ q.chart (s,0)=A (p+s) := by
    rw [q.map_eq]
    exact (native_hofer_varying_normal_slice_hasFDerivAt H B p s
      (((hH _ hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      (((hB _ hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))).fderiv
  exact ⟨hx,hMargin _ hxV,hSlice,hDslice⟩

#print axioms actual_native_hofer_charted_disk_J_smooth_of_ambient
#print axioms actual_native_hofer_smooth_normal_field_contDiffOn
#print axioms actual_native_hofer_smooth_aligned_uniform_ball_chart
end CannasHarness.Smooth.Ch11HoferNativeBoundary
