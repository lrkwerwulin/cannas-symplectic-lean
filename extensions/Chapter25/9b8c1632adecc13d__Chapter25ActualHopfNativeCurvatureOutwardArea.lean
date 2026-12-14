import CannasHarness.Chapter25ActualHopfNativeBaseCurvature
import CannasHarness.Chapter29LiteralBookSphereRoundAreaComparison

/-! Geometric normalization of the same assembled radian Hopf
curvature β on the literal unit round base. The old outward area
theorem supplies the Cartesian orientation; no sphere chart, area
determinant, or interval-level connection is re-proved. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4650000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeCurvatureOutwardArea
open Set Function Filter Complex ComplexConjugate
open scoped ContDiff Manifold Topology
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeCapCurvature
open CannasHarness.Chapter25ActualHopfNativeBaseCurvature
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
  (bookRoundSphereDenominator bookRoundSphereDenominator_pos)
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSphereRoundAreaComparison

attribute [local instance] bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IC" => 𝓘(ℝ,BookCartesian3)
local notation "D" => bookRoundSphereDenominator

private def isSouthCap (i : Fin 2) : Bool := decide (i = 1)

private theorem originalCap_is_round_chart (i : Fin 2) :
    actualCapStereo i = bookSphereTwoCharts (isSouthCap i) := by
  fin_cases i <;> rfl

theorem originalCapInverse_is_round_chart (i : Fin 2) :
    actualHopfBaseCapParam i = (bookSphereTwoCharts (isSouthCap i)).symm := by
  funext w
  change (actualCapStereo i).symm w = _
  rw [originalCap_is_round_chart]

private theorem originalCapInverse_mdifferentiableAt (i : Fin 2) (w : ℂ) :
    MDifferentiableAt IB IB (actualHopfBaseCapParam i) w := by
  rw [originalCapInverse_is_round_chart]
  exact bookSphereInverseChart_mdifferentiableAt (isSouthCap i) w

/-- The actual outward area uses the radius vector of this very unit
sphere and Cartesian derivatives of the actual inclusion; the ambient
orientation is the inherited ordered real coordinates (x,y,height). -/
def actualHopfRoundOutwardArea (b : HopfS2) (u v : TangentSpace IB b) : ℝ :=
  bookOutwardCartesianArea (bookSphereCartesian b)
    (mfderiv IB IC bookSphereCartesian b u)
    (mfderiv IB IC bookSphereCartesian b v)

theorem actualHopfRoundOutwardArea_stereo (i : Fin 2) (w u v : ℂ) :
    actualHopfRoundOutwardArea (actualHopfBaseCapParam i w)
      (mfderiv IB IB (actualHopfBaseCapParam i) w u)
      (mfderiv IB IB (actualHopfBaseCapParam i) w v) =
      4 * complexOrientedPairing u v / (D w)^2 := by
  let j := isSouthCap i
  let b := actualHopfBaseCapParam i w
  have hC := bookSphereCartesian_contMDiff.mdifferentiableAt (x := b) (by simp)
  have hp := originalCapInverse_mdifferentiableAt i w
  have he : bookSphereCartesian ∘ actualHopfBaseCapParam i = bookSphereChartCartesian j := by
    rw [originalCapInverse_is_round_chart]
    rfl
  have hU : mfderiv IB IC (bookSphereCartesian ∘ actualHopfBaseCapParam i) w u =
      mfderiv IB IC bookSphereCartesian b (mfderiv IB IB (actualHopfBaseCapParam i) w u) :=
    mfderiv_comp_apply (f := actualHopfBaseCapParam i) w hC hp u
  have hV : mfderiv IB IC (bookSphereCartesian ∘ actualHopfBaseCapParam i) w v =
      mfderiv IB IC bookSphereCartesian b (mfderiv IB IB (actualHopfBaseCapParam i) w v) :=
    mfderiv_comp_apply (f := actualHopfBaseCapParam i) w hC hp v
  rw [he,mfderiv_eq_fderiv] at hU hV
  have hB : bookSphereCartesian b = bookSphereChartCartesian j w := congrFun he w
  let U : BookCartesian3 := mfderiv IB IC bookSphereCartesian b
    (mfderiv IB IB (actualHopfBaseCapParam i) w u)
  let V : BookCartesian3 := mfderiv IB IC bookSphereCartesian b
    (mfderiv IB IB (actualHopfBaseCapParam i) w v)
  have hu : U = fderiv ℝ (bookSphereChartCartesian j) w u := hU.symm
  have hv : V = fderiv ℝ (bookSphereChartCartesian j) w v := hV.symm
  change bookOutwardCartesianArea (bookSphereCartesian b) U V = _
  rw [hu,hv,hB]
  have h := bookSphereChart_actual_outward_area j w u v
  refine h.trans ?_
  change (2 * Real.pi) * ((2 / (Real.pi * (D w)^2)) * complexOrientedPairing u v) = _
  field_simp [Real.pi_ne_zero,(bookRoundSphereDenominator_pos w).ne']
  ring

/-- In either of the actual two chart orientations, the original
radian-normalized β is −1/2 of geometric outward area, not +1/2
and not the older author period-one normalization. -/
theorem actualHopfBaseCurvature_stereo_negative_half_outward (i : Fin 2) (w u v : ℂ) :
    actualHopfBaseCurvature (actualHopfBaseCapParam i w)
      (mfderiv IB IB (actualHopfBaseCapParam i) w u)
      (mfderiv IB IB (actualHopfBaseCapParam i) w v) =
      (-1/2 : ℝ) * actualHopfRoundOutwardArea (actualHopfBaseCapParam i w)
        (mfderiv IB IB (actualHopfBaseCapParam i) w u)
        (mfderiv IB IB (actualHopfBaseCapParam i) w v) := by
  rw [actualHopfBaseCurvature_stereo,actualHopfStereoCurvature_is_exterior,
    actualHopfStereoExterior_formula,actualHopfRoundOutwardArea_stereo]
  ring

private theorem originalCapInverse_on_open (i : Fin 2) (b : HopfS2) (h : b ∈ cap i) :
    actualHopfBaseCapParam i (actualCapStereo i b) = b := by
  exact congrArg Subtype.val (actualCapStereo_inverse_left i ⟨b,h⟩)

private theorem originalCapInverse_left_jet (i : Fin 2) (b : HopfS2) (hb : b ∈ cap i)
    (u : TangentSpace IB b) :
    (show ℂ from mfderiv IB IB (actualHopfBaseCapParam i) (actualCapStereo i b)
      (mfderiv IB IB (actualCapStereo i) b u)) = u := by
  have hF : ContMDiffAt IB IB ∞ (actualCapStereo i) b :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (actualCapStereo_atlas i))
      ((actualCapStereo_source i).symm ▸ hb)
  have hG := originalCapInverse_mdifferentiableAt i (actualCapStereo i b)
  have hC := mfderiv_comp_apply b hG (hF.mdifferentiableAt (by simp)) u
  have he : actualHopfBaseCapParam i ∘ (actualCapStereo i : HopfS2 → ℂ) =ᶠ[𝓝 b] id := by
    filter_upwards [(actualCaps_open i).mem_nhds hb] with x hx
    exact originalCapInverse_on_open i x hx
  rw [he.mfderiv_eq,mfderiv_id] at hC
  exact hC.symm

/-- The chart comparison is on all native tangent vectors at every
original base point, including both poles. No integral is asserted. -/
theorem actualHopfBaseCurvature_negative_half_outward (b : HopfS2) (u v : TangentSpace IB b) :
    actualHopfBaseCurvature b u v = (-1/2 : ℝ) * actualHopfRoundOutwardArea b u v := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, b ∈ cap i := by
    rcases actualCaps_cover b with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  let w := actualCapStereo i b
  let U : ℂ := mfderiv IB IB (actualCapStereo i) b u
  let V : ℂ := mfderiv IB IB (actualCapStereo i) b v
  let P : HopfS2 → ℂ → ℂ → Prop := fun x y z =>
    actualHopfBaseCurvature x y z = (-1/2 : ℝ) * actualHopfRoundOutwardArea x y z
  have h : P (actualHopfBaseCapParam i w) (mfderiv IB IB (actualHopfBaseCapParam i) w U)
      (mfderiv IB IB (actualHopfBaseCapParam i) w V) :=
    actualHopfBaseCurvature_stereo_negative_half_outward i w U V
  have hu : (show ℂ from mfderiv IB IB (actualHopfBaseCapParam i) w U) = u :=
    originalCapInverse_left_jet i b hi u
  have hv : (show ℂ from mfderiv IB IB (actualHopfBaseCapParam i) w V) = v :=
    originalCapInverse_left_jet i b hi v
  have hh : P (actualHopfBaseCapParam i w) u v :=
    (congrArg₂ (P (actualHopfBaseCapParam i w)) hu hv).mp h
  change P b u v
  exact (congrArg (fun s : HopfS2 => P s u v) (originalCapInverse_on_open i b hi)).mp hh

/-- A comparison to the old positive author chart tensor only on the
same round base. This does not identify the two total connections. -/
theorem actualHopfBaseCurvature_vs_author_area (b : HopfS2) (u v : TangentSpace IB b) :
    actualHopfBaseCurvature b u v = -Real.pi * bookSphereNativeAuthorArea b ![u,v] := by
  rw [actualHopfBaseCurvature_negative_half_outward,actualHopfRoundOutwardArea,
    ← bookSphereNativeAuthorArea_matches_round_outward]
  ring

#print axioms originalCapInverse_is_round_chart
#print axioms actualHopfRoundOutwardArea_stereo
#print axioms actualHopfBaseCurvature_stereo_negative_half_outward
#print axioms actualHopfBaseCurvature_negative_half_outward
#print axioms actualHopfBaseCurvature_vs_author_area
end CannasHarness.Chapter25ActualHopfNativeCurvatureOutwardArea
