import CannasHarness.Chapter30ActualOriginalFlowLayerReducedForm
import CannasHarness.Chapter30ActualNativeBandIsotopy
import CannasHarness.CodexAIGCChapter26CylinderEndpointCore

/-! For a genuine closed 2-form on a native manifold times the open
clock, integrate the contraction of its pullback along the actual
smooth whole-real homotopy from zero to the selected signed clock.
The ordinary exterior derivative is precisely the endpoint difference. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch30BookCircle Ch26InvariantExtension

variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Q] [ChartedSpace E Q]
local notation "IQ" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => ModelWithCorners.prod IR IQ
local notation "IJ" => 𝓘(ℝ,E×ℝ)
local notation:max "Clock(" r ")" => BookNativeMomentClock r

/-- The clock coordinate is t times the stock smooth transition
throughout the real cylinder, so the entire image stays in the
same open clock even for negative physical t. -/
def actualNativeClosedClockCylinder {r : ℝ} (t : Clock(r)) (x : ℝ×Q) : Q×Clock(r) :=
  (x.2,bookNativeIsotopyClock t x.1)

theorem actual_native_closed_clock_cylinder_smooth {r : ℝ} (t : Clock(r)) :
    ContMDiff IC IJ ∞ (actualNativeClosedClockCylinder (Q:=Q) t) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd.prodMk ((book_native_isotopy_clock_smooth t).comp contMDiff_fst)

omit [TopologicalSpace Q] in
theorem actual_native_closed_clock_cylinder_start {r : ℝ} (hr : 0<r) (t : Clock(r)) (q : Q) :
    actualNativeClosedClockCylinder t (0,q)=actualNativeClockSection (bookNativeBandZero r hr) q :=
  Prod.ext rfl (book_native_isotopy_clock_zero hr t)

omit [TopologicalSpace Q] in
theorem actual_native_closed_clock_cylinder_finish {r : ℝ} (t : Clock(r)) (q : Q) :
    actualNativeClosedClockCylinder t (1,q)=actualNativeClockSection t q :=
  Prod.ext rfl (book_native_isotopy_clock_one t)

/-- The endpoint primitive is this actual native Bochner integral,
not a chosen solution of the exterior derivative equation. -/
def actualNativeClosedClockPrimitive {r : ℝ} (t : Clock(r))
    (Γ : Form (E×ℝ) (Q×Clock(r)) 2) : Form E Q 1 :=
  manifoldCylinderPrimitive (E:=E) (k:=1) (actualNativeClosedClockCylinder t) Γ 0 1

theorem actual_native_closed_clock_primitive_eval {r : ℝ} (t : Clock(r))
    (Γ : Form (E×ℝ) (Q×Clock(r)) 2) (q : Q) :
    actualNativeClosedClockPrimitive t Γ q =
      ∫ s in (0:ℝ)..1,manifoldCylinderVertical (E:=E) (actualNativeClosedClockCylinder t) Γ s q :=
  rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Q]

theorem actual_native_closed_clock_primitive_smooth {r : ℝ} (t : Clock(r))
    (Γ : Form (E×ℝ) (Q×Clock(r)) 2) (hΓ : Γ.IsSmooth) :
    (actualNativeClosedClockPrimitive t Γ).IsSmooth := by
  exact manifoldCylinderPrimitive_smooth (k:=1) _
    (actual_native_closed_clock_cylinder_smooth t) Γ hΓ 0 1

theorem actual_native_closed_clock_primitive_exterior {r : ℝ} (hr : 0<r) (t : Clock(r))
    (Γ : Form (E×ℝ) (Q×Clock(r)) 2) (hΓ : Γ.IsSmooth) (hc : Γ.IsClosed) :
    Form.exteriorDerivative (actualNativeClosedClockPrimitive t Γ)=
      Form.pullback (E:=E) (actualNativeClockSection t) Γ-
        Form.pullback (E:=E) (actualNativeClockSection (bookNativeBandZero r hr)) Γ := by
  have ht := manifoldCylinderPrimitive_endpoint (k:=1) (actualNativeClosedClockCylinder t)
    (actual_native_closed_clock_cylinder_smooth t) Γ hΓ hc 0 1
  rw [funext (actual_native_closed_clock_cylinder_finish t),
    funext (actual_native_closed_clock_cylinder_start hr t)] at ht
  exact ht

#print axioms actualNativeClosedClockCylinder
#print axioms actual_native_closed_clock_cylinder_smooth
#print axioms actual_native_closed_clock_cylinder_start
#print axioms actual_native_closed_clock_cylinder_finish
#print axioms actualNativeClosedClockPrimitive
#print axioms actual_native_closed_clock_primitive_eval
#print axioms actual_native_closed_clock_primitive_smooth
#print axioms actual_native_closed_clock_primitive_exterior
end CannasHarness.Smooth.Ch30ActualBasicBand
