import CannasHarness.Chapter11HoferNativeBishopTrueInverseChartSmoothAt
import CannasHarness.Chapter11HoferNativeBishopGlobalSameObserverCompactJets

/-! Pointwise genuine inverse-chart regularity yields whole-plane
smoothness of the identical native map. The given first-order
record is a field and therefore keeps its same sequence, limit,
signed equation and actual derivative identities verbatim. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19200000
set_option synthInstance.maxHeartbeats 1160000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E
local notation "Y" => ℝ×V
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,P)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE

structure NativeBishopActualWholePlaneSmooth
    (j : M→V) (u : ℕ→P→M) (a : ℕ→P→ℝ) (U : ℕ→Set P) (g : P→Y) (v : P→M)
    (α : Form E M 1) (X : SmoothVectorField E M) (J : M→E→L[ℝ]E) : Prop where
  original_C1 : NativeBishopActualWholePlaneC1 j u a U g v α X J
  observed_smooth : ContDiff ℝ ∞ g
  native_smooth : ContMDiff IP IC ∞ (fun z=>((g z).1,v z))

theorem NativeBishopActualWholePlaneC1.same_whole_plane_native_smooth_from_actual_windows
    {j : M→V} (hj : ContMDiff IE IV ∞ j) (hInj : Injective j)
    {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→Y} {v : P→M}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
    (h : NativeBishopActualWholePlaneC1 j u a U g v α X J)
    (W : ∀ x : P,NativeBishopActualProjectedC0Window (E:=E) j u a U g x)
    (η : P→ℝ) (B : ∀ x,NativeBishopActualSmallSignedCRWindow (W x) α X J (η x))
    (hη : ∀ x,η x≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J (W x).chart 0)) :
    NativeBishopActualWholePlaneSmooth j u a U g v α X J := by
  have hSame (x : P) : (W x).v=v :=
    funext (fun z=>hInj (((W x).exact_v z).trans (h.actual_observation z).symm))
  have hL (x : P) := (B x).true_observation_native_smooth_at_same_center hj (hη x)
  refine ⟨h,contDiff_iff_contDiffAt.mpr (fun x=>(hL x).1),?_⟩
  intro z
  have hz := (hL z).2
  rw [hSame z] at hz
  exact hz

#print axioms NativeBishopActualWholePlaneC1.same_whole_plane_native_smooth_from_actual_windows
end CannasHarness.Smooth.Ch11HoferNativeBubble
