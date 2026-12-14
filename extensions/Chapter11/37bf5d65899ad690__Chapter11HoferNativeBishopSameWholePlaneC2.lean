import CannasHarness.Chapter11HoferNativeBishopTrueWindowObservationC2
import CannasHarness.Chapter11HoferNativeBishopGlobalSameObserverCompactJets

/-! Whole-plane regularity of the already fixed actual native
lift and observed limit, not an independently extracted limit.
Injectivity of the original observation identifies the local
native lifts pointwise with the given global one. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18900000
set_option synthInstance.maxHeartbeats 1140000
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

structure NativeBishopActualWholePlaneC2
    (j : M→V) (u : ℕ→P→M) (a : ℕ→P→ℝ) (U : ℕ→Set P) (g : P→Y) (v : P→M)
    (α : Form E M 1) (X : SmoothVectorField E M) (J : M→E→L[ℝ]E) : Prop where
  original_C1 : NativeBishopActualWholePlaneC1 j u a U g v α X J
  observed_C2 : ContDiff ℝ 2 g
  native_C2 : ContMDiff IP IC 2 (fun z=>((g z).1,v z))

theorem NativeBishopActualWholePlaneC1.same_whole_plane_C2_from_actual_windows
    {j : M→V} (hj : ContMDiff IE IV ∞ j) (hInj : Injective j)
    {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→Y} {v : P→M}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
    (h : NativeBishopActualWholePlaneC1 j u a U g v α X J)
    (W : ∀ x : P,NativeBishopActualProjectedC0Window (E:=E) j u a U g x)
    (η : P→ℝ) (B : ∀ x,NativeBishopActualSmallSignedCRWindow (W x) α X J (η x))
    (hη : ∀ x,η x≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J (W x).chart 0)) :
    NativeBishopActualWholePlaneC2 j u a U g v α X J := by
  let r := fun x=>(B x).domainRadius/512
  have hr (z : P) : 0<r z := div_pos (B z).domain_pos (by norm_num)
  have hSame (x : P) : (W x).v=v :=
    funext (fun z=>hInj (((W x).exact_v z).trans (h.actual_observation z).symm))
  have hLoc (z : P) := (B z).actual_observation_and_native_C2_all_inner_points hj (hη z)
  refine ⟨h,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    exact (hLoc z).1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (hr z)))
  · intro z
    have hz := (hLoc z).2.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self (hr z)))
    rw [hSame z] at hz
    exact hz

#print axioms NativeBishopActualWholePlaneC1.same_whole_plane_C2_from_actual_windows
end CannasHarness.Smooth.Ch11HoferNativeBubble
