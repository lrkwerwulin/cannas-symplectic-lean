import CannasHarness.Chapter28ActualBookAmbientTorusMomentInvariance

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology IsManifold
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitTorusCoordinateClocks
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28ActualBookSignedAmbientClockPullback
open CannasHarness.Chapter28ActualBookAmbientTorusTransport
open CannasHarness.Chapter28ActualBookAmbientTorusMomentInvariance

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [MulAction (ActualBookUnitTorus 2) M]
local notation "T" => ActualBookUnitTorus 2
local notation "D" => (Fin 2 → ℝ)
local notation "V" => ActualBookUnitMoment 2
local notation "IT" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace 2

/-- The literal product at two independent real times in the
original rank-two torus preserves both original objects. This is
rank two, not a claimed concrete order-two stabilizer example. -/
theorem raw_actual_book_two_coordinate_clock_signed_transport
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (s t : ℝ) (x : M) (u w : E) :
    let v : D := fun i => if i = 0 then s else t
    let g : T := actualBookCoordinatePhase 0 s * actualBookCoordinatePhase 1 t
    let φ := fun y : M => g • y
    let A : E →L[ℝ] E := mfderiv IE IE φ x
    actualBookUnitTimeParameter 2 v = g ∧ Ω (φ x) (A u) (A w) = Ω x u w ∧ μ (φ x) = μ x := by
  let v : D := fun i => if i = 0 then s else t
  let g : T := actualBookCoordinatePhase 0 s * actualBookCoordinatePhase 1 t
  have he : actualBookUnitTimeParameter 2 v = g := by
    rw [actualBookUnitTimeParameter_eq_coordinateProduct,Fin.prod_univ_two]
    simp [v,g]
  exact ⟨he,actualBookAmbientTorus_preserves_pairing_of_signedHamiltonian
    hAct μ hμ Ω hHam hAlt hSmooth hClosed g x u w,
    actualBookAmbientTorus_moment_invariant_of_signedHamiltonian
      hAct μ hμ Ω hHam hAlt hSmooth hClosed g x⟩

#print axioms raw_actual_book_two_coordinate_clock_signed_transport
