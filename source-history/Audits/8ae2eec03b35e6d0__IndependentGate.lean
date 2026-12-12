import CannasHarness.Chapter30ActualBookAngleClockParameterJet
import CannasHarness.Chapter30ActualBookAmbientPrincipalSeamNull

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle.RawAudit
open Ch30ActualCircleCoupling

variable {n : ℕ} {G F Z B M : Type*}
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z]
  [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*(n+1))) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*(n+1))) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "V" => RealCoordinates (2*(n+1))
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => 𝓘(ℝ,F)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IS" => ModelWithCorners.prod IP IR
local notation "IT" => 𝓘(ℝ,F×ℝ)
variable {c : ℝ} {O : Opens M}
local notation "J" => nativeMomentInterval c

omit [IsManifold IV ∞ M] [MeasurableSpace M] [BorelSpace M] in
theorem raw_original_ambient_angle_chart_clock_is_actual_moment
    (hc : 0<c) (U : Opens B) (hU : Nonempty U) (b : B) (D : Opens Z)
    (d : Diffeomorph IP IZ (U×actualBookOpenTurn) D ∞)
    (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (μ : M→ℝ) (hμ : ∀ q : Z×J, μ (ψ q:M)=(q.2:ℝ)) :
    ∃ e : OpenPartialHomeomorph V M,
      e.source=bookAmbientAngleClockCoordinates n ⁻¹'
        ((bookActualPrincipalBaseDomain (n:=n) U b×ˢIoo 0 1)×ˢIoo (-c) c) ∧
      ContMDiffOn IV IV ∞ e e.source ∧
      ∀ x∈e.source, μ (e x)=(bookAmbientAngleClockCoordinates n x).2 := by
  obtain ⟨e,hs,he,_,hm⟩ := actual_book_ambient_angle_chart_moment hc hU b d ψ μ hμ
  exact ⟨e,hs,he,hm⟩

theorem raw_exact_native_parameter_angle_and_clock_columns
    (hc : 0<c) (U : Opens B) (hU : Nonempty U) (b : B)
    (x : V) (hx : x∈(actualBookAngleClockParameters (n:=n) U hU b c hc).source) (v : V) :
    let T : V→L[ℝ] ((E×ℝ)×ℝ) := mfderiv IV IS (actualBookAngleClockParameters (n:=n) U hU b c hc) x
    (T v).1.2=(bookAmbientAngleClockCoordinates n v).1.2 ∧
      (T v).2=(bookAmbientAngleClockCoordinates n v).2 := by
  have h := actual_book_angle_clock_parameter_derivative (n:=n) U hU b c hc x hx v
  have hA := congrArg (fun x : (E×ℝ)×ℝ => x.1.2) h
  have hT := congrArg (fun x : (E×ℝ)×ℝ => x.2) h
  exact ⟨hA,hT⟩

theorem raw_original_physical_seam_has_zero_actual_liouville_mass
    (hc : 0<c) (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n+1) w)
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π)
    (j : ActualBookCircleMarking G) (b : B) :
    ∃ (U : Opens B) (D : Opens Z), b∈U ∧
      η.measure ((fun q : Z×J => (ψ q:M)) ''
        {q | π q.1∈U ∧ π q.1∈(chartAt E b).source ∧ q.1∉D})=0 := by
  obtain ⟨U,D,_,hb,_,h⟩ := actual_book_ambient_principal_seam_null hc ψ w η φ π hπ j b
  exact ⟨U,D,hb,h⟩

#print axioms raw_original_ambient_angle_chart_clock_is_actual_moment
#print axioms raw_exact_native_parameter_angle_and_clock_columns
#print axioms raw_original_physical_seam_has_zero_actual_liouville_mass
end CannasHarness.Smooth.Ch30BookCircle.RawAudit
