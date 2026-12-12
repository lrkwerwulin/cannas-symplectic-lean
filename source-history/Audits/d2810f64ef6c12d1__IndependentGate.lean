import CannasHarness.Chapter30ActualBookAmbientLocalMomentMarginal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
noncomputable section
open Set Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle.RawAudit
open Ch30ActualCircleCoupling

section Weight
variable {n : ℕ} {B : Type*}
  [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]

theorem raw_no_measurable_family_assumption_for_actual_affine_weight
    (omega β : Form (RealCoordinates (2*n)) B 2)
    (hω : omega.IsSmooth) (hβ : β.IsSmooth) (b : B) :
    Measurable (bookReducedAffineClockWeight (n:=n) omega β b 1) :=
  book_reduced_affine_clock_weight_measurable (n:=n) omega β hω hβ b 1

end Weight

variable {n : ℕ} {G F Z B M : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G] [IsManifold 𝓘(ℝ,ℝ) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*(n+1))) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*(n+1))) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "V" => RealCoordinates (2*(n+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,E) IR
local notation "IT" => 𝓘(ℝ,F×ℝ)
variable {c : ℝ} {U : Opens B} {D : Opens Z} {O : Opens M}
local notation "J" => nativeMomentInterval c

/-- From the actual model pullback and original Liouville
measure, recover the restricted moment pushforward. The raw
normalized case compares precisely with weight k=1 and never
supplies the extra chart or any measure equation on it. -/
theorem raw_actual_local_moment_marginal_with_unit_marking
    (hc : 0<c) (hU : Nonempty U) (b : B)
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π)
    (j : ActualBookCircleMarking G) (hScale : j.scale=1) (s : U→Z)
    (d : Diffeomorph IP 𝓘(ℝ,F) (U×actualBookOpenTurn) D ∞)
    (hA : ∀ q : U×actualBookOpenTurn, (d q:Z)=φ.action (j.exp (q.2:ℝ)) (s q.1))
    (hP : ∀ q : U×actualBookOpenTurn, π (d q:Z)=(q.1:B))
    (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (μ : M→ℝ) (hμ : ContMDiff IV IR ∞ μ) (hμModel : ∀ q : Z×J, μ (ψ q:M)=(q.2:ℝ))
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n+1) w)
    (omega β : Form E B 2) (hω : omega.IsSmooth) (hβs : β.IsSmooth)
    (α : Form F Z 1) (hα : α.IsSmooth) (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hModel : (Form.pullback (fun p : Z×J => (ψ p:M)) w.form : Form (F×ℝ) (Z×J) 2)=
      actualNativeCouplingForm (Form.pullback π omega) α)
    (wred : J→SymplecticForm E B) (hred : ∀ t, (wred t).form=omega-(t:ℝ) • β) :
    ∃ e : OpenPartialHomeomorph V M,
      (∀ x∈e.source, μ (e x)=(bookAmbientAngleClockCoordinates n x).2) ∧
      ∀ (A : Set E) (T : Set ℝ), A⊆bookActualPrincipalBaseDomain (n:=n) U b →
        MeasurableSet A→MeasurableSet T→
        let R := bookAmbientAngleClockCoordinates n ⁻¹' ((A×ˢIoo 0 1)×ˢIoo (-c) c)
        Measure.map μ (η.measure.restrict (e '' R)) T =
          ∫⁻ t in T∩Ioo (-c) c, ∫⁻ x in A,
            bookReducedAffineClockWeight (n:=n) omega β b 1 (x,t) ∂volume ∂volume := by
  obtain ⟨e,_,_,_,hm,hd⟩ := actual_book_ambient_angle_chart_local_moment_marginal hc hU b φ π hπ j s d hA hP
    ψ μ hμ hμModel w η omega β hω hβs α hα hβ hNorm hModel wred hred
  refine ⟨e,hm,?_⟩
  intro A T hAS hAm hTm
  simpa only [hScale] using hd A T hAS hAm hTm

#print axioms raw_no_measurable_family_assumption_for_actual_affine_weight
#print axioms raw_actual_local_moment_marginal_with_unit_marking
end CannasHarness.Smooth.Ch30BookCircle.RawAudit
