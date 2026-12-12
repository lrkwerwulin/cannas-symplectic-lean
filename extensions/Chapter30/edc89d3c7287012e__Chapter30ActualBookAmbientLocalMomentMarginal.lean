import CannasHarness.Chapter30ActualBookAmbientReducedCoefficient
import CannasHarness.Chapter30ActualBookReducedAffineWeight
import CannasHarness.Chapter30ActualLiouvilleWholeChart

/-! The actual native Liouville moment pushforward restricted to
one genuine ambient open-turn chart. Its exact measurable
reduced-coordinate density follows from the proven native form
coefficient and actual Euclidean Tonelli, not from a supplied
chart-measure premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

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
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IZ" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IT" => 𝓘(ℝ,F×ℝ)
variable {c : ℝ} {U : Opens B} {D : Opens Z} {O : Opens M}
local notation "J" => nativeMomentInterval c

/-- Exact local pushforward of the **original** bundled
Liouville measure and **original** moment, on the actual local
circle chart over an arbitrary measurable base-coordinate subset.
Here no measure identity on the additional chart is assumed. -/
theorem actual_book_ambient_angle_chart_local_moment_marginal
    (hc : 0<c) (hU : Nonempty U) (b : B)
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π)
    (j : ActualBookCircleMarking G) (s : U→Z) (d : Diffeomorph IP IZ (U×actualBookOpenTurn) D ∞)
    (hA : ∀ q : U×actualBookOpenTurn, (d q:Z)=φ.action (j.exp (q.2:ℝ)) (s q.1))
    (hP : ∀ q : U×actualBookOpenTurn, π (d q:Z)=(q.1:B))
    (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (μ : M→ℝ) (hμ : ContMDiff IV IR ∞ μ) (hμModel : ∀ q : Z×J, μ (ψ q:M)=(q.2:ℝ))
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n+1) w)
    (omega β : Form E B 2) (hω : omega.IsSmooth) (hβs : β.IsSmooth)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hModel : (Form.pullback (fun p : Z×J => (ψ p:M)) w.form : Form (F×ℝ) (Z×J) 2)=
      actualNativeCouplingForm (Form.pullback π omega) α)
    (wred : J→SymplecticForm E B)
    (hred : ∀ t, (wred t).form=omega-(t:ℝ) • β) :
    ∃ e : OpenPartialHomeomorph V M,
      e.source=bookAmbientAngleClockCoordinates n ⁻¹'
        ((bookActualPrincipalBaseDomain (n:=n) U b×ˢIoo 0 1)×ˢIoo (-c) c) ∧
      ContMDiffOn IV IV ∞ e e.source ∧
      (∀ x∈e.source, let q := actualBookAngleClockParameters (n:=n) U hU b c hc x
        e x=(ψ (d q.1,q.2):M)) ∧
      (∀ x∈e.source, μ (e x)=(bookAmbientAngleClockCoordinates n x).2) ∧
      ∀ (A : Set E) (T : Set ℝ), A⊆bookActualPrincipalBaseDomain (n:=n) U b →
        MeasurableSet A→MeasurableSet T→
        let S := bookAmbientAngleClockCoordinates n ⁻¹' ((A×ˢIoo 0 1)×ˢIoo (-c) c)
        Measure.map μ (η.measure.restrict (e '' S)) T =
          ∫⁻ t in T∩Ioo (-c) c, ∫⁻ x in A,
            bookReducedAffineClockWeight (n:=n) omega β b j.scale (x,t) ∂volume ∂volume := by
  obtain ⟨e,hs,he,hChart,hMoment⟩ := actual_book_ambient_angle_chart_moment hc hU b d ψ μ hμModel
  refine ⟨e,hs,he,hChart,hMoment,?_⟩
  intro A T hA₀ hAmeas hTmeas
  let l := bookAmbientAngleClockCoordinates n
  let I := Ioo (-c) c
  let S : Set V := l ⁻¹' ((A×ˢIoo 0 1)×ˢI)
  let R : Set V := l ⁻¹' ((A×ˢIoo 0 1)×ˢ(T∩I))
  let p := actualBookAngleClockParameters (n:=n) U hU b c hc
  let weight : E×ℝ→ℝ≥0∞ := bookReducedAffineClockWeight (n:=n) omega β b j.scale
  have hw : Measurable weight := book_reduced_affine_clock_weight_measurable (n:=n) omega β hω hβs b j.scale
  have hU₀ : e.source=p.source :=
    hs.trans (actual_book_angle_clock_parameter_source (n:=n) U hU b c hc).symm
  have hS : S⊆e.source := by
    rw [hs]
    intro x hx
    exact ⟨⟨hA₀ hx.1.1,hx.1.2⟩,hx.2⟩
  have hRS : R⊆S := fun _ hx => ⟨hx.1,hx.2.2⟩
  have hR : R⊆e.source := hRS.trans hS
  have hI : MeasurableSet I := measurableSet_Ioo
  have hRc : MeasurableSet R :=
    l.continuous.measurable ((hAmeas.prod measurableSet_Ioo).prod (hTmeas.inter hI))
  have hμm : Measurable μ := hμ.continuous.measurable
  have hImage : μ ⁻¹' T ∩ e '' S=e '' R := by
    ext y
    constructor
    · rintro ⟨hy,⟨x,hx,rfl⟩⟩
      have hmc : (l x).2∈T := hMoment x (hS hx) ▸ hy
      exact ⟨x,⟨hx.1,hmc,hx.2⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      have hmc : μ (e x)∈T := (hMoment x (hR hx)).symm ▸ hx.2.1
      exact ⟨hmc,⟨x,hRS hx,rfl⟩⟩
  have hρ (x : V) (hx : x∈R) :
      ENNReal.ofReal (bookLiouvilleOnActualChart (n:=n+1) w e x) =
        weight ((l x).1.1,(l x).2) := by
    have hxU : x∈p.source := hU₀ ▸ hR hx
    have hY := actual_book_angle_clock_parameter_apply (n:=n) U hU b c hc x hxU
    have hQ : ((p x).2:ℝ)=(l x).2 := hY.2.2
    have hb₀ : (l x).1.1∈(chartAt E b).target := (hA₀ hx.1.1).1
    have hh := actual_book_ambient_angle_chart_reduced_coefficient hc hU b φ π hπ j s d hA hP ψ w
      omega β α hα hβ hNorm hModel wred hred e hU₀ hChart x (hR hx)
    rw [hh]
    change ENNReal.ofReal (|j.scale| * liouvilleDensity (n:=n) (wred (p x).2) b (l x).1.1)=
      bookReducedAffineClockWeight (n:=n) omega β b j.scale ((l x).1.1,(l x).2)
    rw [book_reduced_affine_clock_weight_apply (n:=n) omega β b j.scale ((l x).1.1,(l x).2) hb₀]
    have heq := book_reduced_affine_chart_coefficient_eq_liouville (n:=n) omega β b
      ((l x).1.1,((p x).2:ℝ)) (wred (p x).2) (hred (p x).2)
    have hAff : bookReducedAffineChartCoefficient (n:=n) omega β b ((l x).1.1,(l x).2)=
        liouvilleDensity (n:=n) (wred (p x).2) b (l x).1.1 := by
      rw [←hQ]
      exact heq
    rw [hAff]
  change Measure.map μ (η.measure.restrict (e '' S)) T=_
  rw [Measure.map_apply hμm hTmeas,Measure.restrict_apply (hμm hTmeas),hImage,
    actual_book_liouville_whole_chart_measure (n:=n+1) w η e he R hRc hR]
  calc
    (∫⁻ x in R, ENNReal.ofReal (bookLiouvilleOnActualChart (n:=n+1) w e x) ∂volume) =
        ∫⁻ x in R, weight ((l x).1.1,(l x).2) ∂volume :=
      setLIntegral_congr_fun hRc hρ
    _ = _ := actual_book_ambient_angle_clock_rectangle_marginal n A (T∩I) hAmeas (hTmeas.inter hI) weight hw

#print axioms actual_book_ambient_angle_chart_local_moment_marginal
end CannasHarness.Smooth.Ch30BookCircle
