import CannasHarness.Chapter30ActualBookAmbientChosenSeamNull
import CannasHarness.Chapter30ActualBookAmbientLocalMomentMarginal

/-! True local Duistermaat--Heckman marginal on the whole
physical base footprint, not only on a slit principal chart.
The omitted physical section of the same chosen chart is
verified null and returned before the moment pushforward. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 39000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {n : ℕ} {G F Z B M : Type*}
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G] [IsManifold 𝓘(ℝ,ℝ) ∞ G]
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
local notation "IT" => 𝓘(ℝ,F×ℝ)
variable {c : ℝ} {O : Opens M}
local notation "J" => nativeMomentInterval c

/-- Local original moment marginal over a whole actual
principal base footprint, with no cut remaining in the
ambient measure and no supplied auxiliary chart. -/
theorem actual_book_ambient_physical_footprint_marginal
    (hc : 0<c) (b : B)
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π)
    (j : ActualBookCircleMarking G)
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
    ∃ U : Opens B, b∈U ∧
      ∀ A : Set E, A⊆bookActualPrincipalBaseDomain (n:=n) U b → MeasurableSet A →
        ∀ T : Set ℝ, MeasurableSet T →
        Measure.map μ (η.measure.restrict ((fun p : Z×J => (ψ p:M)) ''
          {q | π q.1∈(chartAt E b).symm '' A})) T =
          ∫⁻ t in T∩Ioo (-c) c, ∫⁻ x in A,
            bookReducedAffineClockWeight (n:=n) omega β b j.scale (x,t) ∂volume ∂volume := by
  obtain ⟨U,D,s,d,hb,_,_,hA,hP,hSeam⟩ := actual_native_principal_open_turn φ π hπ j b
  have hU : Nonempty U := ⟨⟨b,hb⟩⟩
  obtain ⟨e,hs,_,hChart,_,hMarg⟩ := actual_book_ambient_angle_chart_local_moment_marginal hc hU b
    φ π hπ j s d hA hP ψ μ hμ hμModel w η omega β hω hβs α hα hβ hNorm hModel wred hred
  have hsP : e.source=(actualBookAngleClockParameters (n:=n) U hU b c hc).source :=
    hs.trans (actual_book_angle_clock_parameter_source (n:=n) U hU b c hc).symm
  refine ⟨U,hb,?_⟩
  intro A hAS hAm T hTm
  let C : Set B := (chartAt E b).symm '' A
  let f : Z×J→M := fun q => (ψ q:M)
  let S : Set M := f '' {q : Z×J | π q.1∈C}
  let S₀ : Set M := f '' {q : Z×J | π q.1∈C ∧ q.1∈D}
  let S₁ : Set M := f '' {q : Z×J | π q.1∈C ∧ q.1∉D}
  let R : Set V := bookAmbientAngleClockCoordinates n ⁻¹' ((A×ˢIoo 0 1)×ˢIoo (-c) c)
  have hCut : e '' R=S₀ := by
    have hI := actual_book_ambient_full_angle_rectangle_image hc hU b π d hP ψ e hsP hChart
      A (Ioo (-c) c) hAS (Subset.refl _)
    rw [hI]
    have hInner : {q : Z×J | π q.1∈C ∧ q.1∈D ∧ (q.2:ℝ)∈Ioo (-c) c} =
        {q : Z×J | π q.1∈C ∧ q.1∈D} := by
      ext z
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,z.2.2⟩⟩
    exact congrArg (fun s : Set (Z×J) => f '' s) hInner
  have hNull : η.measure S₁=0 :=
    actual_book_ambient_chosen_principal_seam_null hc hU b ψ w η φ π hπ j s d hA hP hSeam A hAS
  have hUnion : S=S₀∪S₁ := by
    ext m
    constructor
    · rintro ⟨q,hq,rfl⟩
      by_cases hz : q.1∈D
      · exact Or.inl ⟨q,⟨hq,hz⟩,rfl⟩
      · exact Or.inr ⟨q,⟨hq,hz⟩,rfl⟩
    · rintro (⟨q,hq,rfl⟩|⟨q,hq,rfl⟩) <;> exact ⟨q,hq.1,rfl⟩
  have hRestrict : η.measure.restrict S=η.measure.restrict S₀ := by
    rw [hUnion]
    apply le_antisymm
    · have h := Measure.restrict_union_le (μ:=η.measure) S₀ S₁
      simpa only [Measure.restrict_eq_zero.mpr hNull,add_zero] using h
    · exact Measure.restrict_mono subset_union_left le_rfl
  change Measure.map μ (η.measure.restrict S) T=_
  rw [hRestrict,←hCut]
  exact hMarg A T hAS hAm hTm

#print axioms actual_book_ambient_physical_footprint_marginal
end CannasHarness.Smooth.Ch30BookCircle
