import CannasHarness.Chapter30ActualCrossWindowLocalSymplecticOverlap
import CannasHarness.Chapter30ActualPhaseImageLevelOrbitQuotient
import CannasHarness.Chapter30ActualRegularBookFiniteOrbitGerm

/-! Read the two representatives in the literal whole original
level's genuine G-orbit quotient. The witness to equality yields
the actual ambient translation. The constructed local overlap
commutes pointwise with that same original quotient projection.
Only its orbit relation is used, not a supplied smooth quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30ActualSliceLevelAtlas Ch30ActualFreePhaseReduction Ch30ActualFiniteLevelSliceAction
open Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow Ch30ActualLiteralImageLevelOrbitQuotient Ch30FiniteStabilizerChart

section Quotient
variable {G D E M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
local notation "TD" => (D→L[ℝ]ℝ)

@[reducible]
def actualOriginalLiteralFixedLevelAction (μ : M→TD) (hμ : IsMomentMap ψ w μ) (c : TD) :
    MulAction G (ActualNativeFixedLevel μ c) :=
  letI := actualBookRegularAction ψ
  actualNativeFixedLevelMulAction μ c (actual_original_phase_moment_action_invariant ψ w μ hμ)

def actualOriginalLiteralFixedLevelOrbitClass (μ : M→TD) (hμ : IsMomentMap ψ w μ) (c : TD)
    (x : ActualNativeFixedLevel μ c) :
    letI := actualOriginalLiteralFixedLevelAction μ hμ c
    ActualNativeOrbitQuotient G (ActualNativeFixedLevel μ c) :=
  letI := actualOriginalLiteralFixedLevelAction μ hμ c
  actualNativeOrbitClass (G:=G) x

theorem actual_original_literal_fixed_level_orbit_class_eq_iff
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (c : TD) (x y : ActualNativeFixedLevel μ c) :
    actualOriginalLiteralFixedLevelOrbitClass μ hμ c x=
      actualOriginalLiteralFixedLevelOrbitClass μ hμ c y ↔
      ∃ b : G,ψ.action b x.val=y.val := by
  letI := actualOriginalLiteralFixedLevelAction μ hμ c
  change actualNativeOrbitClass (G:=G) x=actualNativeOrbitClass (G:=G) y ↔ _
  constructor
  · intro h
    obtain ⟨b,hb⟩ := MulAction.mem_orbit_iff.mp ((actual_native_orbit_class_eq_iff (G:=G) y x).mp h.symm)
    exact ⟨b,congrArg Subtype.val hb⟩
  · rintro ⟨b,hb⟩
    exact ((actual_native_orbit_class_eq_iff (G:=G) y x).mpr ⟨b,Subtype.ext hb⟩).symm

end Quotient

section Original
variable {G D B₁ B₂ X₁ X₂ M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace X₁] [ChartedSpace B₁ X₁] [IsManifold 𝓘(ℝ,B₁) ∞ X₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace X₂] [ChartedSpace B₂ X₂] [IsManifold 𝓘(ℝ,B₂) ∞ X₂]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "K₁S" => ActualStandardLevelCoordinates B₁ TD
local notation "K₂S" => ActualStandardLevelCoordinates B₂ TD
local notation "IK₁" => 𝓘(ℝ,K₁S)
local notation "IK₂" => 𝓘(ℝ,K₂S)

theorem exists_actual_cross_window_same_original_orbit_class_symplectic_overlap
    {ψ : SmoothAction D G ES M} {w : SymplecticForm ES M} (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁)
    (W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂)
    (c : TD) (u : W₁.Level μ c) (v : W₂.Level μ c)
    (hClass : actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨W₁.levelAnchor μ c u,u.property⟩ =
      actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨W₂.levelAnchor μ c v,v.property⟩) :
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    ∃ g : G, ∃ A : ActualCrossWindowPhaseLift (K₁:=K₁S) (K₂:=K₂S)
        ψ (W₁.levelAnchor μ c) (W₂.levelAnchor μ c) g u v,
      IsLocalDiffeomorph IK₁ IK₂ ∞ A.lift ∧
      Form.pullback (E:=K₁S) A.lift (Form.pullback (E:=K₂S) (W₂.levelAnchor μ c) w.form) =
        Form.pullback (E:=K₁S) (Subtype.val : A.domain→W₁.Level μ c)
          (Form.pullback (E:=K₁S) (W₁.levelAnchor μ c) w.form) ∧
      ∀ z : A.domain,
        ψ.stabilizer (W₂.levelAnchor μ c (A.lift z))=ψ.stabilizer (W₁.levelAnchor μ c z.val) ∧
        actualOriginalLiteralFixedLevelOrbitClass μ hμ c
            ⟨W₁.levelAnchor μ c z.val,z.val.property⟩ =
          actualOriginalLiteralFixedLevelOrbitClass μ hμ c
            ⟨W₂.levelAnchor μ c (A.lift z),(A.lift z).property⟩ := by
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  obtain ⟨g,hg⟩ := (actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c _ _).mp hClass
  obtain ⟨A,hD,hβ,hP⟩ := exists_actual_cross_window_literal_symplectic_overlap hω μ hμ hmul W₁ W₂ c u v g hg
  refine ⟨g,A,hD,hβ,fun z=>⟨(hP z).1,?_⟩⟩
  exact (actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c _ _).mpr (hP z).2

end Original

#print axioms actualOriginalLiteralFixedLevelOrbitClass
#print axioms actual_original_literal_fixed_level_orbit_class_eq_iff
#print axioms exists_actual_cross_window_same_original_orbit_class_symplectic_overlap
end CannasHarness.Smooth.Ch30ActualCrossWindow
