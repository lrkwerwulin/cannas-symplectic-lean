import CannasHarness.Chapter30ActualCrossWindowOriginalOrbitClass

/-! Raw audit from two literal original phase coverings.
No transition, level atlas, inverse, or reduced tensor is supplied.
The comparison is checked on its true open source in the original
quotient, including its actual full ambient point stabilizers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow.IndependentAudit
open Ch30FiniteCoverVolume Ch30ActualSliceLevelAtlas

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
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "K₁S" => ActualStandardLevelCoordinates B₁ TD
local notation "K₂S" => ActualStandardLevelCoordinates B₂ TD
local notation "IK₁" => 𝓘(ℝ,K₁S)
local notation "IK₂" => 𝓘(ℝ,K₂S)

theorem actual_original_same_level_raw_two_window_inverse_and_form
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O₁ O₂ : Opens M) (s₁ : X₁→M) (s₂ : X₂→M)
    (q₁ : G×X₁→O₁) (q₂ : G×X₂→O₂)
    (hQ₁ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B₁)) IS ∞ q₁)
    (hQ₂ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B₂)) IS ∞ q₂)
    (hEq₁ : (Subtype.val : O₁→M)∘q₁=fun t=>ψ.action t.1 (s₁ t.2))
    (hEq₂ : (Subtype.val : O₂→M)∘q₂=fun t=>ψ.action t.1 (s₂ t.2))
    (c : TD) (u : ActualNativeFixedLevel (μ∘s₁) c) (v : ActualNativeFixedLevel (μ∘s₂) c)
    (hSame : actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₁ u.val,u.property⟩ =
      actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₂ v.val,v.property⟩) :
    let W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hEq₁⟩
    let W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hEq₂⟩
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    ∃ (U : Opens (W₁.Level μ c)) (hu : u∈U)
        (C : PartialDiffeomorph IK₁ IK₂ U (W₂.Level μ c) ∞),
      ⟨u,hu⟩∈C.source ∧ C ⟨u,hu⟩=v ∧
      ∀ z∈C.source,
        C.symm (C z)=z ∧
        (Form.pullback (E:=K₁S) (C : U→W₂.Level μ c)
          (Form.pullback (E:=K₂S) (s₂∘(Subtype.val : W₂.Level μ c→X₂)) w.form)) z =
          (Form.pullback (E:=K₁S) (Subtype.val : U→W₁.Level μ c)
            (Form.pullback (E:=K₁S) (s₁∘(Subtype.val : W₁.Level μ c→X₁)) w.form)) z ∧
        ψ.stabilizer (s₂ (C z).val)=ψ.stabilizer (s₁ z.val.val) ∧
        actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₂ (C z).val,(C z).property⟩ =
          actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₁ z.val.val,z.val.property⟩ := by
  let W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hEq₁⟩
  let W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hEq₂⟩
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  obtain ⟨g,A,hA,hβ,hP⟩ :=
    exists_actual_cross_window_same_original_orbit_class_symplectic_overlap hω μ hμ hmul W₁ W₂ c u v hSame
  let p : A.domain := ⟨u,A.center_mem⟩
  obtain ⟨C,hC,hEq⟩ := hA p
  have hCv : C p=v := (hEq hC).symm.trans A.lift_center
  refine ⟨A.domain,A.center_mem,C,hC,hCv,fun z hz=>⟨C.left_inv hz,?_,?_,?_⟩⟩
  · let β₂ := Form.pullback (E:=K₂S) (W₂.levelAnchor μ c) w.form
    have hG : (C : A.domain→W₂.Level μ c)=ᶠ[𝓝 z] A.lift :=
      Filter.eventuallyEq_of_mem (C.open_source.mem_nhds hz) (fun _ hy=>(hEq hy).symm)
    have ht : (Form.pullback (E:=K₁S) (C : A.domain→W₂.Level μ c) β₂) z =
        (Form.pullback (E:=K₁S) A.lift β₂) z := by
      apply ContinuousAlternatingMap.ext
      intro x
      change β₂ (C z) ((mfderiv IK₁ IK₂ C z : K₁S→L[ℝ]K₂S)∘x)=
        β₂ (A.lift z) ((mfderiv IK₁ IK₂ A.lift z : K₁S→L[ℝ]K₂S)∘x)
      rw [hG.eq_of_nhds,hG.mfderiv_eq (I:=IK₁) (I':=IK₂)]
    exact ht.trans (congrFun hβ z)
  · exact (congrArg (fun y : W₂.Level μ c=>ψ.stabilizer (s₂ y.val)) (hEq hz)).symm.trans (hP z).1
  · exact (congrArg (fun y : W₂.Level μ c=>
      actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₂ y.val,y.property⟩) (hEq hz)).symm.trans (hP z).2.symm

#print axioms actual_original_same_level_raw_two_window_inverse_and_form
#print axioms exists_actual_cross_window_same_original_orbit_class_symplectic_overlap
#print axioms exists_actual_cross_window_literal_symplectic_overlap
end CannasHarness.Smooth.Ch30ActualCrossWindow.IndependentAudit
