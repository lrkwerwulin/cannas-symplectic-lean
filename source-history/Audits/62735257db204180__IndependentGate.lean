import CannasHarness.Chapter30ActualOriginalCrossWindowStabilizerEquivariance

/-! Independent raw audit: literal two original finite deck
covers, literal original quotient equality, and smooth actual
deck actions supply the comparison. No stabilizer identification,
small window, effectivity or derivative equality is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow.IndependentIsotropy
open Ch30FiniteCoverVolume Ch30ActualSliceLevelAtlas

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
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "K₁S" => ActualStandardLevelCoordinates B₁ TD
local notation "K₂S" => ActualStandardLevelCoordinates B₂ TD
local notation "IK₁" => 𝓘(ℝ,K₁S)
local notation "IK₂" => 𝓘(ℝ,K₂S)

theorem actual_original_two_deck_actions_raw_overlap_isotropy
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O₁ O₂ : Opens M) (s₁ : X₁→M) (s₂ : X₂→M)
    (q₁ : G×X₁→O₁) (q₂ : G×X₂→O₂)
    (hQ₁ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B₁)) IS ∞ q₁)
    (hQ₂ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B₂)) IS ∞ q₂)
    (hEq₁ : (Subtype.val : O₁→M)∘q₁=fun t=>ψ.action t.1 (s₁ t.2))
    (hEq₂ : (Subtype.val : O₂→M)∘q₂=fun t=>ψ.action t.1 (s₂ t.2))
    (H₁ H₂ : Subgroup G) [Finite H₁] [MulAction H₁ X₁] [MulAction H₂ X₂]
    (hC₁ : letI := actualDiagonalSliceAction (S:=X₁) H₁; IsQuotientCoveringMap q₁ H₁)
    (hC₂ : letI := actualDiagonalSliceAction (S:=X₂) H₂; IsQuotientCoveringMap q₂ H₂)
    (hS₁ : ∀ k : H₁,ContMDiff 𝓘(ℝ,B₁) 𝓘(ℝ,B₁) ∞ (fun x : X₁=>k•x))
    (hS₂ : ∀ k : H₂,ContMDiff 𝓘(ℝ,B₂) 𝓘(ℝ,B₂) ∞ (fun x : X₂=>k•x))
    (c : TD) (u : ActualNativeFixedLevel (μ∘s₁) c) (v : ActualNativeFixedLevel (μ∘s₂) c)
    (hSame : actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₁ u.val,u.property⟩ =
      actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₂ v.val,v.property⟩) :
    let W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hEq₁⟩
    let W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hEq₂⟩
    let K := ψ.stabilizer (W₁.levelAnchor μ c u)
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    Finite K ∧ ψ.stabilizer (s₂ v.val)=K ∧
    ∃ (h₁ : K≤H₁) (h₂ : K≤H₂),
      letI := W₁.commonDeckLevelAction H₁ μ hμ c hC₁ K h₁
      letI := W₂.commonDeckLevelAction H₂ μ hμ c hC₂ K h₂
      ∃ (g : G) (A : ActualCrossWindowPhaseLift (K₁:=K₁S) (K₂:=K₂S)
            ψ (W₁.levelAnchor μ c) (W₂.levelAnchor μ c) g u v)
        (V : Opens (W₁.Level μ c)) (_hv : u∈V) (hV : (V:Set (W₁.Level μ c))⊆A.domain)
        (hInv : ∀ (k : K) (x : W₁.Level μ c),k•x∈V ↔ x∈V),
        (∀ (k : K) (x : V),
          let y : A.domain := ⟨x.val,hV x.property⟩
          let z : A.domain := ⟨k•x.val,hV ((hInv k x.val).mpr x.property)⟩
          A.phase z=A.phase y ∧ A.lift z=k•A.lift y) ∧
        (∀ k : K,
          (mfderiv IK₁ IK₁ (fun y : W₁.Level μ c=>k•y) u : K₁S→L[ℝ]K₁S)=ContinuousLinearMap.id ℝ K₁S ↔
          (mfderiv IK₂ IK₂ (fun y : W₂.Level μ c=>k•y) v : K₂S→L[ℝ]K₂S)=ContinuousLinearMap.id ℝ K₂S) := by
  let W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hEq₁⟩
  let W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hEq₂⟩
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  let K := ψ.stabilizer (W₁.levelAnchor μ c u)
  obtain ⟨hFin,he,h₁,h₂,hsm₁,hsm₂,hu,hv,g,A,_,_,_,⟨P⟩,J,_,_,hKer⟩ :=
    exists_actual_original_cross_window_common_stabilizer_overlap hω μ hμ hmul W₁ W₂ H₁ H₂
      hC₁ hC₂ hS₁ hS₂ c u v hSame
  letI := W₁.commonDeckLevelAction H₁ μ hμ c hC₁ K h₁
  letI := W₂.commonDeckLevelAction H₂ μ hμ c hC₂ K h₂
  refine ⟨hFin,he,h₁,h₂,g,A,P.carrier,P.center_mem,P.subset_domain,P.invariant,
    fun k x=>P.agrees k x.val x.property,fun k=>?_⟩
  change actualCrossWindowPointJet (V:=K₁S) u k=ContinuousLinearMap.id ℝ K₁S ↔
    actualCrossWindowPointJet (V:=K₂S) v k=ContinuousLinearMap.id ℝ K₂S
  rw [←mem_actualCrossWindowPointJetKernel u hsm₁ hu k,←mem_actualCrossWindowPointJetKernel v hsm₂ hv k,hKer]

end Original

section IneffectiveCalibration
variable {H V L : Type*} [Group H] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace L] [ChartedSpace V L] [MulAction H L]

/-- This case deliberately keeps every ineffective element. -/
theorem raw_trivial_point_action_has_whole_jet_kernel
    (u : L) (hs : ∀ k : H,ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun x : L=>k•x))
    (h : ∀ (k : H) (x : L),k•x=x) :
    actualCrossWindowPointJetKernel u hs (fun k=>h k u)=⊤ := by
  ext k
  rw [mem_actualCrossWindowPointJetKernel]
  have he : (fun x : L=>k•x)=(id : L→L) := funext (h k)
  unfold actualCrossWindowPointJet
  rw [he,mfderiv_id]
  exact ⟨fun _=>Subgroup.mem_top k,fun _=>rfl⟩
end IneffectiveCalibration

#print axioms actual_original_two_deck_actions_raw_overlap_isotropy
#print axioms raw_trivial_point_action_has_whole_jet_kernel
#print axioms exists_actual_original_cross_window_common_stabilizer_overlap
end CannasHarness.Smooth.Ch30ActualCrossWindow.IndependentIsotropy
