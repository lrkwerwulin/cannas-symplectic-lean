import CannasHarness.Chapter30ActualMomentWindowCanonicalLevel

/-! For two different original phase windows, take a genuine
target local inverse at the unit representative. A fixed ambient
translation followed by that inverse yields a genuine *varying*
phase and a smooth map between the actual literal slice levels. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30ActualSliceLevelAtlas Ch30ActualFreePhaseReduction Ch30ActualFiniteLevelSliceAction
open Ch30FiniteCoverVolume

section Data
variable {G D E M K₁ K₂ L₁ L₂ : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [TopologicalSpace L₁] [ChartedSpace K₁ L₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂] [TopologicalSpace L₂] [ChartedSpace K₂ L₂]

structure ActualCrossWindowPhaseLift
    (ψ : SmoothAction D G E M) (a₁ : L₁→M) (a₂ : L₂→M) (g : G) (u : L₁) (v : L₂) where
  domain : Opens L₁
  center_mem : u∈domain
  phase : domain→G
  lift : domain→L₂
  phase_center : phase ⟨u,center_mem⟩=1
  lift_center : lift ⟨u,center_mem⟩=v
  phase_smooth : ContMDiff 𝓘(ℝ,K₁) 𝓘(ℝ,D) ∞ phase
  lift_smooth : ContMDiff 𝓘(ℝ,K₁) 𝓘(ℝ,K₂) ∞ lift
  original_anchor : ∀ z : domain,ψ.action (phase z) (a₂ (lift z))=ψ.action g (a₁ z.val)

end Data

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
local notation "IB₂" => 𝓘(ℝ,B₂)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "K₁S" => ActualStandardLevelCoordinates B₁ TD
local notation "K₂S" => ActualStandardLevelCoordinates B₂ TD
local notation "IK₁" => 𝓘(ℝ,K₁S)
local notation "IK₂" => 𝓘(ℝ,K₂S)

theorem exists_actual_cross_window_literal_phase_lift
    {ψ : SmoothAction D G ES M} {w : SymplecticForm ES M}
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁) (W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂)
    (c : TD) (u : W₁.Level μ c) (v : W₂.Level μ c) (g : G)
    (hAnchor : ψ.action g (W₁.levelAnchor μ c u)=W₂.levelAnchor μ c v) :
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    Nonempty (ActualCrossWindowPhaseLift (K₁:=K₁S) (K₂:=K₂S) ψ (W₁.levelAnchor μ c) (W₂.levelAnchor μ c) g u v) := by
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  let a : W₁.Level μ c→M := ψ.action g∘W₁.levelAnchor μ c
  have ha : ContMDiff IK₁ IS ∞ a :=
    ψ.smooth.comp (contMDiff_const.prodMk (W₁.levelAnchor_smooth μ c hμ hmul))
  let p : G×X₂ := (1,v.val)
  have hb := W₂.ambient_localDiff p
  let C := hb.localInverse
  have hB : a u=W₂.ambient p := hAnchor.trans (W₂.ambient_unit v.val).symm
  let U : Opens (W₁.Level μ c) := ⟨a⁻¹'C.source,C.open_source.preimage ha.continuous⟩
  have hu : u∈U := by
    change a u∈C.source
    rw [hB]
    exact hb.localInverse_mem_source
  let j : U→G×X₂ := fun z=>C (a z.val)
  have hj : ContMDiff IK₁ ((ID).prod IB₂) ∞ j := by
    intro z
    have hz : a z.val∈C.source := z.property
    exact (C.contMDiffOn.contMDiffAt (C.open_source.mem_nhds hz)).comp z
      ((ha.comp contMDiff_subtype_val) z)
  have hJ (z : U) : W₂.ambient (j z)=a z.val := hb.localInverse_right_inv z.property
  have hj₀ : j ⟨u,hu⟩=p := by
    change C (a u)=p
    rw [hB]
    exact hb.localInverse_left_inv hb.localInverse_mem_target
  have hFact := actual_original_phase_moment_factors ψ w μ hμ W₂.slice W₂.ambient W₂.projection_eq
  have hm (z : U) : W₂.moment μ (j z).2=c := calc
    W₂.moment μ (j z).2=μ (W₂.ambient (j z)) := (congrFun hFact (j z)).symm
    _=μ (a z.val) := congrArg μ (hJ z)
    _=μ (W₁.levelAnchor μ c z.val) :=
      actual_original_phase_moment_action_invariant ψ w μ hμ g _
    _=c := z.val.property
  let t := actualNativeFixedLevelLift (W₂.moment μ) c (Prod.snd∘j) hm
  have ht : ContMDiff IK₁ IK₂ ∞ t :=
    W₂.levelLift_smooth μ c hμ hmul (Prod.snd∘j) (contMDiff_snd.comp hj) hm
  refine ⟨⟨U,hu,Prod.fst∘j,t,congrArg Prod.fst hj₀,Subtype.ext (congrArg Prod.snd hj₀),
    contMDiff_fst.comp hj,ht,fun z=>?_⟩⟩
  exact (W₂.ambient_apply (j z)).symm.trans (hJ z)

#print axioms ActualCrossWindowPhaseLift
#print axioms exists_actual_cross_window_literal_phase_lift
end CannasHarness.Smooth.Ch30ActualCrossWindow
