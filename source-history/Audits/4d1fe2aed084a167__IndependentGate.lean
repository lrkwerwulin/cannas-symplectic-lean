import CannasHarness.Chapter30ActualOriginalEffectiveRegularLevelChart

/-! Raw literal original moment level. No chart, regular stratum,
faithfulness or null condition is supplied. Also test a nontrivial
finite group acting entirely ineffectively: it does not generate
spurious exceptional points after the faithful quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualEffectiveLinearModel.IndependentPrincipal
open Ch30FiniteCoverVolume Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open Ch30ActualLevelIsotropyLinearization Ch30ActualOneLinearOrbitChart Ch30ActualLiteralImageLevelOrbitQuotient

section Original
variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X] [T2Space X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD

theorem raw_original_effective_chart_and_coordinate_conull_principal
    (ψ : SmoothAction D G ES M) (η : SymplecticForm ES M)
    (O₀ : Opens M) (s₀ : X→M) (q : G×X→O₀)
    (hq : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B)) IS ∞ q)
    (hEq : (Subtype.val : O₀→M)∘q=fun t=>ψ.action t.1 (s₀ t.2))
    (H : Subgroup G) [Finite H] [MulAction H X]
    (hC : letI := actualDiagonalSliceAction (S:=X) H; IsQuotientCoveringMap q H)
    (hS : ∀ a : H,ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (fun x : X=>a•x))
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (c : TD) (x : ActualNativeFixedLevel (μ∘s₀) c) :
    let W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B X := ⟨O₀,s₀,q,hq,hEq⟩
    letI := W.levelChart μ c hμ hmul
    letI := W.deckLevelAction H μ hμ c hC
    let hs := fun a : MulAction.stabilizer H x=>W.deckLevel_smooth H μ hμ c hC hmul hS a.val
    let r := actualNativeStabilizerLinearRep x hs
    ∃ C : ActualSeparatedIsotropyLinearization H KS x,
      letI := actualNativeEffectiveTargetAction hs C
      letI : MeasurableSpace KS := borel KS
      ∃ (U : Opens (ActualOriginalLiteralMomentOrbitSpace μ hμ c))
        (e : ActualNativeOrbitQuotient (ActualEffectiveLinearGroup r) (actualIsotropyLinearTarget C)≃ₜU),
        actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₀ x.val,x.property⟩∈U ∧
        FaithfulSMul (ActualEffectiveLinearGroup r) (actualIsotropyLinearTarget C) ∧
        (∀ v : actualIsotropyLinearTarget C,
          let y := (actualIsotropyChartHomeomorph C).symm v
          (e (actualNativeOrbitClass (G:=ActualEffectiveLinearGroup r) v)).val=
              actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₀ y.val.val,y.val.property⟩ ∧
          (v.val∈actualLinearRepRegular (actualEffectiveLinearRep r) →
            ψ.stabilizer (s₀ y.val.val)=r.ker.map (H.subtype.comp (MulAction.stabilizer H x).subtype))) ∧
        ∀ (ν : Measure KS),Measure.IsAddHaarMeasure ν →
          IsOpen (actualNativeEffectiveTargetRegular hs C) ∧ Dense (actualNativeEffectiveTargetRegular hs C) ∧
          ν ((actualIsotropyLinearTarget C:Set KS)\actualLinearRepRegular (actualEffectiveLinearRep r))=0 := by
  let W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B X := ⟨O₀,s₀,q,hq,hEq⟩
  letI := W.levelChart μ c hμ hmul
  letI := W.deckLevelAction H μ hμ c hC
  let hs := fun a : MulAction.stabilizer H x=>W.deckLevel_smooth H μ hμ c hC hmul hS a.val
  obtain ⟨C,O,e,hx,_,hE,hFaith,_,hStab,hν⟩ :=
    exists_actual_original_effective_regular_level_chart W H hC hS μ hμ hmul c x
  letI := actualNativeEffectiveTargetAction hs C
  refine ⟨C,O,e,hx,hFaith,fun v=>⟨hE v,?_⟩,fun ν hh=>?_⟩
  · intro hv
    let y := (actualIsotropyChartHomeomorph C).symm v
    have hy : y∈actualNativeEffectiveSliceRegular hs C := by
      change ((actualIsotropyChartHomeomorph C) ((actualIsotropyChartHomeomorph C).symm v)).val ∈
        actualLinearRepRegular (actualEffectiveLinearRep (actualNativeStabilizerLinearRep x hs))
      rw [Homeomorph.apply_symm_apply]
      exact hv
    exact hStab y hy
  · exact ⟨(hν ν hh).1,(hν ν hh).2.1,(hν ν hh).2.2.1⟩
end Original

section Ineffective
variable {H E : Type*} [Group H] [Nontrivial H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem raw_trivial_rep_nontrivial_kernel_but_all_effective_regular :
    let r : H→*(E≃L[ℝ]E) := 1
    (∃ a : H,a≠1 ∧ a∈r.ker) ∧ actualLinearRepRegular (actualEffectiveLinearRep r)=univ := by
  let r : H→*(E≃L[ℝ]E) := 1
  obtain ⟨a,ha⟩ := exists_ne (1:H)
  refine ⟨⟨a,ha,rfl⟩,Set.eq_univ_of_forall fun y=>?_⟩
  exact (actual_effective_linear_rep_fixed_quotient_iff r y).mpr (fun _ _=>rfl)
end Ineffective

#print axioms raw_original_effective_chart_and_coordinate_conull_principal
#print axioms raw_trivial_rep_nontrivial_kernel_but_all_effective_regular
#print axioms exists_actual_original_effective_regular_level_chart
end CannasHarness.Smooth.Ch30ActualEffectiveLinearModel.IndependentPrincipal
