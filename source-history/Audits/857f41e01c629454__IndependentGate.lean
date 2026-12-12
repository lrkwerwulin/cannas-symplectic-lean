import CannasHarness.Chapter30ActualOriginalRegularAmbientLevelIsotropy

/-! Raw checks prove both directions of the fixed-point condition
with the literal group embedding, including the original ambient
action in M and not just an equality in a restricted subtype. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualLiteralAmbientIsotropy.Raw
open Ch30ActualLiteralImageLevelOrbitQuotient Ch30ActualSliceLevelAtlas
open Ch30ActualFiniteLevelSliceAction Ch30FiniteCoverVolume
open Ch30ActualCoverLiouville Ch30FiniteStabilizerChart Ch30ActualNativeOrbitWindow
open Ch30ActualLiteralSliceIsotropy

section LiteralPhase
variable {G L N : Type*} [Group G] [MulAction G N]
theorem raw_exact_phase_fixed_point_iff
    (H : Subgroup G) [MulAction H L] (r : G×L→N)
    (hEq : ∀ (a : G) (p : G×L),r (a*p.1,p.2)=a•r p)
    (hDeck : letI d := actualDiagonalSliceAction (S:=L) H
      letI : SMul H (G×L) := d.toSMul
      ∀ p t : G×L,r p=r t ↔ p∈MulAction.orbit H t)
    (x : L) :
    ∀ g : G,g•r (1,x)=r (1,x) ↔ ∃ a : {h : H // h•x=x},(a.val:G)=g := by
  intro g
  refine (actual_phase_anchor_stabilizer_mem_iff H r hEq hDeck x g).trans ?_
  exact ⟨fun ⟨a,ha,hg⟩=>⟨⟨a,ha⟩,hg⟩,fun ⟨a,ha⟩=>⟨a.val,a.property,ha⟩⟩
#print axioms raw_exact_phase_fixed_point_iff
end LiteralPhase

section Actual
variable {G D E X M V : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace X]

omit [TopologicalSpace X] in
theorem raw_true_ambient_group_and_literal_fixed_points
    (ψ : SmoothAction D G E M) (μ : M→V)
    (O : Opens M) (s : X→M) (H : Subgroup G) [MulAction H X] (q : G×X→O) (c : V)
    (hIso : ActualOriginalLiteralLevelAmbientIsotropy ψ μ O s H q c) :
    ∃ hm : ∀ (a : H) x,μ (s (a•x))=μ (s x),
      letI : MulAction H {x : X // μ (s x)=c} :=
        actualNativeFixedLevelMulAction (μ∘s) c hm
      ∀ x : {x : X // μ (s x)=c},
        (q (1,x.val)).val=s x.val ∧
        ψ.stabilizer (q (1,x.val)).val=(MulAction.stabilizer H x).map H.subtype ∧
        ∀ g : G,ψ.action g (q (1,x.val)).val=(q (1,x.val)).val ↔
          ∃ a : H,a•x.val=x.val ∧ (a:G)=g := by
  obtain ⟨_,_,_,hm,h⟩ := hIso
  letI : MulAction H {x : X // μ (s x)=c} := actualNativeFixedLevelMulAction (μ∘s) c hm
  refine ⟨hm,fun x=>?_⟩
  obtain ⟨he,hs⟩ := h x
  change ψ.stabilizer (q (1,x.val)).val=(MulAction.stabilizer H x).map H.subtype at hs
  refine ⟨he,hs,fun g=>?_⟩
  change g∈ψ.stabilizer (q (1,x.val)).val ↔ _
  rw [hs,Subgroup.mem_map]
  constructor
  · rintro ⟨a,ha,hg⟩
    exact ⟨a,congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp ha),hg⟩
  · rintro ⟨a,ha,hg⟩
    exact ⟨a,MulAction.mem_stabilizer_iff.mpr (Subtype.ext ha),hg⟩

#print axioms raw_true_ambient_group_and_literal_fixed_points
end Actual

section Original
variable {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem raw_original_regular_point_actual_ambient_subgroup
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hR : Surjective (mfderiv IS Iμ μ p : ES→L[ℝ]TD))
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) :
    letI := actualBookRegularAction ψ
    ∃ A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=ES) p,
      letI := actualBookRegularSliceAction ψ p A
      ∃ (V : Opens A.slice) (hV : ∀ (a : ψ.stabilizer p) x,a•x∈V ↔ x∈V),
        letI := actualRestrictedSliceAction (ψ.stabilizer p) (V:Set A.slice) hV
        ∃ (W : Opens V) (hW : ∀ (a : ψ.stabilizer p) (x : V),a•x∈W ↔ x∈W),
          ∃ hO : IsOpen (actualSliceOrbitImage (G:=G) (A.inclusion∘(Subtype.val : V→A.slice)) (W:Set V)),
            letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
            letI := actualRestrictedSliceAction (ψ.stabilizer p) (W:Set V) hW
            let O : Opens M := ⟨_,hO⟩
            let Q : G×W→O := actualSliceOrbitProjection (G:=G) (A.inclusion∘(Subtype.val : V→A.slice)) (W:Set V)
            let s : W→M := fun x=>A.inclusion x.val.val
            ψ.orbit p⊆(O:Set M) ∧
            (letI := actualFiniteSliceDeckAction (ψ.stabilizer p) (W:Set V) hW
             IsQuotientCoveringMap Q (ψ.stabilizer p)) ∧
            IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,A.normal)) IS ∞ Q ∧
            ∀ c : TD,ActualOriginalFiniteImageLevelIsotropyPatches ψ μ O s (ψ.stabilizer p) Q c ∧
              ActualOriginalLiteralLevelAmbientIsotropy ψ μ O s (ψ.stabilizer p) Q c :=
  exists_actual_original_regular_literal_level_ambient_isotropy (n:=n) ψ w hω μ hμ p hR hmul

#print axioms raw_original_regular_point_actual_ambient_subgroup
end Original
end CannasHarness.Smooth.Ch30ActualLiteralAmbientIsotropy.Raw
