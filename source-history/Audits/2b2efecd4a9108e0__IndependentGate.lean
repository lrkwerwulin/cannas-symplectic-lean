import CannasHarness.Chapter30ActualOriginalPhaseProductLevelForm

/-! Audit the actual literal-level homeomorphism inverse, and the
two-slot tensor equality from the original signed action at an
arbitrary group point and arbitrary native product tangent vectors. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3350000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualProductLevelForm.Raw
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualSliceLevelAtlas Ch30FiniteCoverVolume

section Inherited
variable {G D B K X E N Y : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ,E) ∞ N] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "IB" => 𝓘(ℝ,B)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,D) IB
local notation "IT" => 𝓘(ℝ,D×K)
local notation "IE" => 𝓘(ℝ,E)

omit [Group G] in
theorem raw_genuine_inherited_level_inverse_and_moment_jet
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (f : G×X→Y) (m : X→Y) (c : Y) (hFact : f=m∘(Prod.snd : G×X→X))
    [ChartedSpace K {x : X // m x=c}]
    (hi : ContMDiff IK IB ∞ (Subtype.val : {x : X // m x=c}→X))
    (hf : letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq; ContMDiff IE 𝓘(ℝ,Y) ∞ f)
    (p : G×{x : X // m x=c}) (v : D×K) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
    let a := (Subtype.val : ActualPhaseMomentLevel f c→G×X)∘(actualPhaseMomentLevelHomeomorph f m hFact c).symm
    ContMDiff IT IE ∞ a ∧
      (mfderiv IE 𝓘(ℝ,Y) f (a p) : E→L[ℝ]Y)
        ((mfderiv IT IE a p : (D×K)→L[ℝ]E) v)=0 := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
  have hk := actual_product_level_inclusion_jet_in_moment_kernel q hq f m c hFact hi hf p
  exact ⟨actual_product_level_inclusion_smooth m c hi q hq,DFunLike.congr_fun hk v⟩

#print axioms raw_genuine_inherited_level_inverse_and_moment_jet
end Inherited

section Original
variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IKS" => 𝓘(ℝ,KS)
local notation "IT" => 𝓘(ℝ,D×KS)

theorem raw_original_form_all_product_points_and_vectors
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O : Opens M) (s : X→M) (q : G×X→O) (hq : IsLocalDiffeomorph IP IS ∞ q)
    (hPhase : (Subtype.val : O→M)∘q=fun t : G×X=>ψ.action t.1 (s t.2)) (c : TD) :
    let m := μ∘s
    ∃ A : ChartedSpace KS {x : X // m x=c},
      letI := A
      ∃ hA : IsManifold IKS ∞ {x : X // m x=c},
        letI := hA
        letI := actualPhaseLevelProductCharts (D:=D) (K:=KS) (G:=G) m c
        ∃ β : SymplecticForm KS {x : X // m x=c},
          β.form=Form.pullback (E:=KS) (s∘(Subtype.val : {x : X // m x=c}→X)) w.form ∧
          ∀ (p : G×{x : X // m x=c}) (u v : D×KS),
            let b : G×{x : X // m x=c}→M := fun t=>ψ.action t.1 (s t.2.val)
            let T : (D×KS)→L[ℝ]ES := mfderiv IT IS b p
            Form.eval₂ w.form (b p) (T u) (T v)=Form.eval₂ β.form p.2 u.2 v.2 := by
  obtain ⟨_,A,hA,β,hβ,_,hProd⟩ :=
    actual_original_signed_phase_product_level_form (n:=n) ψ w hω μ hμ hmul O s q hq hPhase c
  letI := A
  let m := μ∘s
  letI := actualPhaseLevelProductCharts (D:=D) (K:=KS) (G:=G) m c
  let b : G×{x : X // m x=c}→M := fun t=>ψ.action t.1 (s t.2.val)
  let a : G×{x : X // m x=c}→{x : X // m x=c} := Prod.snd
  refine ⟨A,hA,β,hβ,fun p u v=>?_⟩
  have hc := congrArg (fun η : Form (D×KS) (G×{x : X // m x=c}) 2=>Form.eval₂ η p u v) hProd
  change Form.eval₂ (Form.pullback (E:=D×KS) b w.form) p u v =
    Form.eval₂ (Form.pullback (E:=D×KS) a β.form) p u v at hc
  rw [actual_cover_native_form_pullback_eval₂ b w.form p u v,
    actual_cover_native_form_pullback_eval₂ a β.form p u v,
    actual_phase_product_level_snd_jet m c p] at hc
  exact hc

#print axioms raw_original_form_all_product_points_and_vectors
end Original
end CannasHarness.Smooth.Ch30ActualProductLevelForm.Raw
