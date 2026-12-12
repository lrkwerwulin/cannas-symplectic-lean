import CannasHarness.Chapter30ActualIsotropyLinearOrbitModel
import CannasHarness.Chapter30ActualIsotropyPointwiseSymplecticJet
import CannasHarness.Chapter30ActualOriginalPhaseSliceActionPreservesForm
import CannasHarness.Chapter30ActualOriginalOpenMomentImageAction

/-! On the true original image and literal slice level, combine
the previous exact quotient identification with the true smooth
and symplectic action of the same finite group. The chart's
original open quotient portion and the tensor at its center
are both identified, but no constancy of the form is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualOneLinearOrbitChart
open Ch30ActualLiteralImageLevelOrbitQuotient Ch30ActualSliceLevelAtlas
open Ch30ActualFiniteLevelSliceAction Ch30ActualLevelIsotropyLinearization Ch30FiniteStabilizerChart

variable {G D E K X M V : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [TopologicalSpace X]
local notation "IK" => 𝓘(ℝ,K)

def ActualOriginalLiteralLevelOneChartLinearModel
    (ψ : SmoothAction D G E M) (μ : M→V)
    (O : Opens M) (s : X→M) (H : Subgroup G) [MulAction H X]
    (q : G×X→O) (c : V) (η : Form E M 2) : Prop :=
  ∃ (hO : ∀ (a : G) (x : O),ψ.action a x.val∈O)
    (hF : (μ∘(Subtype.val : O→M))∘q=(μ∘s)∘(Prod.snd : G×X→X)),
    letI := actualOriginalPhaseImageAction ψ O hO
    let ν := μ∘(Subtype.val : O→M)
    let m := μ∘s
    let L := ActualNativeFixedLevel m c
    ∃ (hν : ∀ (g : G) z,ν (g•z)=ν z) (hm : ∀ (a : H) x,m (a•x)=m x)
      (A : ChartedSpace K L),
      letI := A
      letI := actualNativeFixedLevelMulAction ν c hν
      letI := actualNativeFixedLevelMulAction m c hm
      let r := actualPhaseMomentLevelProjection q ν m hF c
      ∃ hA : IsManifold IK ∞ L,
        letI := hA
        ∃ β : SymplecticForm K L,
          β.form=Form.pullback (E:=K) (s∘(Subtype.val : L→X)) η ∧
          ∃ hs : ∀ a : H,ContMDiff IK IK ∞ (fun u : L=>a•u),
            ∀ x : L, ∃ C : ActualSeparatedIsotropyLinearization H K x,
              (∀ a : MulAction.stabilizer H x,
                (β.form x : K [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap (actualStabilizerNativeJet (E:=K) x a)=β.form x) ∧
              ActualIsotropyChartOriginalQuotientModel C (fun a=>hs a.val)
                (fun u : L=>actualNativeOrbitClass (G:=G) (r (1,u)))

theorem actual_original_literal_level_one_chart_linear_model [T2Space X]
    (ψ : SmoothAction D G E M) (μ : M→V)
    (O : Opens M) (s : X→M) (H : Subgroup G) [Finite H] [MulAction H X]
    (q : G×X→O) (c : V) (η : Form E M 2)
    (hOld : ActualOriginalFiniteImageLevelOrbitQuotientData ψ μ O s H q c)
    (hLevel : ActualNativeLevelSlicePreservingForm (H:=H) (K:=K) (μ∘s) c s η) :
    ActualOriginalLiteralLevelOneChartLinearModel (K:=K) ψ μ O s H q c η := by
  obtain ⟨hO,hF,hν,hm₀,_,_,_,e,_,hBack⟩ := hOld
  obtain ⟨hm,A,hA,β,hβ,hT⟩ := hLevel
  letI := actualOriginalPhaseImageAction ψ O hO
  let ν := μ∘(Subtype.val : O→M)
  let m := μ∘s
  let L := ActualNativeFixedLevel m c
  letI := A
  letI := hA
  letI := actualNativeFixedLevelMulAction ν c hν
  letI := actualNativeFixedLevelMulAction m c hm
  have hData (a : H) :
      ContMDiff IK IK ∞ (fun u : L=>a•u) ∧ Form.pullback (fun u : L=>a•u) β.form=β.form := by
    obtain ⟨T,hEq,hP⟩ := hT a
    exact ⟨hEq ▸ T.contMDiff,hEq ▸ hP⟩
  let hs (a : H) : ContMDiff IK IK ∞ (fun u : L=>a•u) := (hData a).1
  letI : ContinuousConstSMul H L := ⟨fun a=>(hs a).continuous⟩
  refine ⟨hO,hF,hν,hm,A,hA,β,hβ,hs,fun x=>?_⟩
  obtain ⟨C⟩ := exists_actual_separated_isotropy_linearization x (fun a=>hs a.val)
  have hModel := actual_isotropy_chart_model_to_original_patch C (fun a=>hs a.val) e
  exact ⟨C,fun a=>actual_isotropy_jet_preserves_tensor_at_fixed_point β.form x a (hData a.val).2,
    (funext hBack) ▸ hModel⟩

#print axioms actual_original_literal_level_one_chart_linear_model
end CannasHarness.Smooth.Ch30ActualOneLinearOrbitChart
