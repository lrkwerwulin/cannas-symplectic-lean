import CannasHarness.Chapter30ActualFixedLevelInheritedAction
import CannasHarness.Chapter30ActualFiniteLevelProductDeckPreservesForm
import CannasHarness.Chapter30ActualOriginalPhaseProductLevelForm

/-! For the actual equivariant slice, the inherited moment-level
action acts by native diffeomorphisms and preserves the same signed
slice pullback. The proved whole-product tensor identity is used
with the actual equal physical orbit images of the two sections. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualSliceLevelAtlas
open Ch30ActualProductLevelForm Ch30ActualSliceReducedForm Ch30FiniteCoverVolume

section Data
variable {H K E X M Y : Type*} [Group H] [MulAction H X]
  [TopologicalSpace X] [TopologicalSpace M]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
local notation "IK" => 𝓘(ℝ,K)

def ActualNativeLevelSlicePreservingForm (m : X→Y) (c : Y) (s : X→M)
    (η₀ : Form E M 2) : Prop :=
  ∃ (hInv : ∀ (a : H) (x : X),m (a•x)=m x)
    (A : ChartedSpace K (ActualNativeFixedLevel m c)),
    letI := A
    letI := actualNativeFixedLevelMulAction m c hInv
    ∃ hA : IsManifold IK ∞ (ActualNativeFixedLevel m c),
      letI := hA
      ∃ β : SymplecticForm K (ActualNativeFixedLevel m c),
        β.form=Form.pullback (E:=K) (s∘(Subtype.val : ActualNativeFixedLevel m c→X)) η₀ ∧
        ∀ a : H,∃ T : Diffeomorph IK IK (ActualNativeFixedLevel m c) (ActualNativeFixedLevel m c) ∞,
          (T : ActualNativeFixedLevel m c→ActualNativeFixedLevel m c)=(fun x=>a•x) ∧
          Form.pullback T β.form=β.form
end Data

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
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IKS" => 𝓘(ℝ,KS)
local notation "IT" => 𝓘(ℝ,D×KS)

theorem actual_original_phase_slice_action_preserves_form
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O : Opens M) (s : X→M) (q : G×X→O) (hq : IsLocalDiffeomorph IP IS ∞ q)
    (hPhase : (Subtype.val : O→M)∘q=fun t : G×X=>ψ.action t.1 (s t.2))
    (H : Subgroup G) [MulAction H X]
    (hSm : ∀ a : H,ContMDiff IB IB ∞ (fun x : X=>a•x))
    (hEq : ∀ (a : H) (x : X),s (a•x)=ψ.action a.val (s x))
    (c : TD) :
    ActualNativeLevelSlicePreservingForm (H:=H) (K:=KS) (μ∘s) c s w.form := by
  let m := μ∘s
  have hInv (a : H) (x : X) : m (a•x)=m x :=
    (congrArg μ (hEq a x)).trans (actual_original_phase_moment_action_invariant ψ w μ hμ a.val (s x))
  let j : O→M := Subtype.val
  let F := j∘q
  have hj : IsLocalDiffeomorph IS IS ∞ j := actual_dh_open_inclusion_local_diff O
  have hF : IsLocalDiffeomorph IP IS ∞ F := fun y=>(hq y).comp IS M (hj (q y))
  obtain ⟨hm,hRank⟩ := actual_native_phase_slice_moment_submersion ψ w μ hμ hmul s F hF hPhase
  letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
  letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq (actual_dh_original_open_symplectic (n:=n) w O)
  let f := μ∘F
  obtain ⟨_,_,_,hPres,hHam,hFact⟩ :=
    actual_signed_phase_cover_free_hamiltonian (n:=n) ψ w hω μ hμ hmul O s q hq hPhase
  let hR (x : ActualNativeFixedLevel m c) := hRank x.val
  let hDim := actual_native_fixed_level_standard_finrank m c hR
  let A := actualNativeFixedLevelChartedSpace m hm c hR hDim
  letI := A
  let hA : IsManifold IKS ∞ (ActualNativeFixedLevel m c) :=
    actual_native_fixed_level_isManifold m hm c hR hDim
  letI := hA
  letI := actualPhaseLevelProductCharts (D:=D) (K:=KS) (G:=G) m c
  letI := actualNativeFixedLevelMulAction m c hInv
  have hi := actual_native_fixed_level_inclusion_smooth m hm c hR hDim
  obtain ⟨β,hβ,_⟩ := actual_canonical_phase_slice_reduced_form hmul q hq f m c hm hFact hR wUp hHam
  have hOr := actual_original_phase_slice_unit_pullback_eq ψ w O s q hq hPhase m c hi
  let b : G×ActualNativeFixedLevel m c→M := fun x=>ψ.action x.1 (s x.2.val)
  let a := actualPhaseProductLevelInclusion (G:=G) m c
  have hbEq : F∘a=b := funext fun t=>congrFun hPhase (a t)
  have hFa : ContMDiff IS IS ∞ F :=
    hj.contMDiff.comp (actual_cover_adapted_local_diffeomorph IP q hq).contMDiff
  have hb : ContMDiff IT IS ∞ b := hbEq ▸ (hFa.comp (actual_product_level_inclusion_smooth m c hi q hq))
  have hP := actual_phase_product_level_native_tensor_pullback hmul q hq f m c hFact hi wUp hHam hPres
  have hPhysical := actual_original_phase_product_level_signed_cover_pullback ψ w O s q hq hPhase m c hi
  have hProd : Form.pullback (E:=D×KS) b w.form =
      Form.pullback (E:=D×KS) (Prod.snd : G×ActualNativeFixedLevel m c→ActualNativeFixedLevel m c) β.form :=
    hPhysical.trans (hP.trans (congrArg (fun η : Form KS (ActualNativeFixedLevel m c) 2=>
      Form.pullback (E:=D×KS) (Prod.snd : G×ActualNativeFixedLevel m c→ActualNativeFixedLevel m c) η) hβ.symm))
  refine ⟨hInv,A,hA,β,hβ.trans hOr,fun k=>?_⟩
  let T := actualNativeFixedLevelActionDiffeomorph m hm c hR hDim hInv hSm k
  have hPhaseEq (x : ActualNativeFixedLevel m c) : b ((k⁻¹:H).val,T x)=b (1,x) := by
    change ψ.action ((k⁻¹:H).val) (s (k•x.val))=ψ.action 1 (s x.val)
    rw [hEq k x.val,←ψ.mul]
    exact congrArg (fun g : G=>ψ.action g (s x.val)) (inv_mul_cancel (k:G))
  exact ⟨T,rfl,actual_product_level_same_phase_map_preserves_slice_form m c w.form β.form b hb hProd
    (k⁻¹:H).val T T.contMDiff hPhaseEq⟩

#print axioms ActualNativeLevelSlicePreservingForm
#print axioms actual_original_phase_slice_action_preserves_form
end CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction
