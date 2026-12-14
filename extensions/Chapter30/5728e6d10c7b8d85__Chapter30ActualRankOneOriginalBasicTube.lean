import CannasHarness.Chapter30ActualNativeBasicClockCoupling
import CannasHarness.Chapter30ActualRankOneOriginalProperFreeFlowTube
import CannasHarness.Chapter30ActualRankOneOriginalReferenceCurvature

/-! The same original first Chern connection and the same genuine
proper transverse flow tube give the actual corrected basic form.
The clock is already centered at the actual reference moment; it
must not be shifted twice. No form normal-form or descent supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
noncomputable section
open Set Function Topology Manifold Filter
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open Ch30ActualPhaseHaar Ch30ActualCrossWindow Ch30ActualBetaBorelGluing Ch30ActualPhaseCoarea
open CannasHarness.Chapter29StandardCircleProductManifold

section NativeOrbitNaturality
variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
local notation "IX" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The true period-one orbit velocity is transported by a smooth
equivariant map, by differentiating equality of the literal orbits. -/
theorem actual_native_stock_equivariant_orbit_jet
    (act : SmoothAction StockCircleModel Circle E X)
    (act' : SmoothAction StockCircleModel Circle F Y)
    (f : X→Y) (hf : ContMDiff IX IY ∞ f)
    (h : ∀ g x,f (act.action g x)=act'.action g (f x)) (x : X) :
    (show E→L[ℝ]F from mfderiv IX IY f x) (actualNativeStockBandOrbitJet (F:=E) act x)=
      actualNativeStockBandOrbitJet (F:=F) act' (f x) := by
  let u : ℝ→X := fun t=>act.action (actualBookCircleExp t) x
  let v : ℝ→Y := fun t=>act'.action (actualBookCircleExp t) (f x)
  have hu := (actual_native_stock_band_period_orbit_smooth act x).mdifferentiableAt (by simp) (x:=0)
  have h0 : u 0=x := actual_native_stock_band_orbit_starts act x
  have he : f∘u=v := funext (fun t=>h (actualBookCircleExp t) x)
  let J (p : X) : E→L[ℝ]F := mfderiv IX IY f p
  have hD := mfderiv_comp (0:ℝ) (hf.mdifferentiableAt (by simp)) hu
  change (show ℝ→L[ℝ]F from mfderiv IR IY (f∘u) 0)=
    (J (u 0)).comp (show ℝ→L[ℝ]E from mfderiv IR IX u 0) at hD
  rw [he,congrArg J h0] at hD
  exact (DFunLike.congr_fun hD (1:ℝ)).symm
end NativeOrbitNaturality

variable {K : Type} [Fintype K] [Unique K] {M : Type} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension K n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IF" => 𝓘(ℝ,EF)
local notation "IJ" => 𝓘(ℝ,EL×ℝ)
local notation "IK" => 𝓘(ℝ,EF×ℝ)
local notation "ID" => 𝓘(ℝ,D)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance actualNativeBasicProductCharts : ChartedSpace D G := standardCircleProductChartedSpace K

/-- The actual original phase action, restricted only by the native
rank-one marking Circle ≃ G; its underlying action is unchanged. -/
def actualOriginalBasicStockAmbientAction
    (ψ : SmoothAction D G ES M) : SmoothAction StockCircleModel Circle ES M := by
  letI := actualRankOneOriginalRealCharts (I:=K)
  exact bookNativeMarkedStockAction (actualRankOneOriginalBookMark (I:=K))
    actual_rank_one_original_book_mark_mul (actualRankOneOriginalRealAmbientAction ψ)

omit [IsManifold 𝓘(ℝ,ES) ∞ M] in
theorem actual_original_basic_stock_ambient_action (ψ : SmoothAction D G ES M)
    (g : Circle) (x : M) :
    (actualOriginalBasicStockAmbientAction ψ).action g x=ψ.action (fun _ : K=>g) x := rfl

omit [IsManifold 𝓘(ℝ,ES) ∞ M] in
/-- Exact calibration to the original native left infinitesimal
generator, not just to an arbitrary nonzero multiple of it. -/
theorem actual_original_basic_ambient_orbit_jet (ψ : SmoothAction D G ES M) (x : M) :
    actualNativeStockBandOrbitJet (actualOriginalBasicStockAmbientAction ψ) x=
      ψ.fundamental (actualStockMarkedPhaseBasis (I:=K) default) x := by
  letI := actualRankOneOriginalRealCharts (I:=K)
  letI := actual_rank_one_original_real_isManifold (I:=K)
  let j := actualRankOneOriginalBookMark (I:=K)
  let A := actualRankOneOriginalRealAmbientAction ψ
  have h := book_native_marked_real_orbit_jet j actual_rank_one_original_book_mark_mul A x
  have hj : bookNativeMarkGain j=1 := actual_rank_one_original_book_mark_gain_one
  rw [hj,one_smul] at h
  exact h.trans (actual_rank_one_real_ambient_direction_one ψ x)

variable [T2Space M]
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hR : ∀ x : ActualNativeFixedLevel μ c,Surjective (show RealCoordinates (2*n)→L[ℝ]
    (CircleProductModel K→L[ℝ]ℝ) from
      mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel K→L[ℝ]ℝ) μ x.val))
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Atlas" => actualRankOneOriginalReferenceStockAtlas hμ c hR hω hFree
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c hR
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "Band(" C ")" => L×Clock(C)
local notation "Curv" => BookNativeStockWeightedReferenceCurvature Atlas

/-- The very same weighted reference connection lives on L, and its
added exact term uses the same true clock in the actual flow tube. -/
def actualRankOneOriginalBasicTubeForm (C : CFlow) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    Curv→Form (EL×ℝ) (Band(C)) 2 := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  intro K0
  let φ := (actualRankOneOriginalRawFlowTube hμ c hR C).map
  exact actualNativeBandBasicCoupling C.bump.rIn φ w.form
    (bookNativeWeightedPrincipalConnection Atlas K0.weights)

theorem actual_rank_one_original_basic_tube_equivariant (C : CFlow) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    ∀ (g : Circle) (x : Band(C)),
      (actualRankOneOriginalRawFlowTube hμ c hR C).map
        ((actualNativeStockClockAction Act C.bump.rIn).action g x)=
          (actualOriginalBasicStockAmbientAction ψ).action g
            ((actualRankOneOriginalRawFlowTube hμ c hR C).map x) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  intro g x
  exact actual_rank_one_proper_flow_raw_equivariant hμ c hR C (fun _ : K=>g) x.1 x.2

/-- Genuine original chart-smoothness, closedness, vertical
annihilation and full-circle invariance on the exact original tube. -/
theorem actual_rank_one_original_basic_closed_tube (C : CFlow) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∀ K0 : Curv,
      let A := actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0
      A.IsSmooth ∧ A.IsClosed ∧
        (∀ (x : Band(C)) (v : EL×ℝ),Form.eval₂ A x
          (actualNativeStockBandOrbitJet (F:=EL×ℝ) (actualNativeStockClockAction Act C.bump.rIn) x) v=0) ∧
        (∀ g : Circle, Form.pullback ((actualNativeStockClockAction Act C.bump.rIn).action g) A=A) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  intro K0
  let U := actualRankOneOriginalRawFlowTube hμ c hR C
  let φ := U.map
  let α := bookNativeWeightedPrincipalConnection Atlas K0.weights
  let amb := actualOriginalBasicStockAmbientAction ψ
  let act := actualNativeStockClockAction Act C.bump.rIn
  have hφ := U.map_smooth
  have hEq := actual_rank_one_original_basic_tube_equivariant hμ c hR C
  have ham (x : M) (v : ES) : Form.eval₂ w.form x
      (actualNativeStockBandOrbitJet (F:=ES) amb x) v=actualTubeScalarDerivative (E:=ES) ν x v := by
    rw [actual_original_basic_ambient_orbit_jet ψ x]
    exact (actual_rank_one_original_tube_clock_left_hamiltonian hμ c x v).symm
  have hJet := actual_native_stock_equivariant_orbit_jet act amb φ hφ hEq
  have hK := actual_native_band_basic_coupling_smooth_closed _ φ hφ w.form w.isSymplectic.1
    w.isSymplectic.2.1 α K0.alpha_smooth
  have hπ : ∀ g z,π ((Act).action g z)=π z := fun g z=>
    actual_original_free_level_action_class hμ c ((fun _ : K=>g),z)
  have hωI : ∀ g,Form.pullback (amb.action g) w.form=w.form :=
    fun g=>hω (fun _ : K=>g)
  have hαI (g : Circle) : Form.pullback ((Act).action g) α=α := by
    funext z
    apply book_native_cech_oneForm_ext_of_eval _ _ z
    intro v
    rw [book_native_eval_one_pullback]
    exact K0.alpha_invariant g z v
  refine ⟨hK.1,hK.2,?_ ,actual_native_band_basic_coupling_invariant _ φ hφ Act amb hEq
    w.form hωI α K0.alpha_smooth hαI⟩
  intro x v
  have hClock : ∀ y : Band(C),ν (φ y)=y.2.val := U.clock
  have hh := actual_native_band_hamiltonian_as_clock _ φ hφ ν
    (actual_rank_one_original_tube_clock_smooth hμ c) hClock
    (actualNativeStockBandOrbitJet (F:=ES) amb) w.form ham Act
    (fun y=>hJet y) x v
  exact actual_native_band_basic_coupling_horizontal _ φ w.form π
    (Atlas).projectionSmooth Act hπ α K0.alpha_smooth K0.alpha_period_one K0.beta
    K0.derivative_eq_pullback x v hh

#print axioms actual_original_basic_ambient_orbit_jet
#print axioms actualRankOneOriginalBasicTubeForm
#print axioms actual_rank_one_original_basic_tube_equivariant
#print axioms actual_rank_one_original_basic_closed_tube
end CannasHarness.Smooth.Ch30ActualBasicBand
