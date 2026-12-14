import CannasHarness.Chapter30ActualOriginalRankOneFullSignedPrimitive

/-! Original signed ambient Hamiltonian normal form in true ambient
dimension two. No Moser equation is needed in this case: the actual
closed basic discrepancy on the original zero-dimensional quotient
times the clock is zero as a full two-form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7300000
set_option synthInstance.maxHeartbeats 175000
noncomputable section
open Set Function Topology Manifold Module
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open Ch30ActualBasicBand Ch27NativePullback
open CannasHarness.Chapter29StandardCircleProductManifold

private theorem actual_finite_tangent_above_rank {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (hk : Module.finrank ℝ E<k)
    (A : E [⋀^Fin k]→L[ℝ]ℝ) : A=0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  change A.toAlternatingMap v=0
  apply A.toAlternatingMap.map_linearDependent v
  intro h
  have hle := h.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  exact (not_lt_of_ge hle) hk

variable {K : Type} [Fintype K] [Unique K] {M : Type}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*1)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*1)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*1)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension K 1)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IJ" => 𝓘(ℝ,EL×ℝ)
local instance actualSignedSurfaceRankOneCharts : ChartedSpace D G := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*1)) M}
  {w : SymplecticForm (RealCoordinates (2*1)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "Band(" C ")" => L×Clock(C)

/-- The genuine native open-product diffeomorphism stored in U
already intertwines the two full symplectic forms in dimension
two, for any original prescribed normalized invariant connection.
The same literal moment, original phase action, and original zero
inclusion are preserved. -/
theorem exists_actual_original_signed_surface_ambient_normal_form (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL),Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      (∀ p : L,Form.eval₁ α p (actualNativeStockBandOrbitJet (F:=EL) Act p)=1) →
      ∃ C : CFlow,
        letI : ChartedSpace (EL×ℝ) (Band(C)) := prodChartedSpace EL L ℝ (Clock(C))
        let U := actualRankOneOriginalRawFlowTube hμ c rOK C
        let σ := actualNativeSignedClockModel C.bump.rIn π
          (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form α
        σ.IsSymplectic ∧
          Form.pullback (E:=EL×ℝ) U.map w.form=σ ∧
          σ= -Form.exteriorDerivative (actualNativeBandClockWeightedConnection C.bump.rIn α) ∧
          (∀ x : Band(C),ν (U.map x)=x.2.val) ∧
          (∀ (g : G) (z : L) (t : Clock(C)),
            U.map (actualOriginalFreeLevelAction hμ c (g,z),t)=ψ.action g (U.map (z,t))) ∧
          ∀ z : L,U.map (z,bookNativeBandZero C.bump.rIn C.bump.rIn_pos)=z.val := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  intro α hα hI hN
  obtain ⟨C,_β,Γ,_,_,_,_,_,hΓ,_,_,_,_,_,_⟩ :=
    exists_actual_original_rank_one_full_signed_primitive hμ c hω hFree hP α hα hI hN
  let U := actualRankOneOriginalRawFlowTube hμ c rOK C
  let W := (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form
  let σ := actualNativeSignedClockModel C.bump.rIn π W α
  let A := actualNativeBandClockWeightedConnection C.bump.rIn α
  have hD := (actualRankOneMarkedRealLinearEquiv (I:=K)).toLinearEquiv.finrank_eq
  rw [Module.finrank_self] at hD
  have hE : Module.finrank ℝ EF=0 := by
    rw [finrank_euclideanSpace_fin]
    simp [actualFreeReducedHalfDimension,hD]
  have hEt : Module.finrank ℝ (EF×ℝ)=1 := by
    rw [Module.finrank_prod,hE,Module.finrank_self,zero_add]
  have hW : W=0 := funext fun q=>actual_finite_tangent_above_rank (E:=EF)
    (by rw [hE]; decide) (W q)
  have hZ : Γ=0 := funext fun q=>actual_finite_tangent_above_rank (E:=EF×ℝ)
    (by rw [hEt]; decide) (Γ q)
  have hσ : σ= -Form.exteriorDerivative A := by
    unfold σ actualNativeSignedClockModel
    rw [hW]
    have hz : Form.pullback (E:=EL×ℝ) (fun x : Band(C)=>π x.1) (0 : Form EF Q 2)=0 := by
      funext x
      apply ContinuousAlternatingMap.ext
      intro v
      rfl
    rw [hz,zero_sub]
  have hp : Form.pullback (E:=EL×ℝ) U.map w.form=σ := by
    have hh := hΓ
    rw [hZ] at hh
    have hz : Form.pullback (E:=EL×ℝ) (actualNativeStockClockProjection π C.bump.rIn) (0 : Form (EF×ℝ) (Q×Clock(C)) 2)=0 := by
      funext x
      apply ContinuousAlternatingMap.ext
      intro v
      rfl
    rw [hz] at hh
    change (0 : Form (EL×ℝ) (Band(C)) 2)=Form.pullback (E:=EL×ℝ) U.map w.form+Form.exteriorDerivative A at hh
    rw [hσ]
    exact eq_neg_of_add_eq_zero_left hh.symm
  have hSym : σ.IsSymplectic := by
    rw [←hp]
    refine ⟨native_pullback_smooth U.map U.map_smooth w.form w.isSymplectic.1,
      native_pullback_closed U.map U.map_smooth w.form w.isSymplectic.1 w.isSymplectic.2.1,?_⟩
    intro x u hu
    let J : (EL×ℝ)→L[ℝ]ES := mfderiv IJ IS U.map x
    have hj : Bijective J := U.map_derivative_bijective x
    apply hj.1
    rw [J.map_zero]
    apply w.isSymplectic.2.2 (U.map x) (J u)
    intro v
    obtain ⟨z,rfl⟩ := hj.2 v
    have H := hu z
    rw [book_native_eval_two_form_pullback] at H
    exact H
  exact ⟨C,hSym,hp,hσ,U.clock,actual_rank_one_proper_flow_raw_equivariant hμ c rOK C,U.zero⟩

#print axioms exists_actual_original_signed_surface_ambient_normal_form
end CannasHarness.Smooth.Ch30ActualFullSignedBand
