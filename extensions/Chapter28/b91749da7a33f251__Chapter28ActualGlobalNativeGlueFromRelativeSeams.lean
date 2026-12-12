import CannasHarness.Chapter28ActualSymplecticSeamPhaseSymmetry
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 27000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualGlobalNativeGlueFromRelativeSeams
open CannasHarness.Chapter28ActualGlobalNativeSymplecticMomentGlue
open CannasHarness.Chapter28ActualSymplecticSeamPhaseSymmetry
open CannasHarness.Chapter28ActualRelativeSeamCocycleDerivation
open CannasHarness.Chapter28ActualRelativeClosedPhaseDefect
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeLocalFormTransport
open CannasHarness.Chapter28ActualRelativeGaugeSymplecticCriterion
open CannasHarness.Chapter28ActualIntrinsicRelativeGaugeJet
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualRelativePhaseSymplecticCorrection
open CannasHarness.Chapter28ActualMarkedPhaseCurvature
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
open CannasHarness.Chapter28ActualGlobalSmoothMultiplicativeMomentGlue
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
open CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue

variable {E F M N K J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace F N]
  [Fintype K] [Fintype J] [DecidableEq K]
  [MulAction (K→Circle) M] [MulAction (K→Circle) N] [ContinuousSMul (K→Circle) N]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴺ" => 𝓘(ℝ,F)
local notation "Iᵀ" => 𝓘(ℝ,CircleProductModel K)

/-- Actual global native symplectomorphism from genuine local
comparisons and actual relative-smooth phase representations, without
assuming their cocycle identity or symplectic logarithmic symmetry.
Both are derived from the same original local maps and genuine
interior level geometry. The actual local comparisons and existence
of their smooth relative phase representations remain hypotheses. -/
theorem exists_actual_global_native_symplectic_moment_glue_of_relative_seams
    (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (Iᵀ.prod Iᴺ) Iᴺ ∞ (fun p : T×N↦p.1•p.2))
    (Ω : SymplecticForm E M) (Ψ : SymplecticForm F N)
    (hPres : ∀ t : T,∀ y : N,Form.pullback (fun z : N↦t•z) Ψ.form y=Ψ.form y)
    (μ : M→V) (ν : N→V) (hμ : ContMDiff Iᴹ 𝓘(ℝ,V) ∞ μ) (hν : ContMDiff Iᴺ 𝓘(ℝ,V) ∞ ν)
    (hInvM : ∀ a : T,∀ x,μ (a•x)=μ x) (hInvN : ∀ a : T,∀ y,ν (a•y)=ν y)
    (hHam : ∀ (r : V) (y : N) (w : F),mfderiv Iᴺ 𝓘(ℝ,ℝ) (fun z↦cornerDot (ν z) r) y w=
      Ψ.form y ![actualStockPeriodGenerator (K:=K) (E:=F) y r,w])
    (S : Set V) (hS : IsCompact S) (hConv : Convex ℝ S) (hInt : (interior S).Nonempty)
    (hM : ∀ x,μ x∈S) (hN : ∀ y,ν y∈S)
    (hCoverInteriorM : ∀q∈interior S,∃p : M,μ p=q)
    (hFreeInteriorN : ∀y,ν y∈interior S→Injective (fun a : T↦a•y))
    (hSubInteriorN : ∀q∈interior S,∃y : N,ν y=q ∧
      Surjective (mfderiv Iᴺ 𝓘(ℝ,V) ν y : F→L[ℝ]V))
    (U : J→Set V) (hU : ∀ i,IsOpen (U i)) (hCover : S⊆⋃ i,U i)
    (D : ActualMomentOpenComparisons μ ν U)
    (hLocalF : ∀i,ContMDiff Iᴹ Iᴺ ∞
      (fun x:actualNativeMomentOpen μ hμ.continuous (U i) (hU i)=>(D.patch i x:N)))
    (hLocalG : ∀i,ContMDiff Iᴺ Iᴹ ∞
      (fun y:actualNativeMomentOpen ν hν.continuous (U i) (hU i)=>((D.patch i).symm y:M)))
    (hLocalSym : ∀i,
      Form.pullback (E:=E) (F:=F) (fun x:actualNativeMomentOpen μ hμ.continuous (U i) (hU i)=>(D.patch i x:N)) Ψ.form =
      Form.pullback (E:=E) (F:=E) (Subtype.val : actualNativeMomentOpen μ hμ.continuous (U i) (hU i)→M) Ω.form)
    (hEquiv : ∀i (a : T) (x : M) (hx : μ x∈U i) (hax : μ (a•x)∈U i),
      (D.patch i ⟨a•x,hax⟩:N)=a•(D.patch i ⟨x,hx⟩:N))
    (g : J→J→V→T)
    (hg : ∀ i j k,ContDiffOn ℝ ∞ (fun x=>(g i j x k:ℂ)) ((S∩U i)∩U j))
    (hTrans : ∀ i j (x : M) (hi : μ x∈U i) (hj : μ x∈U j),
      (D.patch j ⟨x,hj⟩:N)=g i j (μ x)•(D.patch i ⟨x,hi⟩:N)) :
    ∃ e : Diffeomorph Iᴹ Iᴺ M N ∞,(∀x,ν (e x)=μ x) ∧
      (∀a : T,∀x,e (a•x)=a•e x) ∧ IsSymplectomorphism Ω Ψ e := by
  have hG := actualRelativeSeamCocycle_of_freeInterior μ ν S hConv hInt hCoverInteriorM hFreeInteriorN
    U hU D g hg hTrans
  have hSym (i j : J) (q : V) (hq : q∈S∩(U i∩U j)) (u v : V) :
      cornerDot v (actualMarkedPhaseLog S (g i j) q u)=cornerDot u (actualMarkedPhaseLog S (g i j) q v) := by
    have ha (k : K) : ContDiffOn ℝ ∞ (fun x=>(g i j x k:ℂ)) (S∩(U i∩U j)) := by
      simpa only [inter_assoc] using hg i j k
    have hGauge (y : N) (hy : ν y∈U i∩U j) :
        Form.pullback (actualNativeRelativeGauge ν (g i j)) Ψ.form y=Ψ.form y :=
      actualSymplecticSeam_nativeGauge_preserves hAct Ω.form Ψ.form μ ν hμ hν hInvN S hN
        U hU D hLocalF hLocalG hLocalSym i j (g i j) ha (hTrans i j) y hy
    have hZ := actualRelativeGauge_defect_zero_of_interior_submersions hAct Ψ.form hPres ν hν hInvN
      hHam S (U i∩U j) hConv hInt ((hU i).inter (hU j)) hN (g i j) ha
      (fun r hr↦hSubInteriorN r hr.1) hGauge q hq
    exact (actualMarkedPhaseCurvature_zero_iff (actualMarkedPhaseLog S (g i j) q)).mp hZ u v
  exact exists_actual_global_native_symplectic_moment_glue hAct Ω Ψ hPres μ ν hμ hν hInvM hInvN
    hHam S hS hConv hInt hM hN U hU hCover D hLocalF hLocalG hLocalSym hEquiv g hg hG hTrans hSym
end CannasHarness.Chapter28ActualGlobalNativeGlueFromRelativeSeams
