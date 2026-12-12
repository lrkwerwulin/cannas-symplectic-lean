import CannasHarness.Chapter28ActualNativeOpenSymplecticGerms
import CannasHarness.Chapter28ActualRelativeSeamCocycleDerivation
import CannasHarness.Chapter28ActualRelativeGaugeSymplecticCriterion
import CannasHarness.Chapter28ActualGlobalNativeSymplecticMomentGlue
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 28000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualSymplecticSeamPhaseSymmetry
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeOpenSymplecticGerms
open CannasHarness.Chapter28ActualNativeLocalFormTransport
open CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
open CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue
open CannasHarness.Chapter28ActualIntrinsicRelativeGaugeJet
open CannasHarness.Chapter28ActualRelativeGaugeSymplecticCriterion
open CannasHarness.Chapter28ActualRelativeClosedPhaseDefect
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualMarkedPhaseCurvature
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualRelativeSeamCocycleDerivation
open CannasHarness.Chapter28ActualGlobalNativeSymplecticMomentGlue

variable {E F M N K J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace F N] [Fintype K] [MulAction (K→Circle) N]
  [ContinuousSMul (K→Circle) N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴺ" => 𝓘(ℝ,F)
local notation "Iᵀ" => 𝓘(ℝ,CircleProductModel K)

/-- An actual smooth relative phase representing a seam between the
original true local symplectic comparisons is intrinsically
symplectic on the original overlap. Neither its symmetry nor the
existence of an open ambient extension is assumed. -/
theorem actualSymplecticSeam_nativeGauge_preserves
    (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (Iᵀ.prod Iᴺ) Iᴺ ∞ (fun p : T×N↦p.1•p.2))
    (Ω : Form E M 2) (Ψ : Form F N 2)
    (μ : M→V) (ν : N→V) (hμ : ContMDiff Iᴹ 𝓘(ℝ,V) ∞ μ) (hν : ContMDiff Iᴺ 𝓘(ℝ,V) ∞ ν)
    (hInvN : ∀ a : T,∀y,ν (a•y)=ν y) (S : Set V) (hN : ∀y,ν y∈S)
    (U : J→Set V) (hU : ∀i,IsOpen (U i)) (D : ActualMomentOpenComparisons μ ν U)
    (hLocalF : ∀i,ContMDiff Iᴹ Iᴺ ∞
      (fun x:actualNativeMomentOpen μ hμ.continuous (U i) (hU i)=>(D.patch i x:N)))
    (hLocalG : ∀i,ContMDiff Iᴺ Iᴹ ∞
      (fun y:actualNativeMomentOpen ν hν.continuous (U i) (hU i)=>((D.patch i).symm y:M)))
    (hLocalSym : ∀i,
      Form.pullback (E:=E) (F:=F)
        (fun x:actualNativeMomentOpen μ hμ.continuous (U i) (hU i)=>(D.patch i x:N)) Ψ =
      Form.pullback (E:=E) (F:=E)
        (Subtype.val : actualNativeMomentOpen μ hμ.continuous (U i) (hU i)→M) Ω)
    (i j : J) (a : V→T)
    (ha : ∀ k,ContDiffOn ℝ ∞ (fun x=>(a x k:ℂ)) (S∩(U i∩U j)))
    (hTrans : ∀ (x : M) (hi : μ x∈U i) (hj : μ x∈U j),
      (D.patch j ⟨x,hj⟩:N)=a (μ x)•(D.patch i ⟨x,hi⟩:N))
    (y : N) (hy : ν y∈U i∩U j) :
    Form.pullback (actualNativeRelativeGauge ν a) Ψ y=Ψ y := by
  let V₀ (l : J) := actualNativeMomentOpen μ hμ.continuous (U l) (hU l)
  let W₀ (l : J) := actualNativeMomentOpen ν hν.continuous (U l) (hU l)
  let O := U i∩U j
  have hO : IsOpen O := (hU i).inter (hU j)
  let X := actualNativeMomentOpen μ hμ.continuous O hO
  let Y := actualNativeMomentOpen ν hν.continuous O hO
  let y₀ : W₀ i := ⟨y,hy.1⟩
  let x₀ : V₀ i := (D.patch i).symm y₀
  have hmy : μ (x₀:M)=ν y := D.symm_moment i y₀
  let x : X := ⟨x₀.val,by
    change μ (x₀:M)∈U i∩U j
    rwa [hmy]⟩
  have hXi : X≤V₀ i := fun _ h↦h.1
  have hXj : X≤V₀ j := fun _ h↦h.2
  let fi : X→N := fun z↦(D.patch i (TopologicalSpace.Opens.inclusion hXi z):N)
  let fj : X→N := fun z↦(D.patch j (TopologicalSpace.Opens.inclusion hXj z):N)
  let C := actualNativeRelativeGauge ν a
  have hfx : fi x=y := congrArg Subtype.val ((D.patch i).apply_symm_apply y₀)
  have hF : ContMDiff Iᴹ Iᴺ ∞ fi := (hLocalF i).comp (contMDiff_inclusion hXi)
  have hT : C ∘ fi=fj := by
    funext z
    change a (ν (fi z))•fi z=fj z
    rw [D.moment i (TopologicalSpace.Opens.inclusion hXi z)]
    exact (hTrans z.val z.property.1 z.property.2).symm
  let A : Y≃ₜY := actualMomentTargetGauge ν hν.continuous hInvN S O hN a
    (actualRelativeCircleProductPhase_continuousOn a (S∩O) ha)
  have hA : ContMDiff Iᴺ Iᴺ ∞ A.symm :=
    (actualNativeRelativeMomentTargetGauge_smooth Iᴺ hAct ν hν hInvN S O hO hN a ha).2
  have hCD : MDifferentiableAt Iᴺ Iᴺ C (fi x) := by
    have hY : ν (fi x)∈O := hfx.symm ▸ hy
    let p : Y := ⟨fi x,hY⟩
    have hC : ContMDiff Iᴺ Iᴺ ∞ (fun z : Y↦C z) := contMDiff_subtype_val.comp hA
    exact ((contMDiffAt_subtype_iff (x:=p)).mp (hC p)).mdifferentiableAt (by simp)
  have hPull (l : J) (hl : X≤V₀ l) :
      Form.pullback (E:=E) (F:=F)
        (fun z : X↦(D.patch l (TopologicalSpace.Opens.inclusion hl z):N)) Ψ x = Ω (x:M) := by
    let b : V₀ l→N := fun z↦(D.patch l z:N)
    let d : X→V₀ l := TopologicalSpace.Opens.inclusion hl
    change Form.pullback (E:=E) (F:=F) (b∘d) Ψ x=_
    rw [actualNativeForm_pullback_comp_at (E:=E) (F:=E) (G:=F) d b Ψ x
        (((contMDiff_inclusion (I:=Iᴹ) (n:=∞) hl) x).mdifferentiableAt (by simp))
        (((hLocalF l) (d x)).mdifferentiableAt (by simp))]
    rw [show Form.pullback (E:=E) (F:=F) b Ψ =
      Form.pullback (E:=E) (F:=E) (Subtype.val : V₀ l→M) Ω from hLocalSym l]
    change (Form.pullback (E:=E) (F:=E) (Subtype.val : V₀ l→M) Ω (d x)).compContinuousLinearMap
      (mfderiv Iᴹ Iᴹ d x)=_
    rw [actualNativeForm_openSubtype_pullback (V₀ l) (d x) Ω,actualNativeOpensInclusion_mfderiv hl x]
    apply ContinuousAlternatingMap.ext
    intro w
    rfl
  have hFi : Form.pullback (E:=E) (F:=F) fi Ψ x=Ω (x:M) := hPull i hXi
  have hFj : Form.pullback (E:=E) (F:=F) fj Ψ x=Ω (x:M) := hPull j hXj
  let eF : V₀ i→W₀ i := D.patch i
  let eG : W₀ i→V₀ i := (D.patch i).symm
  let ei : Diffeomorph Iᴹ Iᴺ (V₀ i) (W₀ i) ∞ :=
    ⟨(D.patch i).toEquiv,(ContMDiff.subtypeVal_comp_iff (W₀ i) eF).mp (hLocalF i),
      (ContMDiff.subtypeVal_comp_iff (V₀ i) eG).mp (hLocalG i)⟩
  have hSurj : Surjective (mfderiv Iᴹ Iᴺ fi x : E→L[ℝ]F) :=
    actualNativeOpenPatchDiffeomorph_ambientDerivative_surjective hXi ei x
  have hEq : Form.pullback (E:=E) (F:=F) fi (Form.pullback (E:=F) (F:=F) C Ψ) x =
      Form.pullback (E:=E) (F:=F) fi Ψ x := by
    rw [←actualNativeForm_pullback_comp_at (E:=E) (F:=F) (G:=F) fi C Ψ x
      ((hF x).mdifferentiableAt (by simp)) hCD,hT,hFj,hFi]
  have h := actualNativeForm_at_eq_of_surjective_pullback fi x (Form.pullback (E:=F) (F:=F) C Ψ) Ψ hSurj hEq
  rwa [hfx] at h

end CannasHarness.Chapter28ActualSymplecticSeamPhaseSymmetry
