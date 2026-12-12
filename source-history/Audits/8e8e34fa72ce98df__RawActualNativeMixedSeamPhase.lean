import CannasHarness.Chapter28ActualNativeMixedSeamRelativePhase
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold
namespace RawActualNativeMixedSeamPhase
open CannasHarness.Chapter28ActualNativeMixedSeamRelativePhase
open CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter28FiniteComplexBoundaryPhase
open CannasHarness.Chapter28FiniteComplexRealSlice
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter29StandardCircleProductManifold
abbrev I := Fin 1
abbrev J := Fin 1
abbrev X := J→ℝ
abbrev P := ComplexRadiusProduct I X
abbrev V := RadiusProduct I X
abbrev M := StockMixedCell I J
abbrev G := StockMixedGroup I J
local notation "Iᴹ" => (𝓘(ℝ,CircleProductModel J).prod 𝓘(ℝ,P))

def rawMixedFlip : G := (fun _↦-1,fun _↦-1)
def rawMixedFlipMap (x : M) : M := stockMixedAct rawMixedFlip x

theorem rawMixedFlip_smooth :
    letI := standardCircleProductChartedSpace J
    ContMDiff Iᴹ Iᴹ ∞ rawMixedFlipMap := by
  letI := standardCircleProductChartedSpace J
  letI := standardCircleProductLieGroup J
  have hF : ContMDiff Iᴹ 𝓘(ℝ,CircleProductModel J) ∞ (fun x : M↦rawMixedFlip.1*x.1) :=
    contMDiff_const.mul contMDiff_fst
  let L : P→L[ℝ] P := (ContinuousLinearMap.fst ℝ X (I→ℂ)).prod
    (-(ContinuousLinearMap.snd ℝ X (I→ℂ)))
  have hS : ContMDiff Iᴹ 𝓘(ℝ,P) ∞ (fun x : M↦L x.2) :=
    L.contDiff.contMDiff.comp contMDiff_snd
  have he : (fun x : M↦(rawMixedFlip.1*x.1,L x.2))=rawMixedFlipMap := by
    funext x
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext i
        change -x.2.2 i = ((-1:Circle):ℂ)*x.2.2 i
        simp [neg_mul]
  rw [←he]
  exact hF.prodMk hS

theorem rawMixedFlip_moment (x : M) : actualMixedMoment (rawMixedFlipMap x)=actualMixedMoment x := by
  apply Prod.ext
  · rfl
  · funext i
    apply Subtype.ext
    change ‖(((-1:Circle):ℂ)*x.2.2 i)‖^2 = ‖x.2.2 i‖^2
    rw [norm_mul,Circle.norm_coe,one_mul]

theorem rawMixedFlip_equiv (x : M) (t : G) :
    rawMixedFlipMap (stockMixedAct t x)=stockMixedAct t (rawMixedFlipMap x) := by
  letI := stockMixedAction I J
  change rawMixedFlip • (t•x)=t•(rawMixedFlip•x)
  rw [←mul_smul,←mul_smul,mul_comm]

/-- True mixed boundary test: negative free momentum and zero
collapsed complex coordinate, with genuine native equivariant flip
and both relative C∞ extracted circle phases. -/
theorem raw_mixed_seam_negative_free_zero_radius :
    let p : M := (1,(fun _↦(-1:ℝ),fun _↦(0:ℂ)))
  letI := standardCircleProductChartedSpace J
    ∃ a : V→G,
      (∀ j,ContDiffOn ℝ ∞ (fun z=>(a z).1 j |>.val) (finiteHalfSquaredRadiusBox univ 1)) ∧
      (∀ i,ContDiffOn ℝ ∞ (fun z=>(a z).2 i |>.val) (finiteHalfSquaredRadiusBox univ 1)) ∧
      rawMixedFlipMap p=stockMixedAct (a (finiteComplexSquaredRadius p.2)) p := by
  dsimp only
  let p : M := (1,(fun _↦(-1:ℝ),fun _↦(0:ℂ)))
  letI := standardCircleProductChartedSpace J
  obtain ⟨a,hF,hC,hR⟩ :=
    exists_actualNativeMixedSeamRelativePhase rawMixedFlipMap univ isOpen_univ 1 zero_lt_one
      (rawMixedFlip_smooth.contMDiffOn) (fun x _↦rawMixedFlip_moment x) (fun x _↦rawMixedFlip_equiv x)
  have hP : p∈actualMixedSeamWindow univ 1 := by
    refine ⟨mem_univ _,mem_univ _,?_⟩
    intro i _hi
    change ‖(0:ℂ)‖<1
    simp
  exact ⟨a,hF,hC,hR p hP⟩
end RawActualNativeMixedSeamPhase

#print axioms CannasHarness.Chapter28ActualInvariantSquaredRadiusDescent.actualInvariantSquaredRadiusDescent
#print axioms CannasHarness.Chapter28ActualInvariantSquaredRadiusDescent.actualInvariantSquaredRadiusDescent_contDiffOn
#print axioms CannasHarness.Chapter28ActualInvariantSquaredRadiusDescent.actualInvariantSquaredRadiusDescent_reconstruct
#print axioms CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients.actualMixedSeamWindow
#print axioms CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients.actualMixedSeamFreeSlice
#print axioms CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients.actualMixedSeamCollapsedSlice
#print axioms CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients.actualMixedSeamWindow_momentComponents
#print axioms CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients.exists_actualMixedSeamRelativePhase
#print axioms CannasHarness.Chapter28ActualNativeMixedSeamRelativePhase.actualNativeMixedSeamSlices_contDiffOn
#print axioms CannasHarness.Chapter28ActualNativeMixedSeamRelativePhase.exists_actualNativeMixedSeamRelativePhase
#print axioms RawActualNativeMixedSeamPhase.raw_mixed_seam_negative_free_zero_radius
#print axioms RawActualNativeMixedSeamPhase.rawMixedFlip_smooth
