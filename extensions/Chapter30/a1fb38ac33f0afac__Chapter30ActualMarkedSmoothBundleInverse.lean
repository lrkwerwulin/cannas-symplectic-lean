import CannasHarness.Chapter30ActualMarkedHomBundle

/-! Invert the exact same fibrewise continuous linear map. The
computed operator in each true pair of pulled-back ambient charts
is the CLM inverse, and the reversed Hom chart lifts this smooth
local inverse back into the same original native bundles. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

variable {W Z E M F N : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)
local notation "IK" => 𝓘(ℝ,F→L[ℝ]E)

/-- Pointwise inverse of the actual original fibre map. -/
def actualMarkedLinearFibreInverse (L : Z→E→L[ℝ]F) (z : Z) : F→L[ℝ]E :=
  (L z).inverse

/-- Read the exact inverse in the reversed original frames,
not in a separately chosen smoothly trivial ambient fibre. -/
theorem actual_markedChartLinear_reversedInverse
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (L : Z→E→L[ℝ]F) (p₀ : M) (p₁ : N) (z : Z)
    (hz₀ : z ∈ (actualMarkedAmbientFrame i₀ p₀).baseSet)
    (hz₁ : z ∈ (actualMarkedAmbientFrame i₁ p₁).baseSet)
    (hL : (L z).IsInvertible) :
    (actualMarkedChartLinear i₀ i₁ L p₀ p₁ z).IsInvertible ∧
      actualMarkedNativeChartBack i₁ i₀ (fun x ↦ (actualMarkedChartLinear i₀ i₁ L p₀ p₁ x).inverse)
        p₁ p₀ z = actualMarkedLinearFibreInverse L z := by
  let e₀ := actualMarkedAmbientFrame i₀ p₀
  let e₁ := actualMarkedAmbientFrame i₁ p₁
  let S₀ : E→L[ℝ]E := e₀.symmL ℝ z
  let T₁ : F→L[ℝ]F := e₁.continuousLinearMapAt ℝ z
  let C := T₁.comp ((L z).comp S₀)
  have hS₀ : S₀.IsInvertible :=
    ⟨(e₀.continuousLinearEquivAt ℝ z hz₀).symm,e₀.symm_continuousLinearEquivAt_eq' hz₀⟩
  have hT₁ : T₁.IsInvertible :=
    ⟨e₁.continuousLinearEquivAt ℝ z hz₁,e₁.coe_continuousLinearEquivAt_eq' hz₁⟩
  have hC : C.IsInvertible := hT₁.comp (hL.comp hS₀)
  change C.IsInvertible ∧ S₀.comp (C.inverse.comp T₁) = (L z).inverse
  refine ⟨hC,?_⟩
  ext v
  apply hL.injective
  apply hT₁.injective
  change C (C.inverse (T₁ v)) = T₁ ((L z) ((L z).inverse v))
  rw [hC.self_apply_inverse,hL.self_apply_inverse]

variable [IsManifold 𝓘(ℝ,W) ∞ Z] [FiniteDimensional ℝ E]

/-- The true reversed native Hom section, with the original
fibre inverse in every fibre, is jointly C-infinity. -/
theorem actual_markedLinearInverse_hom_contMDiff
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (L : Z→E→L[ℝ]F)
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L))
    (hI : ∀ z, (L z).IsInvertible) :
    ContMDiff IZ ((IZ).prod IK) ∞
      (actualMarkedHomSection i₁ i₀ (actualMarkedLinearFibreInverse L)) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro z₀
  let p₀ := i₀ z₀
  let p₁ := i₁ z₀
  let e₀ := actualMarkedAmbientFrame i₀ p₀
  let e₁ := actualMarkedAmbientFrame i₁ p₁
  let U := e₀.baseSet ∩ e₁.baseSet
  have hOpen : IsOpen U := e₀.open_baseSet.inter e₁.open_baseSet
  have hz₀ : z₀ ∈ e₀.baseSet :=
    (actual_markedAmbientFrame_mem_iff i₀ p₀ z₀).2 (mem_chart_source E p₀)
  have hz₁ : z₀ ∈ e₁.baseSet :=
    (actual_markedAmbientFrame_mem_iff i₁ p₁ z₀).2 (mem_chart_source F p₁)
  let C := actualMarkedChartLinear i₀ i₁ L p₀ p₁
  have hChart z (hz : z ∈ U) :=
    actual_markedChartLinear_reversedInverse i₀ i₁ L p₀ p₁ z hz.1 hz.2 (hI z)
  have hC : ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ]F) ∞ C U :=
    actual_markedChartLinear_contMDiffOn i₀ i₁ L p₀ p₁ hL
  have hCi : ContMDiffOn IZ IK ∞ (fun z ↦ (C z).inverse) U :=
    actual_contMDiffOn_clmInverse hC (fun z hz ↦ (hChart z hz).1)
  have hBack := actual_markedNativeChartBack_hom_contMDiffOn i₁ i₀ (fun z ↦ (C z).inverse)
    p₁ p₀ U (fun _ hz ↦ ⟨hz.2,hz.1⟩) hCi
  have hEq (z : Z) (hz : z ∈ U) :
      actualMarkedHomSection i₁ i₀ (actualMarkedLinearFibreInverse L) z =
        actualMarkedHomSection i₁ i₀ (actualMarkedNativeChartBack i₁ i₀
          (fun x ↦ (C x).inverse) p₁ p₀) z :=
    congrArg (fun K : F→L[ℝ]E ↦ (⟨z,K⟩ : ActualMarkedHomBundle i₁ i₀)) (hChart z hz).2.symm
  exact (hBack.congr hEq).contMDiffAt (hOpen.mem_nhds ⟨hz₀,hz₁⟩)

/-- The exact reverse evaluation is smooth on the original
total space of the second marked tangent pullback. -/
theorem actual_markedLinearInverse_total_contMDiff
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (L : Z→E→L[ℝ]F)
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L))
    (hI : ∀ z, (L z).IsInvertible) :
    ContMDiff ((IZ).prod IN) ((IZ).prod IM) ∞
      (actualMarkedLinearTotalMap i₁ i₀ (actualMarkedLinearFibreInverse L)) :=
  actual_markedHomSection_smooth_evaluation i₁ i₀ (actualMarkedLinearFibreInverse L)
    (actual_markedLinearInverse_hom_contMDiff i₀ i₁ L hL hI)

#print axioms actual_markedChartLinear_reversedInverse
#print axioms actual_markedLinearInverse_hom_contMDiff
#print axioms actual_markedLinearInverse_total_contMDiff
end CannasHarness.Smooth.Ch30ActualMarkedBundles
