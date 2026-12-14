import CannasHarness.Chapter30MarkedActualRecenteredLevelOverlap

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Topology

section OriginalComparison
variable {G D E N₀ N₁ : Type} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [CompleteSpace N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
  [FiniteDimensional ℝ (D →L[ℝ] ℝ)]
local notation "X" => (E × N₀)
local notation "Y" => (E × N₁)
local notation "Dual" => (D →L[ℝ] ℝ)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)

/-- From the exact #400 comparison and #411 original chart supplier,
the second chart on the given physical opens requires no new rank
assumption, variable kernel, or chart at the new point. -/
theorem audit_original_recenter_for_every_source_point
    (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)
    {A : E → X ≃L[ℝ] Y} {U : Set E} {S₀ : Set X} {S₁ : Set Y} {x : E}
    {B₀ : X → Two} {B₁ : Y → Two'} {μ₀ : X → Dual} {μ₁ : Y → Dual}
    {d e : OpenPartialHomeomorph X Y}
    (H : MarkedActualConstructedMomentRestriction ρ η₀ η₁ A U S₀ S₁ x B₀ B₁ μ₀ μ₁ d e)
    {p : X} (hp : p ∈ e.source) (hμ₀ : ContDiffOn ℝ ∞ μ₀ S₀)
    (hμ₁ : DifferentiableAt ℝ μ₁ (e p)) (hR : Surjective (fderiv ℝ μ₀ p)) :
    let K := (fderiv ℝ μ₀ p).toLinearMap.ker
    ∃ (a : OpenPartialHomeomorph X (Dual × K)) (b : OpenPartialHomeomorph Y (Dual × K)),
      MarkedActualMomentOverlapPair e μ₀ μ₁ (μ₀ p) a b ∧ p ∈ a.source ∧
      ∀ q ∈ a.source,
        let Dq := fderiv ℝ μ₀ q
        ∃ (a' : OpenPartialHomeomorph X (Dual × Dq.toLinearMap.ker))
          (b' : OpenPartialHomeomorph Y (Dual × Dq.toLinearMap.ker)),
          MarkedActualMomentOverlapPair e μ₀ μ₁ (μ₀ q) a' b' ∧
          a'.source = a.source ∧ b'.source = b.source ∧
          q ∈ a'.source ∧ e q ∈ b'.source ∧ a' q = (0,0) ∧ b' (e q) = (0,0) ∧
          Dq.comp (markedActualChartMomentRightInverse a q) = ContinuousLinearMap.id ℝ Dual ∧
          ∀ k : Dq.toLinearMap.ker, fderiv ℝ a' q (k : X) = (0,k) := by
  obtain ⟨a,b,P⟩ := exists_actual_marked_common_regular_moment_charts ρ η₀ η₁ H hp hμ₀ hμ₁ hR
  let C : MarkedActualMomentOverlapPair e μ₀ μ₁ (μ₀ p) a b :=
    ⟨P.sourceIn,P.actualSourceImage,P.sameChartTarget,P.sourceChartSmooth,P.sourceChartInverseSmooth,
      P.targetChartSmooth,P.targetChartInverseSmooth,P.sourceMomentCoordinate,P.targetMomentCoordinate,
      P.sourceComparisonCoordinate,P.inverseChartComparison⟩
  refine ⟨a,b,C,P.sourceContains,?_⟩
  intro q hq
  let Q := markedActualChartKernelRebase C hq
  let r := markedActualCenteredProductHomeomorph Q (a q)
  obtain ⟨C',hS,hS',_,_,hqa,hqb,haq,hbq,hJ,hV,_⟩ :=
    marked_actual_native_kernel_recenter_pair_at C hq
  exact ⟨markedActualPostcomposeChart a r,markedActualPostcomposeChart b r,
    C',hS,hS',hqa,hqb,haq,hbq,hJ,hV⟩

end OriginalComparison

namespace NonlinearShear
private abbrev X := ℝ × ℝ
private def μ (z : X) : ℝ := z.1+z.2^2
private theorem μC : ContDiff ℝ ∞ μ := contDiff_fst.add (contDiff_snd.pow 2)

private def aHomeo : X ≃ₜ X where
  toFun z := (μ z,z.2+μ z)
  invFun z := (z.1-(z.2-z.1)^2,z.2-z.1)
  left_inv z := by
    apply Prod.ext <;> dsimp [μ] <;> ring
  right_inv z := by
    apply Prod.ext <;> dsimp [μ] <;> ring
  continuous_toFun := μC.continuous.prodMk (continuous_snd.add μC.continuous)
  continuous_invFun :=
    (continuous_fst.sub ((continuous_snd.sub continuous_fst).pow 2)).prodMk
      (continuous_snd.sub continuous_fst)

private theorem aSmooth : ContDiff ℝ ∞ (aHomeo : X → X) :=
  μC.prodMk (contDiff_snd.add μC)
private theorem aInverseSmooth : ContDiff ℝ ∞ (aHomeo.symm : X → X) :=
  (contDiff_fst.sub ((contDiff_snd.sub contDiff_fst).pow 2)).prodMk (contDiff_snd.sub contDiff_fst)

private def reflection : X ≃L[ℝ] X :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
private def e : OpenPartialHomeomorph X X := reflection.toHomeomorph.toOpenPartialHomeomorph
private def a : OpenPartialHomeomorph X X := aHomeo.toOpenPartialHomeomorph
private def b : OpenPartialHomeomorph X X :=
  (reflection.symm.toHomeomorph.trans aHomeo).toOpenPartialHomeomorph
private def q : X := (0,1)

private theorem actualPair : MarkedActualMomentOverlapPair e μ μ 0 a b := by
  refine ⟨fun _ _ => mem_univ _,?_,rfl,aSmooth.contDiffOn,aInverseSmooth.contDiffOn,?_,?_,?_,?_,?_,rfl⟩
  · change univ = (reflection : X → X) '' univ
    rw [image_univ,reflection.surjective.range_eq]
  · exact (aSmooth.comp (reflection.symm : X →L[ℝ] X).contDiff).contDiffOn
  · exact ((reflection : X →L[ℝ] X).contDiff.comp aInverseSmooth).contDiffOn
  · intro z _
    change μ z = 0+μ z
    rw [zero_add]
  · intro z _
    change z.1+z.2^2 = 0+(z.1+(-z.2)^2)
    rw [zero_add,neg_sq]
  · intro z _
    change aHomeo (reflection.symm (reflection z)) = aHomeo z
    rw [reflection.symm_apply_apply]

private theorem qMem : q ∈ a.source := mem_univ _

private def delta : X →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
private def inverseJet : X →L[ℝ] X :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ) - (2:ℝ) • delta).prod delta
private theorem center_val : a q = (1,2) := by
  change ((0:ℝ)+1^2,1+(0+1^2)) = (1,2)
  norm_num

private theorem actual_inverse_jet :
    HasFDerivAt a.symm inverseJet (a q) := by
  have he : delta (a q) = 1 := by
    rw [center_val]
    change (2:ℝ)-1 = 1
    norm_num
  have hs : HasFDerivAt (fun z : X => (delta z)^2) ((2:ℝ) • delta) (a q) := by
    simpa only [nsmul_eq_mul,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,he,mul_one]
      using (delta.hasFDerivAt (x := a q)).pow 2
  exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := a q)).sub hs).prodMk delta.hasFDerivAt

private abbrev Dq := (fderiv ℝ μ q)
private abbrev Q := markedActualChartKernelRebase actualPair qMem

/-- For μ(x,y)=x+y² and a's sheared vertical coordinate, the chart
selected right lift of 1 is (3,-1), and the actual old vertical 1
rebases to (-2,1), not to the old coordinate vector. -/
theorem audit_nonlinear_nontrivial_right_split :
    Dq.comp (markedActualChartMomentRightInverse a q) = ContinuousLinearMap.id ℝ ℝ ∧
      markedActualChartMomentRightInverse a q 1 = (3,-1) ∧
      (Q 1 : X) = (-2,1) := by
  refine ⟨marked_actual_chart_moment_right_inverse a μ 0 actualPair.sourceMomentCoordinate
    actualPair.sourceChartSmooth actualPair.sourceChartInverseSmooth qMem,?_,?_⟩
  · rw [marked_actual_chart_moment_right_inverse_value,actual_inverse_jet.fderiv]
    apply Prod.ext <;> norm_num [inverseJet,delta,smul_eq_mul]
  · change (markedActualNativeVerticalEquiv Dq (fderiv ℝ a q) (fderiv ℝ a.symm (a q)) _ 1 : X) = (-2,1)
    rw [marked_actual_native_vertical_equiv_value,actual_inverse_jet.fderiv]
    apply Prod.ext <;> norm_num [inverseJet,delta,smul_eq_mul]

/-- On the actual fixed moment 1, the old coordinate 3 is not the
center. Both ambient charts take it to the true vertical vector
(-2,1) in the new kernel and return it to 3 under the literal inverse. -/
theorem audit_actual_noncenter_overlap_and_inverse :
    let r := markedActualCenteredProductHomeomorph Q (a q)
    let a' := markedActualPostcomposeChart a r
    let b' := markedActualPostcomposeChart b r
    let C' := (marked_actual_native_kernel_recenter_pair_at actualPair qMem).1
    let h : (0:ℝ)+(a q).1 = μ q+0 :=
      (actualPair.sourceMomentCoordinate q qMem).symm.trans (add_zero _).symm
    let τ₀ := markedNativeLevelCoordinateOverlap a a' μ
      actualPair.sourceMomentCoordinate C'.sourceMomentCoordinate h
    let τ₁ := markedNativeLevelCoordinateOverlap b b' μ
      actualPair.targetMomentCoordinate C'.targetMomentCoordinate h
    (3:ℝ) ∈ τ₀.source ∧ (3:ℝ) ∈ τ₁.source ∧
      ((τ₀ 3 : Dq.toLinearMap.ker) : X) = (-2,1) ∧
      ((τ₁ 3 : Dq.toLinearMap.ker) : X) = (-2,1) ∧
      τ₀.symm (Q 1) = 3 ∧ τ₁.symm (Q 1) = 3 := by
  let r := markedActualCenteredProductHomeomorph Q (a q)
  let a' := markedActualPostcomposeChart a r
  let b' := markedActualPostcomposeChart b r
  let C' := (marked_actual_native_kernel_recenter_pair_at actualPair qMem).1
  let h : (0:ℝ)+(a q).1 = μ q+0 :=
    (actualPair.sourceMomentCoordinate q qMem).symm.trans (add_zero _).symm
  let τ₀ := markedNativeLevelCoordinateOverlap a a' μ
    actualPair.sourceMomentCoordinate C'.sourceMomentCoordinate h
  let τ₁ := markedNativeLevelCoordinateOverlap b b' μ
    actualPair.targetMomentCoordinate C'.targetMomentCoordinate h
  obtain ⟨hS,_,hs,_,hf,hf',_,_,_,_,_,_⟩ :=
    marked_actual_native_kernel_recenter_overlap_at actualPair qMem
  have h₀ : (3:ℝ) ∈ τ₀.source := hS.symm ▸ (mem_univ ((a q).1,(3:ℝ)))
  have h₁ : (3:ℝ) ∈ τ₁.source := hs ▸ h₀
  have hC : (3:ℝ)-(a q).2 = 1 := by rw [center_val]; norm_num
  have hv : τ₀ 3 = Q 1 := (hf h₀).trans (congrArg Q hC)
  have hv' : τ₁ 3 = Q 1 := (hf' h₁).trans (congrArg Q hC)
  have hQ : (Q 1 : X) = (-2,1) := audit_nonlinear_nontrivial_right_split.2.2
  exact ⟨h₀,h₁,(congrArg Subtype.val hv).trans hQ,(congrArg Subtype.val hv').trans hQ,
    (congrArg (fun w => τ₀.symm w) hv.symm).trans (τ₀.left_inv h₀),
    (congrArg (fun w => τ₁.symm w) hv'.symm).trans (τ₁.left_inv h₁)⟩

end NonlinearShear

#print axioms marked_actual_product_chart_jet_at
#print axioms marked_actual_chart_moment_right_inverse_value
#print axioms marked_actual_chart_moment_right_inverse
#print axioms markedActualNativeVerticalEquiv
#print axioms marked_actual_native_vertical_equiv_value
#print axioms marked_actual_native_vertical_equiv_inverse_value
#print axioms marked_actual_centered_product_smooth
#print axioms marked_actual_centered_product_hasFDerivAt
#print axioms marked_actual_postcompose_chart_source
#print axioms marked_actual_postcompose_chart_target
#print axioms marked_actual_rebase_moment_chart_pair
#print axioms markedActualChartKernelRebase
#print axioms marked_actual_native_kernel_recenter_pair_at
#print axioms marked_actual_affine_rebase_level_overlap
#print axioms marked_actual_native_kernel_recenter_overlap_at
#print axioms audit_original_recenter_for_every_source_point
#print axioms NonlinearShear.audit_nonlinear_nontrivial_right_split
#print axioms NonlinearShear.audit_actual_noncenter_overlap_and_inverse

end Cannas.ActualCoisotropicAffine
