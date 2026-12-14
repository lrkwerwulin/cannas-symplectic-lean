import CannasHarness.Chapter30MarkedActualNeighboringRegularMomentCharts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Manifold Topology

section SameRetained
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

-- Exact prior moment/symplectic comparison H, at two independently
-- centered actual charts. Check the SAME signed transport on both
-- ambient models and BOTH true inverse entry domains.
theorem audit_exact_same_comparison_signed_pair
    (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)
    {A : E → X ≃L[ℝ] Y} {U : Set E} {S₀ : Set X} {S₁ : Set Y} {x : E}
    {B₀ : X → Two} {B₁ : Y → Two'} {μ₀ : X → Dual} {μ₁ : Y → Dual}
    {d e : OpenPartialHomeomorph X Y}
    (H : MarkedActualConstructedMomentRestriction ρ η₀ η₁ A U S₀ S₁ x B₀ B₁ μ₀ μ₁ d e)
    {p q : X} (hp : p ∈ e.source) (hq : q ∈ e.source)
    (hμ₀ : ContDiffOn ℝ ∞ μ₀ S₀)
    (hμ₁p : DifferentiableAt ℝ μ₁ (e p)) (hμ₁q : DifferentiableAt ℝ μ₁ (e q))
    (hpR : Surjective (fderiv ℝ μ₀ p)) (hqR : Surjective (fderiv ℝ μ₀ q))
    {t s : Dual} (h : μ₀ p+t = μ₀ q+s) :
    let K₀ := (fderiv ℝ μ₀ p).ker
    let K₁ := (fderiv ℝ μ₀ q).ker
    ∃ (a₀ : OpenPartialHomeomorph X (Dual × K₀)) (b₀ : OpenPartialHomeomorph Y (Dual × K₀))
      (a₁ : OpenPartialHomeomorph X (Dual × K₁)) (b₁ : OpenPartialHomeomorph Y (Dual × K₁))
      (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ (μ₀ p) a₀ b₀)
      (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ (μ₀ q) a₁ b₁),
      let τ₀ := markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h
      let τ₁ := markedNativeLevelCoordinateOverlap b₀ b₁ μ₁ C₀.targetMomentCoordinate C₁.targetMomentCoordinate h
      p ∈ a₀.source ∧ q ∈ a₁.source ∧
      τ₀.source = τ₁.source ∧ τ₀.target = τ₁.target ∧ EqOn τ₀.symm τ₁.symm τ₀.target ∧
      ∀ u ∈ τ₀.source, fderiv ℝ τ₀ u = fderiv ℝ τ₁ u ∧
        (markedNativeLevelPullback b₁ s B₁ (τ₁ u)).compContinuousLinearMap (fderiv ℝ τ₁ u) =
        markedNativeLevelPullback a₀ t B₀ u := by
  obtain ⟨a₀,b₀,D₀⟩ := exists_actual_marked_common_regular_moment_charts ρ η₀ η₁ H hp hμ₀ hμ₁p hpR
  obtain ⟨a₁,b₁,D₁⟩ := exists_actual_marked_common_regular_moment_charts ρ η₀ η₁ H hq hμ₀ hμ₁q hqR
  let C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ (μ₀ p) a₀ b₀ :=
    ⟨D₀.sourceIn,D₀.actualSourceImage,D₀.sameChartTarget,D₀.sourceChartSmooth,D₀.sourceChartInverseSmooth,
      D₀.targetChartSmooth,D₀.targetChartInverseSmooth,D₀.sourceMomentCoordinate,D₀.targetMomentCoordinate,
      D₀.sourceComparisonCoordinate,D₀.inverseChartComparison⟩
  let C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ (μ₀ q) a₁ b₁ :=
    ⟨D₁.sourceIn,D₁.actualSourceImage,D₁.sameChartTarget,D₁.sourceChartSmooth,D₁.sourceChartInverseSmooth,
      D₁.targetChartSmooth,D₁.targetChartInverseSmooth,D₁.sourceMomentCoordinate,D₁.targetMomentCoordinate,
      D₁.sourceComparisonCoordinate,D₁.inverseChartComparison⟩
  refine ⟨a₀,b₀,a₁,b₁,C₀,C₁,D₀.sourceContains,D₁.sourceContains,
    actual_matched_regular_level_overlap_source C₀ C₁ h,
    actual_matched_regular_level_overlap_target C₀ C₁ h,
    actual_matched_regular_level_overlap_inverse C₀ C₁ h,?_⟩
  intro u hu
  have hBase := actual_matched_moment_level_slice_signed_pullback ρ η₀ η₁ H D₀ t
  obtain ⟨_,hD,_,_,hB⟩ := actual_matched_regular_level_overlap_signed_restriction C₀ C₁ h hBase u hu
  exact ⟨hD,hB⟩

end SameRetained

namespace NonlinearCenters
private abbrev X := ℝ × ℝ
private abbrev D := ℝ →L[ℝ] ℝ
private def dual : ℝ →L[ℝ] D :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
private def μ (z : X) : D := dual (z.1+z.2^2)
private def reflNormal : X ≃L[ℝ] X :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
private def e : OpenPartialHomeomorph X X := reflNormal.toHomeomorph.toOpenPartialHomeomorph
private abbrev K₀ := (fderiv ℝ μ (0:X)).ker

private theorem dual_eval (r v : ℝ) : dual r v = r*v := rfl

private theorem dual_surj : Surjective dual := by
  intro f
  refine ⟨f 1,?_⟩
  apply ContinuousLinearMap.ext
  intro ξ
  rw [dual_eval,mul_comm]
  calc
    ξ*f 1 = f (ξ • (1:ℝ)) := by rw [map_smul,smul_eq_mul]
    _ = f ξ := by rw [smul_eq_mul,mul_one]

private theorem μ_diff : ContDiff ℝ ∞ μ :=
  dual.contDiff.comp (contDiff_fst.add (contDiff_snd.pow 2))

private theorem μ_fderiv (z : X) : HasFDerivAt μ
    (dual.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ) +
      ((2*z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) z := by
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hs : HasFDerivAt (fun p : X => (S p)^2) ((2*S z) • S) z := by
    have hp := (S.hasFDerivAt (x := z)).pow 2
    simpa only [nsmul_eq_mul, Nat.cast_ofNat, show (2:ℕ)-1=1 by decide, pow_one] using hp
  have hz : S z = z.2 := rfl
  rw [hz] at hs
  exact dual.hasFDerivAt.comp z ((F.hasFDerivAt (x := z)).add hs)

private theorem μ_rank (z : X) : Surjective (fderiv ℝ μ z) := by
  intro f
  obtain ⟨y,hy⟩ := dual_surj f
  refine ⟨(y,0),?_⟩
  rw [(μ_fderiv z).fderiv]
  change dual (y+(2*z.2)*0) = f
  simpa only [mul_zero,add_zero] using hy

private theorem μ_test (u v : ℝ) :
    (fderiv ℝ μ (u,v) (0,1)) 1 = 2*v := by
  rw [(μ_fderiv (u,v)).fderiv]
  change dual (0+(2*v)*1) 1 = 2*v
  rw [dual_eval,mul_one,mul_one,zero_add]

private theorem μ₀vec : fderiv ℝ μ (0:X) (0,1) = 0 := by
  rw [(μ_fderiv (0:X)).fderiv]
  change dual (0+(2*0)*1) = 0
  norm_num

private theorem actual_e_smooth : ContDiffOn ℝ ∞ e e.source :=
  (reflNormal : X →L[ℝ] X).contDiff.contDiffOn
private theorem actual_e_inverse_smooth : ContDiffOn ℝ ∞ e.symm e.target :=
  (reflNormal.symm : X →L[ℝ] X).contDiff.contDiffOn
private theorem actual_e_match : EqOn (μ ∘ e) μ e.source := by
  intro p _
  change dual (p.1+(-p.2)^2) = dual (p.1+p.2^2)
  rw [neg_sq]
private theorem actual_first :
    ∃ (a b : OpenPartialHomeomorph X (D × K₀)),
      MarkedActualMomentOverlapPair e μ μ (μ 0) a b ∧ (0:X) ∈ a.source := by
  obtain ⟨a,b,C⟩ := exists_actual_common_regular_moment_charts_from_maps e μ μ
    actual_e_smooth actual_e_inverse_smooth actual_e_match (mem_univ _) μ_diff.contDiffOn
    (μ_rank 0) (μ_rank (e 0))
  exact ⟨a,b,⟨C.sourceIn,C.actualSourceImage,C.sameChartTarget,C.sourceChartSmooth,C.sourceChartInverseSmooth,
    C.targetChartSmooth,C.targetChartInverseSmooth,C.sourceMomentCoordinate,C.targetMomentCoordinate,
    C.sourceComparisonCoordinate,C.inverseChartComparison⟩,C.sourceContains⟩

private theorem actual_nearby_distinct_center
    (a : OpenPartialHomeomorph X (D × K₀)) (h0 : (0:X) ∈ a.source) :
    ∃ d : ℝ, 0 < d ∧ (d,d) ∈ a.source := by
  let f : ℝ → X := fun s => (s,s)
  have hO : IsOpen (f ⁻¹' a.source) := a.open_source.preimage (continuous_id.prodMk continuous_id)
  have h0' : (0:ℝ) ∈ f ⁻¹' a.source := h0
  obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp hO 0 h0'
  refine ⟨r/2,half_pos hr,hR ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]
  exact half_lt_self hr

-- Genuine variable kernels: the same ambient tangent (0,1) is
-- in Dμ(0)'s kernel and is not in Dμ(q)'s as soon as q.2 > 0.
-- The original comparison reflects the second coordinate.
-- The same nonzero moment value crosses the two exact IFT centers.
theorem audit_nonlinear_distinct_moment_and_kernels :
    ∃ (a₀ b₀ : OpenPartialHomeomorph X (D × K₀))
      (C₀ : MarkedActualMomentOverlapPair e μ μ (μ 0) a₀ b₀) (q : X) (hq : q ∈ a₀.source),
      μ q ≠ μ 0 ∧ fderiv ℝ μ (0:X) (0,1) = 0 ∧ fderiv ℝ μ q (0,1) ≠ 0 ∧
      ∃ (a₁ b₁ : OpenPartialHomeomorph X (D × (fderiv ℝ μ q).ker))
        (C₁ : MarkedActualMomentOverlapPair e μ μ (μ q) a₁ b₁),
        let h : μ (0:X)+(a₀ q).1 = μ q+0 :=
          (C₀.sourceMomentCoordinate q hq).symm.trans (add_zero (μ q)).symm
        let τ₀ := markedNativeLevelCoordinateOverlap a₀ a₁ μ
          C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h
        let τ₁ := markedNativeLevelCoordinateOverlap b₀ b₁ μ
          C₀.targetMomentCoordinate C₁.targetMomentCoordinate h
        (a₀ q).2 ∈ τ₀.source ∧ (a₀ q).2 ∈ τ₁.source ∧
          τ₀ (a₀ q).2 = 0 ∧ τ₁ (a₀ q).2 = 0 ∧ τ₁.symm 0 = (a₀ q).2 := by
  obtain ⟨a₀,b₀,C₀,h₀⟩ := actual_first
  obtain ⟨δ,hδ,hq⟩ := actual_nearby_distinct_center a₀ h₀
  let q : X := (δ,δ)
  have hVal : μ q ≠ μ 0 := by
    intro h
    have j := congrArg (fun v : D => v 1) h
    change dual (δ+δ^2) 1 = dual (0+0^2) 1 at j
    rw [dual_eval,dual_eval] at j
    have hs : 0 < δ+δ^2 := add_pos_of_pos_of_nonneg hδ (sq_nonneg δ)
    exact (ne_of_gt hs) (by simpa using j)
  have hOther : fderiv ℝ μ q (0,1) ≠ 0 := by
    intro h
    have j := congrArg (fun v : D => v 1) h
    change (fderiv ℝ μ (δ,δ) (0,1)) 1 = 0 at j
    rw [μ_test] at j
    linarith
  have hqb : e q ∈ b₀.source := C₀.actualSourceImage.symm ▸ mem_image_of_mem e hq
  have hR := marked_actual_moment_chart_surjective_at a₀ μ (μ 0) C₀.sourceMomentCoordinate
    C₀.sourceChartSmooth C₀.sourceChartInverseSmooth hq
  have hR' := marked_actual_moment_chart_surjective_at b₀ μ (μ 0) C₀.targetMomentCoordinate
    C₀.targetChartSmooth C₀.targetChartInverseSmooth hqb
  obtain ⟨a₁,b₁,A₁⟩ := exists_actual_common_regular_moment_charts_from_maps e μ μ
    actual_e_smooth actual_e_inverse_smooth actual_e_match (C₀.sourceIn hq) μ_diff.contDiffOn hR hR'
  let C₁ : MarkedActualMomentOverlapPair e μ μ (μ q) a₁ b₁ :=
    ⟨A₁.sourceIn,A₁.actualSourceImage,A₁.sameChartTarget,A₁.sourceChartSmooth,A₁.sourceChartInverseSmooth,
      A₁.targetChartSmooth,A₁.targetChartInverseSmooth,A₁.sourceMomentCoordinate,A₁.targetMomentCoordinate,
      A₁.sourceComparisonCoordinate,A₁.inverseChartComparison⟩
  obtain ⟨he₀,he₁,hv₀,hv₁⟩ :=
    actual_matched_neighbor_center_on_overlap C₀ C₁ hq A₁.sourceContains A₁.sourceCenter
  refine ⟨a₀,b₀,C₀,q,hq,hVal,μ₀vec,hOther,a₁,b₁,C₁,he₀,he₁,hv₀,hv₁,?_⟩
  let h : μ (0:X)+(a₀ q).1 = μ q+0 :=
    (C₀.sourceMomentCoordinate q hq).symm.trans (add_zero (μ q)).symm
  let τ₁ := markedNativeLevelCoordinateOverlap b₀ b₁ μ
    C₀.targetMomentCoordinate C₁.targetMomentCoordinate h
  exact (congrArg (fun v => τ₁.symm v) hv₁.symm).trans (τ₁.left_inv he₁)

end NonlinearCenters

namespace SignedSwap
private abbrev K := ℝ × ℝ
private abbrev X := ℝ × K
private def swap : K →L[ℝ] K :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
private def a : OpenPartialHomeomorph X (ℝ × K) :=
  (Homeomorph.refl X).toOpenPartialHomeomorph
private def bHomeo : X ≃ₜ (ℝ × K) where
  toFun z := (z.1-1,swap z.2)
  invFun z := (z.1+1,swap z.2)
  left_inv z := Prod.ext (sub_add_cancel z.1 1) (Prod.ext rfl rfl)
  right_inv z := Prod.ext (add_sub_cancel_right z.1 1) (Prod.ext rfl rfl)
  continuous_toFun := (continuous_fst.sub continuous_const).prodMk (swap.continuous.comp continuous_snd)
  continuous_invFun := (continuous_fst.add continuous_const).prodMk (swap.continuous.comp continuous_snd)
private def b : OpenPartialHomeomorph X (ℝ × K) := bHomeo.toOpenPartialHomeomorph
private def μ : X → ℝ := Prod.fst

private theorem ha (z : X) (_ : z ∈ a.source) : μ z = 0+(a z).1 := by
  change z.1 = 0+z.1
  rw [zero_add]
private theorem hb (z : X) (_ : z ∈ b.source) : μ z = 1+(b z).1 := by
  change z.1 = 1+(z.1-1)
  ring
private def τ : OpenPartialHomeomorph K K :=
  markedNativeLevelCoordinateOverlap a b μ (t:=1) (s:=0) ha hb (by norm_num)

private def left : X →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ K)
private def right : X →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ K)
private def seed : X →L[ℝ] (X →L[ℝ] ℝ) := left.smulRight right
private def area : X [⋀^Fin 2]→L[ℝ] ℝ := markedExteriorOne (fun z : X => seed z) 0

private theorem area_slots (u v : X) : area ![u,v] = u.2.1*v.2.2-v.2.1*u.2.2 := by
  rw [area,markedExteriorOne_on_slots seed.hasFDerivAt,markedOneDerivativePair_apply]
  rfl

private def insert : K →L[ℝ] X := (0 : K →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ K)
private theorem shifted_derivative (L : K →L[ℝ] X) (u : K) :
    fderiv ℝ (fun v => ((1:ℝ),0)+L v) u = L := by
  have h : HasFDerivAt (fun v => ((1:ℝ),0)+L v) L u :=
    (hasFDerivAt_const_add_iff ((1:ℝ),(0:K))).mpr L.hasFDerivAt
  exact h.fderiv

private theorem a_derivative (u : K) : fderiv ℝ (markedLevelPoint a 1) u = insert := by
  have h : markedLevelPoint a 1 = fun v : K => ((1:ℝ),0)+insert v := by
    funext v
    exact Prod.ext (add_zero 1).symm (zero_add v).symm
  rw [h,shifted_derivative]
private theorem b_derivative (u : K) : fderiv ℝ (markedLevelPoint b 0) u = insert.comp swap := by
  have h : markedLevelPoint b 0 = fun v : K => ((1:ℝ),0)+(insert.comp swap) v := by
    funext v
    exact Prod.ext (by change (0:ℝ)+1=1+0; norm_num) (zero_add (swap v)).symm
  rw [h,shifted_derivative]

private def basisSlots : Fin 2 → K := ![((1:ℝ),0),((0:ℝ),1)]
private theorem a_value (u : K) :
    markedNativeLevelPullback a 1 (fun _ => area) u basisSlots = 1 := by
  unfold markedNativeLevelPullback
  rw [a_derivative]
  change area ((insert : K → X) ∘ basisSlots) = 1
  have hi : (insert : K → X) ∘ basisSlots = ![(0,((1:ℝ),0)),(0,((0:ℝ),1))] := by
    funext j
    fin_cases j <;> rfl
  rw [hi,area_slots]
  norm_num
private theorem b_value (u : K) :
    markedNativeLevelPullback b 0 (fun _ => area) u basisSlots = -1 := by
  unfold markedNativeLevelPullback
  rw [b_derivative]
  change area ((insert.comp swap : K → X) ∘ basisSlots) = -1
  have hi : (insert.comp swap : K → X) ∘ basisSlots = ![(0,((0:ℝ),1)),(0,((1:ℝ),0))] := by
    funext j
    fin_cases j <;> rfl
  rw [hi,area_slots]
  norm_num

private theorem a_smooth : ContDiffOn ℝ ∞ a.symm a.target := contDiff_id.contDiffOn
private theorem b_smooth : ContDiffOn ℝ ∞ b b.source :=
  ((contDiff_fst.sub contDiff_const).prodMk (swap.contDiff.comp contDiff_snd)).contDiffOn
private theorem b_smooth_inv : ContDiffOn ℝ ∞ b.symm b.target :=
  ((contDiff_fst.add contDiff_const).prodMk (swap.contDiff.comp contDiff_snd)).contDiffOn
private theorem τ_mem (u : K) : u ∈ τ.source := ⟨mem_univ _,mem_univ _⟩

-- In honest independent charts, the odd orientation change produces
-- -1 rather than +1 before taking the actual derivative pullback.
-- The source/target coordinates use different true moment offsets.
theorem audit_nonzero_signed_swap :
    markedNativeLevelPullback b 0 (fun _ => area) (τ (0:K)) basisSlots = -1 ∧
    ((markedNativeLevelPullback b 0 (fun _ => area) (τ (0:K))).compContinuousLinearMap
      (fderiv ℝ τ (0:K))) basisSlots = 1 := by
  refine ⟨b_value _,?_⟩
  have eq := marked_native_level_signed_coordinate_transition (t:=1) (s:=0)
    ha hb (by norm_num) (fun _ => area) a_smooth b_smooth b_smooth_inv (τ_mem 0)
  exact (congrArg (fun B : K [⋀^Fin 2]→L[ℝ] ℝ => B basisSlots) eq).trans (a_value 0)

end SignedSwap

#print axioms marked_native_level_overlap_same_point
#print axioms marked_native_level_overlap_forward_smooth
#print axioms marked_native_level_overlap_inverse_smooth
#print axioms actual_matched_regular_level_overlap_source
#print axioms actual_matched_regular_level_overlap_target
#print axioms actual_matched_regular_level_overlap_forward
#print axioms actual_matched_regular_level_overlap_inverse
#print axioms actual_matched_regular_level_overlap_smooth
#print axioms marked_native_level_signed_coordinate_transition
#print axioms actual_matched_regular_level_overlap_signed_restriction
#print axioms marked_actual_moment_chart_surjective_at
#print axioms actual_matched_neighbor_center_on_overlap
#print axioms audit_exact_same_comparison_signed_pair
#print axioms NonlinearCenters.audit_nonlinear_distinct_moment_and_kernels
#print axioms SignedSwap.audit_nonzero_signed_swap

end Cannas.ActualCoisotropicAffine
