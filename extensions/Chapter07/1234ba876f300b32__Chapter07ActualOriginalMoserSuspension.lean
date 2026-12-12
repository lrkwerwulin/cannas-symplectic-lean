import CannasHarness.Chapter07ActualFamilyNondegenerateCollar
import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! Use the original time-dependent native signed inverse field on its
genuinely open nondegenerate collar. The normalized suspension has
one compact support and equals the true vector (X_t(x),1) at EVERY
original time. No flow or continuation is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
noncomputable section
open Set Filter Function Topology Metric Bundle Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualOriginalMoserSuspension
open Ch07ActualRelativeMoserField Ch30ActualCircleCoupling Ch27NativeCompactFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.prod IR IE
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IF" => 𝓘(ℝ,E×ℝ)
local notation "N" => (M×ℝ)

local instance (priority:=10) actualMoserSpacetimeChart : ChartedSpace (E×ℝ) N :=
  prodChartedSpace E M ℝ ℝ
local instance actualMoserSpacetimeProd : IsManifold IP ∞ N := inferInstance
local instance actualMoserSpacetime : IsManifold IF ∞ N := by
  have h : IsManifold IP ∞ N := actualMoserSpacetimeProd
  rw [modelWithCornersSelf_prod]
  exact h

theorem actual_relative_signed_section_smoothOn_open
    (A : ℝ→Form E M 2) (B : ℝ→Form E M 1)
    {s : Set ℝ} (hs : IsOpen s) (hA : Form.IsSmoothFamily A s)
    (hB : Form.IsSmoothFamily B s) (hN : ∀ t∈s,(A t).IsNondegenerate) :
    ContMDiffOn IT (IE).tangent ∞
      (fun z : ℝ×M=>(⟨z.2,relativeMoserField A B z.1 z.2⟩ : TangentBundle IE M))
      (s×ˢuniv) := by
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  let p := q.2
  let c := chartAt E p
  have hqS : q.2∈c.source := mem_chart_source E p
  have hy : c q.2∈c.target := c.map_source hqS
  have hD : (q.1,c q.2)∈s×ˢc.target := ⟨hq.1,hy⟩
  let g := relativeMoserFieldInChart A B p
  have hg : ContDiffAt ℝ ∞ g (q.1,c q.2) :=
    (relativeMoserField_chart_smooth A B s hA hB hN p).contDiffAt
      ((hs.prod c.open_target).mem_nhds hD)
  have he : ContMDiffAt IE IE ∞ c q.2 :=
    (contMDiffOn_chart (I:=IE) (x:=p) q.2 hqS).contMDiffAt (c.open_source.mem_nhds hqS)
  have hC : ContMDiffAt IT 𝓘(ℝ,ℝ×E) ∞ (fun z : ℝ×M=>(z.1,c z.2)) q :=
    contMDiffAt_fst.prodMk_space (he.comp q contMDiffAt_snd)
  have hG : ContMDiffAt IT IE ∞ (fun z : ℝ×M=>g (z.1,c z.2)) q :=
    hg.contMDiffAt.comp q hC
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_snd,hG.congr_of_eventuallyEq ?_⟩
  filter_upwards [(c.open_source.preimage continuous_snd).mem_nhds hqS,
    (hs.preimage continuous_fst).mem_nhds hq.1] with z hz hzs
  rw [actual_native_chart_tangent_coordinate p z.2 _ hz]
  have h := relativeMoserField_native_chart A B z.1 p (c.map_source hz) (hN z.1 hzs)
  rw [c.left_inv hz] at h
  exact h

def actualOriginalSuspensionClockBump {d : ℝ} (hd : 0<d) :
    ContDiffBump ((1/2):ℝ) :=
  ⟨1/2+d/2,1/2+d,by linarith,by linarith⟩

theorem actual_original_suspension_bump_one {d : ℝ} (hd : 0<d) {t : ℝ}
    (ht : t∈Icc (-d/2) (1+d/2)) :
    actualOriginalSuspensionClockBump hd t=1 := by
  apply (actualOriginalSuspensionClockBump hd).one_of_mem_closedBall
  change dist t (1/2) ≤ 1/2+d/2
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actual_original_suspension_bump_support_inside {d : ℝ} (hd : 0<d) :
    closedBall ((1/2):ℝ) (actualOriginalSuspensionClockBump hd).rOut ⊆ Ioo (-2*d) (1+2*d) := by
  intro t ht
  change dist t (1/2) ≤ 1/2+d at ht
  rw [Real.dist_eq,abs_le] at ht
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

private theorem original_clock_one_section_smooth :
    ContMDiff IR (IR).tangent ∞ (fun t : ℝ => (⟨t,(1:ℝ)⟩ : TangentBundle IR ℝ)) := by
  let g : ℝ→ModelProd ℝ ℝ := fun t=>(t,1)
  have hg : ContMDiff IR (IR).tangent ∞ g := by
    change ContMDiff IR (ModelWithCorners.prod IR IR) ∞ g
    rw [←modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk contDiff_const).contMDiff
  have h : ContMDiff (IR).tangent (IR).tangent ∞
      ((tangentBundleModelSpaceHomeomorph IR).symm : ModelProd ℝ ℝ→TangentBundle IR ℝ) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  exact h.comp hg

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem actual_suspension_model_relabel
    {J K : ModelWithCorners ℝ (E×ℝ) (E×ℝ)} [IsManifold J ∞ N] [IsManifold K ∞ N]
    (hJK : J=K) (X : N→E×ℝ) (U : Set N)
    (hX : ContMDiffOn J J.tangent ∞ (fun q : N => (⟨q,X q⟩ : TangentBundle J N)) U) :
    ContMDiffOn K K.tangent ∞ (fun q : N => (⟨q,X q⟩ : TangentBundle K N)) U := by
  subst K
  exact hX

def actualOriginalMoserSuspension
    (A : ℝ→Form E M 2) (B : ℝ→Form E M 1)
    {d : ℝ} (hd : 0<d) (hA : Form.IsSmoothFamily A univ) (hB : Form.IsSmoothFamily B univ)
    (hN : ∀t∈Icc (-2*d) (1+2*d),(A t).IsNondegenerate) :
    SmoothVectorField (E×ℝ) N := by
  let s := Ioo (-2*d) (1+2*d)
  let U : Set N := univ×ˢs
  let X : N→E×ℝ := fun q=>(relativeMoserField A B q.2 q.1,1)
  let b : N→ℝ := fun q=>actualOriginalSuspensionClockBump hd q.2
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hb : ContMDiff IF IR ∞ b := by
    rw [modelWithCornersSelf_prod]
    exact (actualOriginalSuspensionClockBump hd).contDiff.contMDiff.comp contMDiff_snd
  have hbu : tsupport b⊆U := by
    calc
      tsupport b ⊆ univ×ˢclosedBall ((1/2):ℝ) (actualOriginalSuspensionClockBump hd).rOut := by
        apply closure_minimal _ (isClosed_univ.prod isClosed_closedBall)
        intro q hq
        have hc : q.2∈support (actualOriginalSuspensionClockBump hd) := hq
        have ht : q.2∈tsupport (actualOriginalSuspensionClockBump hd) := subset_closure hc
        rw [(actualOriginalSuspensionClockBump hd).tsupport_eq] at ht
        exact ⟨mem_univ _,ht⟩
      _ ⊆ U := prod_mono_right (actual_original_suspension_bump_support_inside hd)
  have hYs := actual_relative_signed_section_smoothOn_open A B (s:=s) isOpen_Ioo
    (fun p=>(hA p).mono (prod_mono_left (subset_univ s)))
    (fun p=>(hB p).mono (prod_mono_left (subset_univ s)))
    (fun t ht=>hN t ⟨ht.1.le,ht.2.le⟩)
  have hY : ContMDiffOn IP (IE).tangent ∞
      (fun q : N=>(⟨q.1,relativeMoserField A B q.2 q.1⟩ : TangentBundle IE M)) U :=
    hYs.comp (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn (fun _ hq=>⟨hq.2,hq.1⟩)
  have hS : ContMDiff IP (IR).tangent ∞
      (fun q : N=>(⟨q.2,(1:ℝ)⟩ : TangentBundle IR ℝ)) :=
    original_clock_one_section_smooth.comp contMDiff_snd
  let e := equivTangentBundleProd IE M IR ℝ
  have he : ContMDiff (ModelWithCorners.prod (IE).tangent (IR).tangent) (IP).tangent ∞ e.symm :=
    contMDiff_equivTangentBundleProd_symm
  have hX₀ : ContMDiffOn IP (IP).tangent ∞ (fun q : N=>(⟨q,X q⟩ : TangentBundle IP N)) U :=
    he.comp_contMDiffOn (hY.prodMk hS.contMDiffOn)
  have hEq : IF=IP := modelWithCornersSelf_prod
  have hX : ContMDiffOn IF (IF).tangent ∞ (fun q : N=>(⟨q,X q⟩ : TangentBundle IF N)) U := by
    letI : IsManifold IP ∞ N := actualMoserSpacetimeProd
    letI : IsManifold IF ∞ N := actualMoserSpacetime
    exact actual_suspension_model_relabel (J:=IP) (K:=IF) hEq.symm X U hX₀
  exact ⟨fun q=>b q • X q,hb.contMDiffOn.smul_section_of_tsupport hU hbu hX⟩

theorem actual_original_moser_suspension_compact [CompactSpace M] [T2Space M]
    (A : ℝ→Form E M 2) (B : ℝ→Form E M 1)
    {d : ℝ} (hd : 0<d) (hA : Form.IsSmoothFamily A univ) (hB : Form.IsSmoothFamily B univ)
    (hN : ∀t∈Icc (-2*d) (1+2*d),(A t).IsNondegenerate) :
    IsCompact (closure {q : N | (actualOriginalMoserSuspension A B hd hA hB hN).atPoint q≠0}) := by
  let K : Set N := univ×ˢclosedBall ((1/2):ℝ) (actualOriginalSuspensionClockBump hd).rOut
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_univ.prod isClosed_closedBall)
  intro q hq
  have hb : q.2∈support (actualOriginalSuspensionClockBump hd) := by
    intro h
    apply hq
    change actualOriginalSuspensionClockBump hd q.2 • ((relativeMoserField A B q.2 q.1,1):E×ℝ)=0
    rw [h,zero_smul]
  have ht : q.2∈tsupport (actualOriginalSuspensionClockBump hd) := subset_closure hb
  rw [(actualOriginalSuspensionClockBump hd).tsupport_eq] at ht
  exact ⟨mem_univ _,ht⟩

#print axioms actual_relative_signed_section_smoothOn_open
#print axioms actual_original_suspension_bump_one
#print axioms actual_original_suspension_bump_support_inside
#print axioms actualOriginalMoserSuspension
#print axioms actual_original_moser_suspension_compact
end CannasHarness.Smooth.Ch07ActualOriginalMoserSuspension

