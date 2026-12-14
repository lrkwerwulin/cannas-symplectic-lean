import CannasHarness.Chapter30ActualNativeLiteralJointOrbitBand

/-! Native smoothness of the actual physical orbit projection is
computed on its original representatives, not presumed because
the quotient topology was transported. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

section Action
variable {G M E V : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V G]

/-- The genuine ambient native action supplies the topological
continuity needed by the old literal quotient homeomorphism. -/
theorem book_actual_native_action_const_smul
    (hs : ContMDiff ((𝓘(ℝ,V)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (fun a : G×M => a.1 • a.2)) :
    ContinuousConstSMul G M where
  continuous_const_smul g := by
    let f : M → G×M := fun x => (g,x)
    have hf : ContMDiff 𝓘(ℝ,E) ((𝓘(ℝ,V)).prod 𝓘(ℝ,E)) ∞ f :=
      contMDiff_const.prodMk contMDiff_id
    exact (hs.comp hf).continuous
end Action

variable {ι G E F H M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M] [ContinuousConstSMul G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IN" => 𝓘(ℝ,F×Y)
local notation "IQ" => 𝓘(ℝ,H×Y)
local instance bookActualNativeBandProjectionSourceProduct :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local instance bookActualNativeBandProjectionTargetProduct :
    ChartedSpace (H × BookActualClockCoordinates ι)
      (BookPhysicalMomentQuotient μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace H (BookPhysicalMomentQuotient μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

variable (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,BookActualClockCoordinates ι) ∞ μ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous)
variable (hF : ContMDiff 𝓘(ℝ,F×BookActualClockCoordinates ι) 𝓘(ℝ,E) ∞
    (bookActualPhysicalBandAmbient P))
variable (hB : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞
    (fun b : ↥(bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous) =>
      (P.physical.symm b).1))

include hF hB in
/-- In the unchanged actual band source and specified actual
quotient atlas, the literal representative projection is native
smooth. Under the exact comparisons it is p₀ × identity. -/
theorem book_actual_native_joint_band_projection_smooth
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀)) :
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    ContMDiff (M:=↥U) (M':=Q_U) IE IQ ∞ p_U := by
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let e := bookActualExactNativePhysicalBandDiffeomorph P hμ hF hB
  let d := bookActualNativeJointOrbitBandDiffeomorph (H:=H) P
  let f : L₀ × C → Q₀ × C := fun q => (p₀ q.1,q.2)
  have hf : ContMDiff IN IQ ∞ f := by
    simp only [modelWithCornersSelf_prod]
    exact (A₀.smoothClass.comp contMDiff_fst).prodMk contMDiff_snd
  have he : p_U = d.symm ∘ f ∘ e.symm := by
    funext b
    let a := e.symm b
    have ha : d (p_U (e a)) = f a := book_actual_moment_band_product_repr P a.1 a.2
    apply d.injective
    change d (p_U b) = d (d.symm (f a))
    rw [d.apply_symm_apply,← ha]
    exact congrArg (fun u : U₀ => d (p_U u)) (e.apply_symm_apply b).symm
  exact Eq.mpr (congrArg (fun v : U → Q_U => ContMDiff (M:=↥U) (M':=Q_U) IE IQ ∞ v) he)
    (d.symm.contMDiff.comp (hf.comp e.symm.contMDiff))

section ActionBand
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G]
local notation "IV" => 𝓘(ℝ,V)

omit [ContinuousConstSMul G M] in
/-- Restrict the original smooth left action to the actual
saturated ambient-open band without replacing that structure. -/
theorem book_actual_native_physical_band_action_smooth
    (hs : ContMDiff ((IV).prod IE) IE ∞ (fun a : G×M => a.1 • a.2)) :
    ContMDiff (M:=(G×U)) (M':=↥U) ((IV).prod IE) IE ∞
      (fun a : G×U => @SMul.smul G U₀ (inferInstance : SMul G U₀) a.1 a.2) := by
  let f : G×U → U := fun a => @SMul.smul G U₀ (inferInstance : SMul G U₀) a.1 a.2
  apply (ContMDiff.subtypeVal_comp_iff U f).mp
  have hi : ContMDiff IE IE ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  exact hs.comp (contMDiff_fst.prodMk (hi.comp contMDiff_snd))
end ActionBand

end Cannas.ActualBookNearbyFree
