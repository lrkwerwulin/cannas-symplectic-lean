import CannasHarness.Chapter09NormalChartData
import CannasHarness.Chapter09NormalBundleMaps
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NormalLiftCharts
open Ch09NativeNormalFiber Ch09NormalChartMetric Ch09NormalChartData
open Ch09NormalNativeSolver Ch09NormalCoordinateSolver Ch09NormalBundleMaps Ch13RawTwoFormPairing
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)

def covectorChart (q₀ : N) (z : CotangentBundle F N) : StrongDual ℝ F :=
  ContinuousLinearMap.inCoordinates F (TangentSpace IF) ℝ (Bundle.Trivial N ℝ)
    q₀ z.proj q₀ z.proj z.snd

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem covectorChart_frame (S : ClosedSubmanifold F N E M) (q₀ : N) (z : CotangentBundle F N)
    (hq : z.proj∈patch S q₀) :
    covectorChart q₀ z=z.snd.comp (frameF S q₀ z.proj hq).toContinuousLinearMap := by
  ext u
  change (Bundle.Trivial.trivialization N ℝ).continuousLinearMapAt ℝ z.proj
    (z.snd ((trivializationAt F (TangentSpace IF) q₀).symmL ℝ z.proj u))=_
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  exact congrArg (fun L : F →L[ℝ] F => z.snd (L u)) (chartFrame_symmL q₀ z.proj hq.1)

omit [FiniteDimensional ℝ F] in
theorem cotangent_manifold : IsManifold IC ∞ (CotangentBundle F N) := by
  rw [modelWithCornersSelf_prod]
  exact Bundle.TotalSpace.isManifold (IB := IF) (F := F →L[ℝ] ℝ) (E := CotangentFiber F N)

omit [FiniteDimensional ℝ F] in
theorem cotangent_proj_smooth : ContMDiff IC IF ∞ (fun z : CotangentBundle F N => z.proj) := by
  rw [modelWithCornersSelf_prod]
  exact Bundle.contMDiff_proj (CotangentFiber F N)

omit [FiniteDimensional ℝ F] in
theorem covectorChart_smoothAt (z : CotangentBundle F N) :
    ContMDiffAt IC 𝓘(ℝ,StrongDual ℝ F) ∞ (covectorChart z.proj) z := by
  have hi : ContMDiffAt IC ((IF).prod 𝓘(ℝ,StrongDual ℝ F)) ∞
      (fun a : CotangentBundle F N => a) z := by
    rw [← modelWithCornersSelf_prod]
    exact contMDiffAt_id
  exact ((contMDiffAt_hom_bundle (IB := IF) (IM := IC) (n := ∞)
    (fun a : CotangentBundle F N => a)).mp hi).2

/-- The actual inverse pairing, read in genuine tangent/cotangent
charts, equals the constructed inverse of the proved block equations. -/
theorem inverse_frame_formula (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (q₀ : N) (z : CotangentBundle F N) (hq : z.proj∈patch S q₀) :
    (frameE S q₀ z.proj hq).symm ((normalCotangent S g w hLag z.proj).symm z.snd).1=
      lift (G S g q₀ z.proj) (W S w q₀ z.proj) (D S q₀ z.proj) (covectorChart q₀ z) := by
  let q := z.proj
  let e := frameE S q₀ q hq
  let d := frameF S q₀ q hq
  let v : orthogonalNormalFiber S g q := (normalCotangent S g w hLag q).symm z.snd
  apply lift_unique _ _ _ (G_positive S g q₀ q hq) (W_lagrangian S w hLag q₀ q hq) hLag.2.symm
  · intro u
    change metricFlatChart g (S.inclusion q₀) ((chartAt E (S.inclusion q₀)) (S.inclusion q))
      (e.symm v.1) (D S q₀ q u)=0
    rw [metricFlatChart_frame g (S.inclusion q₀) (S.inclusion q) hq.2]
    change (g.metric (S.inclusion q)).bilinear (e (e.symm v.1)) (e (D S q₀ q u))=0
    rw [e.apply_symm_apply,D_frame_apply S q₀ q hq]
    exact v.2 (d u)
  · intro u
    rw [covectorChart_frame S q₀ z hq]
    change w.form.inChart (S.inclusion q₀) ((chartAt E (S.inclusion q₀)) (S.inclusion q))
      ![e.symm v.1,D S q₀ q u]=z.snd (d u)
    rw [twoFormChart_frame w.form (S.inclusion q₀) (S.inclusion q) hq.2]
    change w.form (S.inclusion q) ![e (e.symm v.1),e (D S q₀ q u)]=z.snd (d u)
    rw [e.apply_symm_apply,D_frame_apply S q₀ q hq]
    exact normalCotangent_inverse_pairing S g w hLag q z.snd (d u)

theorem inverse_trivialization_formula (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (q₀ : N) (z : CotangentBundle F N) (hq : z.proj∈patch S q₀) :
    ((trivializationAt E (TangentSpace IE) (S.inclusion q₀))
      (ambientLift S g w hLag z).2).2=
      lift (G S g q₀ z.proj) (W S w q₀ z.proj) (D S q₀ z.proj) (covectorChart q₀ z) := by
  let e := trivializationAt E (TangentSpace IE) (S.inclusion q₀)
  let v : orthogonalNormalFiber S g z.proj := (normalCotangent S g w hLag z.proj).symm z.snd
  have hb : S.inclusion z.proj∈e.baseSet := by
    simpa [e,TangentBundle.trivializationAt_baseSet] using hq.2
  have h1 : (e (⟨S.inclusion z.proj,v.1⟩ : TangentBundle IE M)).2=
      (show E →L[ℝ] E from e.continuousLinearMapAt ℝ (S.inclusion z.proj)) v.1 :=
    (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hb v.1).symm
  have h2 := congrArg (fun L : E →L[ℝ] E => L v.1)
    (chartFrame_forward (S.inclusion q₀) (S.inclusion z.proj) hq.2)
  exact (h1.trans h2).trans (inverse_frame_formula S g w hLag q₀ z hq)

theorem tangentLift_smooth [T2Space M] (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    ContMDiff IC (IE).tangent ∞ (fun z : CotangentBundle F N => (ambientLift S g w hLag z).2) := by
  letI := cotangent_manifold (F := F) (N := N)
  intro z₀
  let q₀ := z₀.proj
  have hP := cotangent_proj_smooth (F := F) (N := N) |>.contMDiffAt (x := z₀)
  refine (contMDiffAt_totalSpace (IB := IE) (IM := IC) (n := ∞)).mpr ⟨?_,?_⟩
  · exact S.closedEmbedding.1.1.contMDiffAt.comp z₀ hP
  · have hL := (actual_lift_smoothAt S g w hLag q₀).comp z₀ hP
    have hξ := covectorChart_smoothAt z₀
    apply (hL.clm_apply hξ).congr_of_eventuallyEq
    have hn : ∀ᶠ z : CotangentBundle F N in 𝓝 z₀, z.proj∈patch S q₀ :=
      hP.continuousAt ((patch_open S q₀).mem_nhds (patch_center S q₀))
    filter_upwards [hn] with z hz
    exact inverse_trivialization_formula S g w hLag q₀ z hz

theorem ambientLift_smooth [T2Space M] (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    ContMDiff IC ((IF).prod (IE).tangent) ∞ (ambientLift S g w hLag) :=
  cotangent_proj_smooth.prodMk (tangentLift_smooth S g w hLag)

#print axioms inverse_frame_formula
#print axioms inverse_trivialization_formula
#print axioms tangentLift_smooth
#print axioms ambientLift_smooth
end CannasHarness.Smooth.Ch09NormalLiftCharts
