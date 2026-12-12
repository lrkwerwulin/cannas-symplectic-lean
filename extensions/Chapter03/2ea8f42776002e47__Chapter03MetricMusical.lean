import CannasHarness.Chapter03ConormalTautologicalComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch03MetricMusical
open Ch09NormalChartMetric Ch09NormalChartData Ch09NormalLiftCharts
variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.tangent 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "TM" => TangentBundle IE M
local notation "CM" => CotangentBundle E M
local instance : IsManifold IC ∞ CM:=Ch02Cotangent.cotangent_manifold
local instance dualNorm : NormedAddCommGroup (StrongDual ℝ E):=inferInstance
local instance dualSpace : NormedSpace ℝ (StrongDual ℝ E):=inferInstance

def flat (g : SmoothRiemannianMetric E M) (p : M) : E→L[ℝ]StrongDual ℝ E :=
  (((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap).comp
    (show LinearMap.BilinForm ℝ E from (g.metric p).bilinear)).toContinuousLinearMap

omit [T2Space M] in
theorem flat_apply (g : SmoothRiemannianMetric E M) (p : M) (u v : E) :
    flat g p u v=(g.metric p).bilinear u v:=rfl

omit [T2Space M] in
theorem flat_isInvertible (g : SmoothRiemannianMetric E M) (p : M) : (flat g p).IsInvertible := by
  have hi : Function.Injective (flat g p) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro v hv
    change v=0
    by_contra hn
    have h:=congrArg (fun η : StrongDual ℝ E=>η v) hv
    change (g.metric p).bilinear v v=0 at h
    exact ((g.metric p).positive v hn).ne' h
  have hd : Module.finrank ℝ E=Module.finrank ℝ (StrongDual ℝ E) := by
    calc
      _=Module.finrank ℝ (Module.Dual ℝ E):=Subspace.dual_finrank_eq.symm
      _=_:=(LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq
  let e:=((flat g p).toLinearMap.linearEquivOfInjective hi hd).toContinuousLinearEquiv
  exact ⟨e,rfl⟩

def lower (g : SmoothRiemannianMetric E M) (v : TM) : CM:=⟨v.proj,flat g v.proj (show E from v.snd)⟩
def raise (g : SmoothRiemannianMetric E M) (η : CM) : TM:=
  ⟨η.proj,(flat g η.proj).inverse (show StrongDual ℝ E from η.snd)⟩

omit [T2Space M] in
theorem lower_raise (g : SmoothRiemannianMetric E M) (η : CM) : lower g (raise g η)=η := by
  rcases η with ⟨p,η⟩
  change (⟨p,flat g p ((flat g p).inverse η)⟩ : CM)=⟨p,η⟩
  rw [(flat_isInvertible g p).self_apply_inverse]

omit [T2Space M] in
theorem raise_lower (g : SmoothRiemannianMetric E M) (v : TM) : raise g (lower g v)=v := by
  rcases v with ⟨p,v⟩
  change (⟨p,(flat g p).inverse (flat g p v)⟩ : TM)=⟨p,v⟩
  rw [(flat_isInvertible g p).inverse_apply_self]

def tangentCoordinate (p : M) (v : TM) : E:=((trivializationAt E (TangentSpace IE) p) v).2

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem tangentCoordinate_frame (p : M) (v : TM) (hp : v.proj∈(chartAt E p).source) :
    tangentCoordinate p v=(chartFrame p v.proj hp).symm (show E from v.snd) := by
  let t:=trivializationAt E (TangentSpace IE) p
  have hb : v.proj∈t.baseSet:=by simpa [t,TangentBundle.trivializationAt_baseSet] using hp
  have h:=(Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ t hb v.snd).symm
  exact h.trans (congrArg (fun A : E→L[ℝ]E=>A (show E from v.snd)) (chartFrame_forward p v.proj hp))

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem covectorCoordinate_frame (p : M) (η : CM) (hp : η.proj∈(chartAt E p).source) :
    covectorChart p η=(show StrongDual ℝ E from η.snd).comp (chartFrame p η.proj hp).toContinuousLinearMap := by
  ext u
  change (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ η.proj
    (η.snd ((trivializationAt E (TangentSpace IE) p).symmL ℝ η.proj u))=_
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  exact congrArg (fun A : E→L[ℝ]E=>η.snd (A u)) (chartFrame_symmL p η.proj hp)

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem tangentCoordinate_smoothAt (v : TM) : ContMDiffAt IT 𝓘(ℝ,E) ∞ (tangentCoordinate v.proj) v := by
  have h : ContMDiffAt IT ((IE).prod 𝓘(ℝ,E)) ∞ (fun z : TM=>z) v:=contMDiffAt_id
  exact (Bundle.contMDiffAt_totalSpace.mp h).2

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem tangent_proj_smooth : ContMDiff IT IE ∞ (fun v : TM=>v.proj) := Bundle.contMDiff_proj (TangentSpace IE)

omit [T2Space M] in
theorem lower_coordinate (g : SmoothRiemannianMetric E M) (p : M) (v : TM)
    (hp : v.proj∈(chartAt E p).source) :
    covectorChart p (lower g v)=metricFlatChart g p ((chartAt E p) v.proj) (tangentCoordinate p v) := by
  rw [covectorCoordinate_frame p (lower g v) hp]
  ext u
  change flat g v.proj (show E from v.snd) (chartFrame p v.proj hp u)=_
  rw [metricFlatChart_frame g p v.proj hp,tangentCoordinate_frame p v hp]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

omit [T2Space M] in
theorem metricFlatChart_isInvertible (g : SmoothRiemannianMetric E M) (p q : M)
    (hq : q∈(chartAt E p).source) : (metricFlatChart g p ((chartAt E p) q)).IsInvertible := by
  exact Ch09MetricNormalProjector.gram_isInvertible _ (ContinuousLinearMap.id ℝ E)
    (metricFlatChart_positive g p q hq) Function.injective_id

omit [T2Space M] in
theorem raise_coordinate (g : SmoothRiemannianMetric E M) (p : M) (η : CM)
    (hp : η.proj∈(chartAt E p).source) :
    tangentCoordinate p (raise g η)=
      (metricFlatChart g p ((chartAt E p) η.proj)).inverse (covectorChart p η) := by
  have h:=lower_coordinate g p (raise g η) hp
  rw [lower_raise] at h
  let A:=metricFlatChart g p ((chartAt E p) η.proj)
  have hi : A.IsInvertible:=metricFlatChart_isInvertible g p η.proj hp
  calc
    _=A.inverse (A (tangentCoordinate p (raise g η))):=(hi.inverse_apply_self _).symm
    _=A.inverse (covectorChart p η):=congrArg A.inverse h.symm

theorem lower_smooth (g : SmoothRiemannianMetric E M) : ContMDiff IT IC ∞ (lower g) := by
  intro v₀
  rw [modelWithCornersSelf_prod]
  apply (contMDiffAt_hom_bundle (IB := IE) (IM := IT) (n := ∞) (lower g)).mpr
  refine ⟨tangent_proj_smooth.contMDiffAt,?_⟩
  let p:=v₀.proj
  have hp : ContMDiffAt IT IE ∞ (fun v : TM=>(chartAt E p) v.proj) v₀ :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source E p)).comp v₀
      tangent_proj_smooth.contMDiffAt
  have hG : ContMDiffAt IT 𝓘(ℝ,E→L[ℝ]StrongDual ℝ E) ∞
      (fun v : TM=>metricFlatChart g p ((chartAt E p) v.proj)) v₀ :=
    ((metricFlatChart_smooth g p).contDiffAt
      ((chartAt E p).open_target.mem_nhds (mem_chart_target E p))).contMDiffAt.comp v₀ hp
  apply (hG.clm_apply (tangentCoordinate_smoothAt v₀)).congr_of_eventuallyEq
  have hN : ∀ᶠ v : TM in 𝓝 v₀,v.proj∈(chartAt E p).source:=
    tangent_proj_smooth.continuous.continuousAt ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
  exact hN.mono (fun v hv=>lower_coordinate g p v hv)

theorem raise_smooth (g : SmoothRiemannianMetric E M) : ContMDiff IC IT ∞ (raise g) := by
  letI : CompleteSpace E:=FiniteDimensional.complete ℝ E
  intro η₀
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨cotangent_proj_smooth.contMDiffAt,?_⟩
  let p:=η₀.proj
  have hp : ContMDiffAt IC IE ∞ (fun η : CM=>(chartAt E p) η.proj) η₀ :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source E p)).comp η₀
      cotangent_proj_smooth.contMDiffAt
  have hG : ContMDiffAt IC 𝓘(ℝ,E→L[ℝ]StrongDual ℝ E) ∞
      (fun η : CM=>metricFlatChart g p ((chartAt E p) η.proj)) η₀ :=
    ((metricFlatChart_smooth g p).contDiffAt
      ((chartAt E p).open_target.mem_nhds (mem_chart_target E p))).contMDiffAt.comp η₀ hp
  have hGi:=((metricFlatChart_isInvertible g p p (mem_chart_source E p)).contDiffAt_map_inverse
    (n := ∞)).contMDiffAt.comp η₀ hG
  apply (hGi.clm_apply (covectorChart_smoothAt η₀)).congr_of_eventuallyEq
  have hN : ∀ᶠ η : CM in 𝓝 η₀,η.proj∈(chartAt E p).source:=
    cotangent_proj_smooth.continuous.continuousAt ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
  exact hN.mono (fun η hη=>raise_coordinate g p η hη)

/-- Actual native metric musical diffeomorphism, preserving both
original tangent/cotangent total-space topologies and native atlases. -/
def musical (g : SmoothRiemannianMetric E M) : TM≃ₘ⟮IT,IC⟯CM where
  toEquiv := {toFun:=lower g,invFun:=raise g,left_inv:=raise_lower g,right_inv:=lower_raise g}
  contMDiff_toFun:=lower_smooth g
  contMDiff_invFun:=raise_smooth g

#print axioms flat_isInvertible
#print axioms lower_raise
#print axioms raise_lower
#print axioms tangentCoordinate_frame
#print axioms covectorCoordinate_frame
#print axioms tangentCoordinate_smoothAt
#print axioms lower_coordinate
#print axioms metricFlatChart_isInvertible
#print axioms raise_coordinate
#print axioms lower_smooth
#print axioms raise_smooth
#print axioms musical
end CannasHarness.Smooth.Ch03MetricMusical
