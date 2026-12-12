import CannasHarness.CodexAIGCSelectedStatements
import CannasHarness.NativeHaarWeightedDerivative
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualSourceActionCoordinateWindow
open CannasHarness.Smooth
open CannasHarness.NativeHaarWeightedDerivative

variable {D E G M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iɢ" => 𝓘(ℝ,D)

def actualSourceActionCore (ψ:SmoothAction D G E M) (U:Set M) : Set M :=
  {x | ∀g:G,ψ.action g x∈U}

theorem actualSourceActionCore_subset (ψ:SmoothAction D G E M) (U:Set M) :
    actualSourceActionCore ψ U⊆U := by
  intro p hp
  have h := hp 1
  rwa [ψ.one] at h

theorem actualSourceActionCore_invariant (ψ:SmoothAction D G E M) (U:Set M)
    (g:G) {p:M} (hp:p∈actualSourceActionCore ψ U) :
    ψ.action g p∈actualSourceActionCore ψ U := by
  intro h
  rw [←ψ.mul]
  exact hp (h*g)

/-- Compactness gives one genuine common open source for every
actual action parameter, not only a family of separate germs. -/
theorem actualSourceActionCore_isOpen [CompactSpace G] (ψ:SmoothAction D G E M)
    {U:Set M} (hU:IsOpen U) : IsOpen (actualSourceActionCore ψ U) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let V : Set (M×G) := {q | ψ.action q.2 q.1∈U}
  have hV : IsOpen V := hU.preimage
    (ψ.smooth.continuous.comp (continuous_snd.prodMk continuous_fst))
  have hX : ({x}:Set M)×ˢ(univ:Set G)⊆V := by
    intro q hq
    have h : q.1=x := hq.1
    change ψ.action q.2 q.1∈U
    rw [h]
    exact hx q.2
  obtain ⟨W,Q,hW,_hQ,hxW,hQall,hPQ⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ hV hX
  filter_upwards [hW.mem_nhds (hxW (mem_singleton _))] with q hq
  intro g
  change (q,g)∈V
  exact hPQ (show (q,g)∈W×ˢQ from ⟨hq,hQall (mem_univ g)⟩)

/-- Plain preferred original target coordinates, centered at the
distinguished point, with no equivariance supplied. -/
def actualSourceCenteredChart (p:M) (q:M) : E := chartAt E p q-chartAt E p p

def actualSourceCenteredInverse (p:M) (z:E) : M := (chartAt E p).symm (z+chartAt E p p)

omit [NormedSpace ℝ E] in
theorem actualSourceCenteredInverse_zero (p:M) : actualSourceCenteredInverse p (0:E)=p := by
  unfold actualSourceCenteredInverse
  rw [zero_add]
  exact (chartAt E p).left_inv (mem_chart_source E p)

omit [NormedSpace ℝ E] in
theorem actualSourceCenteredInverse_chart (p:M) {q:M} (hq:q∈(chartAt E p).source) :
    actualSourceCenteredInverse (E:=E) p (actualSourceCenteredChart (E:=E) p q)=q := by
  unfold actualSourceCenteredInverse actualSourceCenteredChart
  rw [sub_add_cancel]
  exact (chartAt E p).left_inv hq

omit [NormedSpace ℝ E] in
theorem actualSourceCenteredChart_inverse (p:M) {z:E} (hz:z+chartAt E p p∈(chartAt E p).target) :
    actualSourceCenteredChart p (actualSourceCenteredInverse p z)=z := by
  unfold actualSourceCenteredInverse actualSourceCenteredChart
  rw [(chartAt E p).right_inv hz,add_sub_cancel_right]

def actualSourceCenteredWindow (ψ:SmoothAction D G E M) (p:M) : Set E :=
  {z | z+chartAt E p p∈(chartAt E p).target}∩actualSourceCenteredInverse p ⁻¹'
    actualSourceActionCore ψ (chartAt E p).source

theorem actualSourceCenteredWindow_open [CompactSpace G] (ψ:SmoothAction D G E M) (p:M) :
    IsOpen (actualSourceCenteredWindow ψ p) := by
  let V : Set E := {z|z+chartAt E p p∈(chartAt E p).target}
  have hV : IsOpen V := (chartAt E p).open_target.preimage (continuous_id.add continuous_const)
  have hD : ContinuousOn (actualSourceCenteredInverse p) V :=
    (chartAt E p).continuousOn_symm.comp (continuous_id.add continuous_const).continuousOn (fun _ h↦h)
  exact hD.isOpen_inter_preimage hV
    (actualSourceActionCore_isOpen ψ (chartAt E p).open_source)

theorem actualSourceCenteredWindow_zero (ψ:SmoothAction D G E M) (p:M)
    (hp:∀g:G,ψ.action g p=p) : (0:E)∈actualSourceCenteredWindow ψ p := by
  constructor
  · change (0:E)+chartAt E p p∈(chartAt E p).target
    rw [zero_add]
    exact (chartAt E p).map_source (mem_chart_source E p)
  · change actualSourceCenteredInverse p 0∈actualSourceActionCore ψ (chartAt E p).source
    rw [actualSourceCenteredInverse_zero]
    exact fun g↦(hp g).symm ▸ mem_chart_source E p

theorem actualSourceCenteredChart_mem (ψ:SmoothAction D G E M) (p:M)
    {q:M} (hq:q∈actualSourceActionCore ψ (chartAt E p).source) :
    actualSourceCenteredChart p q∈actualSourceCenteredWindow ψ p := by
  have hq' := actualSourceActionCore_subset ψ (chartAt E p).source hq
  constructor
  · change (chartAt E p q-chartAt E p p)+chartAt E p p∈(chartAt E p).target
    rw [sub_add_cancel]
    exact (chartAt E p).map_source hq'
  · change actualSourceCenteredInverse (E:=E) p (actualSourceCenteredChart (E:=E) p q)∈
      actualSourceActionCore ψ (chartAt E p).source
    rwa [actualSourceCenteredInverse_chart p hq']

def actualSourceCenteredAction (ψ:SmoothAction D G E M) (p:M) (q:E×G) : E :=
  actualSourceCenteredChart p (ψ.action q.2 (actualSourceCenteredInverse p q.1))

theorem actualSourceCenteredAction_maps_window (ψ:SmoothAction D G E M) (p:M)
    {x:E} (hx:x∈actualSourceCenteredWindow ψ p) (g:G) :
    actualSourceCenteredAction ψ p (x,g)∈actualSourceCenteredWindow ψ p :=
  actualSourceCenteredChart_mem ψ p (actualSourceActionCore_invariant ψ (chartAt E p).source g hx.2)

theorem actualSourceCenteredAction_mul (ψ:SmoothAction D G E M) (p:M)
    {x:E} (hx:x∈actualSourceCenteredWindow ψ p) (a b:G) :
    actualSourceCenteredAction ψ p (actualSourceCenteredAction ψ p (x,b),a)=
      actualSourceCenteredAction ψ p (x,a*b) := by
  have h := actualSourceActionCore_subset ψ (chartAt E p).source
    (actualSourceActionCore_invariant ψ (chartAt E p).source b hx.2)
  unfold actualSourceCenteredAction
  dsimp only
  rw [actualSourceCenteredInverse_chart p h,ψ.mul]

theorem actualSourceCenteredAction_zero (ψ:SmoothAction D G E M) (p:M)
    (hp:∀g:G,ψ.action g p=p) (g:G) :
    actualSourceCenteredAction ψ p (0,g)=0 := by
  unfold actualSourceCenteredAction
  rw [actualSourceCenteredInverse_zero,hp]
  exact sub_self _

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actualSourceCenteredChart_contMDiffOn (p:M) :
    ContMDiffOn Iₘ Iₘ ∞ (actualSourceCenteredChart (E:=E) p) (chartAt E p).source := by
  have h : ContMDiff Iₘ Iₘ ∞ (fun x:E↦x-chartAt E p p) :=
    (contDiff_id.sub contDiff_const).contMDiff
  exact (h.contMDiffOn (s:=(univ:Set E))).comp contMDiffOn_chart (fun _ _↦mem_univ _)

theorem actualSourceCenteredInverse_contMDiffOn (ψ:SmoothAction D G E M) (p:M) :
    ContMDiffOn Iₘ Iₘ ∞ (actualSourceCenteredInverse (E:=E) p) (actualSourceCenteredWindow ψ p) := by
  have h : ContMDiff Iₘ Iₘ ∞ (fun x:E↦x+chartAt E p p) :=
    (contDiff_id.add contDiff_const).contMDiff
  exact (show ContMDiffOn Iₘ Iₘ ∞ (chartAt E p).symm (chartAt E p).target from contMDiffOn_chart_symm)
    |>.comp h.contMDiffOn (fun _ hq↦hq.1)

/-- Joint smoothness of the literal original-coordinate action on
one common invariant domain. Neither action nor chart is replaced. -/
theorem actualSourceCenteredAction_contMDiffOn (ψ:SmoothAction D G E M) (p:M) :
    ContMDiffOn ((Iₘ).prod Iɢ) Iₘ ∞ (actualSourceCenteredAction ψ p)
      (actualSourceCenteredWindow ψ p×ˢ(univ:Set G)) := by
  let S := actualSourceCenteredWindow ψ p×ˢ(univ:Set G)
  have hInv : ContMDiffOn ((Iₘ).prod Iɢ) Iₘ ∞
      (fun q:E×G↦actualSourceCenteredInverse (E:=E) p q.1) S :=
    (actualSourceCenteredInverse_contMDiffOn ψ p).comp contMDiffOn_fst (fun q (hq:q∈S)↦hq.1)
  have hA : ContMDiffOn ((Iₘ).prod Iɢ) Iₘ ∞
      (fun q:E×G↦ψ.action q.2 (actualSourceCenteredInverse (E:=E) p q.1)) S :=
    (ψ.smooth.contMDiffOn (s:=(univ:Set (G×M)))).comp
      (contMDiffOn_snd.prodMk hInv) (fun _ _↦mem_univ _)
  exact (actualSourceCenteredChart_contMDiffOn p).comp hA (fun q hq↦
    actualSourceActionCore_subset ψ (chartAt E p).source
      (actualSourceActionCore_invariant ψ (chartAt E p).source q.2 hq.1.2))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The chosen coordinate derivative at zero is the actual native
derivative at the original fixed point, using its preferred chart. -/
theorem actualSourceCenteredAction_hasFDerivAt_zero
    (ψ:SmoothAction D G E M) (p:M) (hp:∀g:G,ψ.action g p=p) (g:G) :
    HasFDerivAt (fun x:E↦actualSourceCenteredAction ψ p (x,g))
      (mfderiv Iₘ Iₘ (ψ.action g) p:E→L[ℝ]E) 0 := by
  have ha : ContMDiff Iₘ Iₘ ∞ (ψ.action g) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  let L : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action g) p
  have h : HasFDerivAt (centeredFixedPointChartMap p (ψ.action g)) L (0:E) :=
    centeredFixedPointChart_hasFDerivAt (D:=L) (hp g)
      (ha.mdifferentiableAt (x:=p) (by simp)).hasMFDerivAt
  change HasFDerivAt (fun x:E↦actualSourceCenteredAction ψ p (x,g)) L (0:E)
  have he : centeredFixedPointChartMap p (ψ.action g) =
      (fun x:E↦actualSourceCenteredAction ψ p (x,g)) := by
    funext x
    unfold centeredFixedPointChartMap actualSourceCenteredAction
      actualSourceCenteredChart actualSourceCenteredInverse
    simp only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,Function.comp_apply,id_eq]
  rwa [he] at h

#print axioms actualSourceActionCore_isOpen
#print axioms actualSourceCenteredWindow_open
#print axioms actualSourceCenteredAction_contMDiffOn
#print axioms actualSourceCenteredAction_hasFDerivAt_zero
end CannasHarness.Chapter28ActualSourceActionCoordinateWindow
