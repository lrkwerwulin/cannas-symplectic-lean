import CannasHarness.Chapter17ActualHopfDilationQuotient
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Genuine annular charts on the original Hopf orbit quotient. Around
each overlap point the coordinate change is literally one of the same
complex scalar dilations, not just a smooth radial reparametrization. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 170000
set_option synthInstance.maxHeartbeats 24000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualHopf

private instance : Nonempty HopfPuncture := by
  let v : HopfComplexTwo := WithLp.toLp 2 (fun _ : Fin 2 => (1:ℂ))
  refine ⟨⟨v,?_⟩⟩
  intro h
  have he := congrArg (fun u : HopfComplexTwo => u (0 : Fin 2)) h
  change (1:ℂ) = 0 at he
  norm_num at he

def hopfLogWindow (a : ℝ) : Set HopfPuncture :=
  hopfLogRadius ⁻¹' Ioo (a - 1/2) (a + 1/2)

theorem hopfLogWindow_isOpen (a : ℝ) : IsOpen (hopfLogWindow a) :=
  isOpen_Ioo.preimage hopfLogRadius_continuous

theorem hopfLogWindow_self (z : HopfPuncture) : z ∈ hopfLogWindow (hopfLogRadius z) := by
  change hopfLogRadius z - 1/2 < hopfLogRadius z ∧ hopfLogRadius z < hopfLogRadius z + 1/2
  constructor <;> linarith

theorem hopfProjection_injOn_logWindow (a : ℝ) : InjOn hopfProjection (hopfLogWindow a) := by
  intro x hx y hy h
  obtain ⟨n,hn⟩ := (hopfProjection_eq_iff x y).1 h
  have he := hopfDilation_logRadius n x
  rw [hn] at he
  change a - 1/2 < hopfLogRadius x ∧ hopfLogRadius x < a + 1/2 at hx
  change a - 1/2 < hopfLogRadius y ∧ hopfLogRadius y < a + 1/2 at hy
  have ht : (n:ℝ) < 1 := by linarith only [hx.1,hy.2,he]
  have hb : (-1:ℝ) < (n:ℝ) := by linarith only [hx.2,hy.1,he]
  have ht' : n < 1 := by exact_mod_cast ht
  have hb' : -1 < n := by exact_mod_cast hb
  have hn0 : n = 0 := by omega
  rw [hn0,hopfDilation_zero] at hn
  exact hn

def hopfWindowBranch (a : ℝ) : OpenPartialHomeomorph HopfPuncture ActualHopfSurface :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((hopfProjection_injOn_logWindow a).toPartialEquiv hopfProjection (hopfLogWindow a))
    hopfProjection_isOpenQuotientMap.continuous.continuousOn
    hopfProjection_isOpenQuotientMap.isOpenMap (hopfLogWindow_isOpen a)

theorem hopfWindowBranch_source (a : ℝ) : (hopfWindowBranch a).source = hopfLogWindow a := rfl

theorem hopfWindowBranch_target (a : ℝ) :
    (hopfWindowBranch a).target = hopfProjection '' hopfLogWindow a := rfl

private theorem hopfPunctureValue_isOpenMap : IsOpenMap (Subtype.val : HopfPuncture → HopfComplexTwo) := by
  have h : IsOpen ({0}ᶜ : Set HopfComplexTwo) := isClosed_singleton.isOpen_compl
  exact h.isOpenMap_subtype_val

def hopfPunctureEmbed : OpenPartialHomeomorph HopfPuncture HopfComplexTwo :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((Subtype.val_injective.injOn).toPartialEquiv (Subtype.val : HopfPuncture → HopfComplexTwo) univ)
    continuous_subtype_val.continuousOn hopfPunctureValue_isOpenMap isOpen_univ

theorem hopfPunctureEmbed_source : hopfPunctureEmbed.source = univ := rfl

def hopfComplexChart (a : ℝ) : OpenPartialHomeomorph ActualHopfSurface HopfComplexTwo :=
  (hopfWindowBranch a).symm.trans hopfPunctureEmbed

theorem hopfComplexChart_source (a : ℝ) :
    (hopfComplexChart a).source = hopfProjection '' hopfLogWindow a := by
  simp only [hopfComplexChart,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    hopfWindowBranch_target,hopfPunctureEmbed_source,preimage_univ,inter_univ]

theorem hopfComplexChart_projection_of_window (a : ℝ) (z : HopfPuncture) (hz : z ∈ hopfLogWindow a) :
    hopfComplexChart a (hopfProjection z) = z.1 := by
  change ((hopfWindowBranch a).symm (hopfProjection z)).1 = z.1
  exact congrArg Subtype.val ((hopfWindowBranch a).left_inv hz)

theorem hopfComplexChart_symm_of_window (a : ℝ) (z : HopfPuncture) (hz : z ∈ hopfLogWindow a) :
    (hopfComplexChart a).symm z.1 = hopfProjection z := by
  have h : hopfProjection z ∈ (hopfComplexChart a).source := by
    rw [hopfComplexChart_source]
    exact mem_image_of_mem _ hz
  rw [← hopfComplexChart_projection_of_window a z hz]
  exact (hopfComplexChart a).left_inv h

theorem hopfComplexChart_target (a : ℝ) :
    (hopfComplexChart a).target = (Subtype.val : HopfPuncture → HopfComplexTwo) '' hopfLogWindow a := by
  ext w
  constructor
  · intro hw
    have hq := (hopfComplexChart a).symm.map_source hw
    rw [OpenPartialHomeomorph.symm_target,hopfComplexChart_source] at hq
    obtain ⟨z,hz,h⟩ := hq
    refine ⟨z,hz,?_⟩
    calc
      z.1 = hopfComplexChart a (hopfProjection z) := (hopfComplexChart_projection_of_window a z hz).symm
      _ = hopfComplexChart a ((hopfComplexChart a).symm w) := congrArg (hopfComplexChart a) h
      _ = w := (hopfComplexChart a).right_inv hw
  · rintro ⟨z,hz,rfl⟩
    have hp : hopfProjection z ∈ (hopfComplexChart a).source := by
      rw [hopfComplexChart_source]
      exact mem_image_of_mem _ hz
    have he := (hopfComplexChart a).map_source hp
    rwa [hopfComplexChart_projection_of_window a z hz] at he

def hopfComplexTransition (a b : ℝ) : OpenPartialHomeomorph HopfComplexTwo HopfComplexTwo :=
  (hopfComplexChart a).symm.trans (hopfComplexChart b)

private theorem hopfTransition_source_readout (a b : ℝ) {w : HopfComplexTwo}
    (h : w ∈ (hopfComplexTransition a b).source) :
    w ∈ (hopfComplexChart a).target ∧ (hopfComplexChart a).symm w ∈ (hopfComplexChart b).source := by
  simpa only [hopfComplexTransition,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    Set.mem_inter_iff,Set.mem_preimage] using h

theorem hopfComplexTransition_locally_originalDilation (a b : ℝ) (w : HopfComplexTwo)
    (hw : w ∈ (hopfComplexTransition a b).source) :
    ∃ n : ℤ, ∃ U : Set HopfComplexTwo, IsOpen U ∧ w ∈ U ∧
      U ⊆ (hopfComplexTransition a b).source ∧
      EqOn (hopfComplexTransition a b) (fun u => (2:ℂ)^n • u) U := by
  obtain ⟨hx,hy⟩ := hopfTransition_source_readout a b hw
  rw [hopfComplexChart_target] at hx
  obtain ⟨x,hxa,hxw⟩ := hx
  have hq : (hopfComplexChart a).symm w = hopfProjection x :=
    hxw ▸ hopfComplexChart_symm_of_window a x hxa
  rw [hq,hopfComplexChart_source] at hy
  obtain ⟨y,hyb,hyx⟩ := hy
  obtain ⟨n,hn⟩ := (hopfProjection_eq_iff x y).1 hyx.symm
  let f : HopfComplexTwo → HopfComplexTwo := fun z => (2:ℂ)^n • z
  let U := (hopfComplexTransition a b).source ∩ f ⁻¹' (hopfComplexChart b).target
  have hU : IsOpen U := (hopfComplexTransition a b).open_source.inter
    ((hopfComplexChart b).open_target.preimage (continuous_const.smul continuous_id))
  have he : f w = y.1 := by
    change (2:ℂ)^n • w = y.1
    rw [← hxw,← hopfDilation_original_complex_scalar,hn]
  have hwy : f w ∈ (hopfComplexChart b).target := by
    rw [hopfComplexChart_target,he]
    exact mem_image_of_mem _ hyb
  refine ⟨n,U,hU,⟨hw,hwy⟩,inter_subset_left,?_⟩
  intro t ht
  have hv := (hopfTransition_source_readout a b ht.1).1
  rw [hopfComplexChart_target] at hv
  obtain ⟨v,hva,hvt⟩ := hv
  have hu : f t ∈ (hopfComplexChart b).target := ht.2
  rw [hopfComplexChart_target] at hu
  obtain ⟨u,hub,huft⟩ := hu
  have huv : hopfDilation n v = u := by
    apply Subtype.ext
    rw [hopfDilation_original_complex_scalar,hvt,huft]
  have hp : hopfProjection v = hopfProjection u :=
    ((hopfProjection_period n v).symm.trans (congrArg hopfProjection huv))
  have htq : (hopfComplexChart a).symm t = hopfProjection v :=
    hvt ▸ hopfComplexChart_symm_of_window a v hva
  change hopfComplexChart b ((hopfComplexChart a).symm t) = f t
  rw [htq,hp,hopfComplexChart_projection_of_window b u hub]
  exact huft

theorem hopfComplexTransition_contDiffOn (a b : ℝ) (n : ℕ∞ω) :
    ContDiffOn ℂ n (hopfComplexTransition a b) (hopfComplexTransition a b).source := by
  apply contDiffOn_of_locally_contDiffOn
  intro w hw
  obtain ⟨k,U,hU,hwU,_,he⟩ := hopfComplexTransition_locally_originalDilation a b w hw
  have h : ContDiff ℂ n (fun u : HopfComplexTwo => (2:ℂ)^k • u) :=
    contDiff_const_smul ((2:ℂ)^k)
  exact ⟨U,hU,hwU,h.contDiffOn.congr (fun _ hz => he hz.2)⟩

private def hopfChosenLift (q : ActualHopfSurface) : HopfPuncture :=
  Classical.choose (hopfProjection_surjective q)

private theorem hopfChosenLift_projection (q : ActualHopfSurface) :
    hopfProjection (hopfChosenLift q) = q := Classical.choose_spec (hopfProjection_surjective q)

instance hopfActualComplexChartedSpace : ChartedSpace HopfComplexTwo ActualHopfSurface where
  atlas := range hopfComplexChart
  chartAt q := hopfComplexChart (hopfLogRadius (hopfChosenLift q))
  mem_chart_source q := by
    rw [hopfComplexChart_source]
    exact ⟨hopfChosenLift q,hopfLogWindow_self _,hopfChosenLift_projection q⟩
  chart_mem_atlas q := ⟨hopfLogRadius (hopfChosenLift q),rfl⟩

instance hopfActualComplexManifold : IsManifold (𝓘(ℂ, HopfComplexTwo)) ω ActualHopfSurface := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq,hopfComplexTransition] using
    hopfComplexTransition_contDiffOn a b ω

#print axioms hopfProjection_injOn_logWindow
#print axioms hopfComplexChart_projection_of_window
#print axioms hopfComplexChart_target
#print axioms hopfComplexTransition_locally_originalDilation
#print axioms hopfComplexTransition_contDiffOn
#print axioms hopfActualComplexManifold

end CannasHarness.Ch17ActualHopf
