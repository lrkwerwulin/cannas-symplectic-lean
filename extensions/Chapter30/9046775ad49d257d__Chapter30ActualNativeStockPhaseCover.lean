import CannasHarness.Chapter30ActualNativeStockGaugeChoice
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Actual open lift-cover existence. Use the locally finite
shrinking/incident-label method of the archived proof, but
obtain the needed star refinement by the compact uniform
Lebesgue radius rather than rebuilding the legacy graph. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle
universe u
variable {B : Type u} {ι : Type*}

theorem book_native_compact_point_star_refinement
    [PseudoMetricSpace B] [CompactSpace B] (U : ι→Set B)
    (hU : ∀ i,IsOpen (U i)) (hCover : ∀ x,∃ i,x∈U i) :
    ∃ (V : BookNativeCechOpenCover B),
      (∀ y,(V.opens y).Nonempty) ∧
      ∀ y,∃ j,∀ z,(V.opens y∩V.opens z).Nonempty → V.opens z⊆U j := by
  classical
  have hC : (univ:Set B)⊆⋃ i,U i := fun x _ => mem_iUnion.mpr (hCover x)
  obtain ⟨ε,hε,hεp⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hC
  let V : BookNativeCechOpenCover B :=
    ⟨B,fun x => ball x (ε/4),fun _ => isOpen_ball,
      fun x => ⟨x,mem_ball_self (by positivity)⟩⟩
  refine ⟨V,fun y => ⟨y,mem_ball_self (by positivity)⟩,?_⟩
  intro y
  obtain ⟨j,hj⟩ := hεp y (mem_univ y)
  refine ⟨j,?_⟩
  intro z hyz w hw
  obtain ⟨k,hky,hkz⟩ := hyz
  change dist k y<ε/4 at hky
  change dist k z<ε/4 at hkz
  change dist w z<ε/4 at hw
  apply hj
  change dist w y<ε
  have h₀ := dist_triangle z k y
  have h₁ := dist_triangle w z y
  rw [dist_comm z k] at h₀
  linarith

private theorem book_native_phase_shrinking
    [TopologicalSpace B] [ParacompactSpace B] [NormalSpace B]
    (C : BookNativeCechOpenCover B) :
    ∃ W : C.Index→Set B,(∀ i,IsOpen (W i)) ∧ (⋃ i,W i)=univ ∧
      LocallyFinite W ∧ ∀ i,closure (W i)⊆C.opens i := by
  have hcov : (⋃ i,C.opens i)=univ :=
    eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr (C.covers x)
  obtain ⟨V,hVo,hVc,hVf,hVU⟩ := precise_refinement C.opens C.open_opens hcov
  obtain ⟨W,hWc,hWo,hWV⟩ := exists_iUnion_eq_closure_subset hVo hVf.point_finite hVc
  have hsub (i : C.Index) : W i⊆V i := subset_closure.trans (hWV i)
  exact ⟨W,hWo,hWc,hVf.subset hsub,fun i => (hWV i).trans (hVU i)⟩

section Basic
variable [TopologicalSpace B] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E B]
local notation "IB" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,StockCircleModel)

structure BookNativeCechCirclePhases (C : BookNativeCechOpenCover B) where
  phase : C.Index→C.Index→B→Circle
  smooth : ∀ i j,ContMDiffOn IB IC ∞ (phase i j) (C.opens i∩C.opens j)
  cocycle : ∀ i j k x,x∈C.opens i → x∈C.opens j → x∈C.opens k →
    phase j k x*phase i j x=phase i k x

def bookNativeAvoidNonincident {I : Type*} (W : I→Set B) (x : B) : Set B :=
  (⋃ i : {i // x∉closure (W i)},closure (W i))ᶜ

private theorem book_native_avoid_nonincident_open {I : Type*} (W : I→Set B)
    (hf : LocallyFinite W) (x : B) : IsOpen (bookNativeAvoidNonincident W x) :=
  ((hf.closure.comp_injective Subtype.val_injective).isClosed_iUnion (fun _ => isClosed_closure)).isOpen_compl

private theorem book_native_mem_avoid_nonincident {I : Type*} (W : I→Set B) (x : B) :
    x∈bookNativeAvoidNonincident W x := by
  intro hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact i.property hi

private theorem book_native_incident_of_avoid {I : Type*} (W : I→Set B)
    {x y : B} {i : I} (hy : y∈bookNativeAvoidNonincident W x) (hyi : y∈W i) :
    x∈closure (W i) := by
  by_contra h'
  exact hy (mem_iUnion.mpr ⟨⟨i,h'⟩,subset_closure hyi⟩)

private theorem book_native_simultaneous_phase_logs
    (C : BookNativeCechOpenCover B) (a : BookNativeCechCirclePhases (E:=E) C)
    (W : C.Index→Set B) (hf : LocallyFinite W) (hsub : ∀ i,closure (W i)⊆C.opens i) (x : B) :
    ∃ O : Set B,IsOpen O ∧ x∈O ∧ O⊆bookNativeAvoidNonincident W x ∧
      ∀ i j,x∈closure (W i) → x∈closure (W j) →
        ∃ f : B→ℝ,ContinuousOn f O ∧ ∀ y∈O,actualBookCircleExp (f y)=a.phase i j y := by
  classical
  let J := {i : C.Index | x∈closure (W i)}
  have hJ : J.Finite := hf.closure.point_finite x
  letI : Finite J := hJ.to_subtype
  have hloc (ij : J×J) := book_native_phase_exists_local_log
    (C.opens ij.1∩C.opens ij.2) ((C.open_opens ij.1).inter (C.open_opens ij.2))
    (a.phase ij.1 ij.2) (a.smooth ij.1 ij.2).continuousOn x
    ⟨hsub ij.1 ij.1.property,hsub ij.2 ij.2.property⟩
  choose T hTo hxT hT f hfT heT using hloc
  let O := bookNativeAvoidNonincident W x∩⋂ ij : J×J,T ij
  refine ⟨O,(book_native_avoid_nonincident_open W hf x).inter (isOpen_iInter_of_finite hTo),
    ⟨book_native_mem_avoid_nonincident W x,mem_iInter.mpr hxT⟩,inter_subset_left,?_⟩
  intro i j hi hj
  let ij : J×J := (⟨i,hi⟩,⟨j,hj⟩)
  have hs : O⊆T ij := fun _ hy => mem_iInter.mp hy.2 ij
  exact ⟨f ij,(hfT ij).mono hs,fun y hy => heT ij y (hs hy)⟩
end Basic

section Metric
variable [PseudoMetricSpace B] [CompactSpace B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E B]

/-- Construct a true open refining cover and continuous
period-one lifts of the actual restricted transitions. -/
theorem book_native_stock_phase_cover_exists_lifts
    (C : BookNativeCechOpenCover B) (a : BookNativeCechCirclePhases (E:=E) C) :
    ∃ (V : BookNativeCechOpenCover B) (r : V.Index→C.Index),
      (∀ x,V.opens x⊆C.opens (r x)) ∧
      ∃ b : BookCechSmoothCircleLifts (E:=E) V.opens,
        ∀ i j,b.phase i j=a.phase (r i) (r j) := by
  classical
  obtain ⟨W,hWo,hW,hf,hsub⟩ := book_native_phase_shrinking C
  choose O hOo hxO hAvoid hLog using fun x => book_native_simultaneous_phase_logs C a W hf hsub x
  let U : B×C.Index→Set B := fun p => O p.1∩W p.2
  have hU (x : B) : ∃ i,x∈U i := by
    have hx : x∈⋃ i,W i := by rw [hW]; exact mem_univ x
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨(x,i),hxO x,hi⟩
  obtain ⟨V,hNonempty,hStar⟩ := book_native_compact_point_star_refinement U
    (fun i => (hOo i.1).inter (hWo i.2)) hU
  choose p hp using hStar
  have hself (i : V.Index) : (V.opens i∩V.opens i).Nonempty := by
    obtain ⟨x,hx⟩ := hNonempty i
    exact ⟨x,hx,hx⟩
  have hw (i : V.Index) : V.opens i⊆W (p i).2 := fun _ h => (hp i i (hself i) h).2
  let r (i : V.Index) := (p i).2
  have hr (i : V.Index) : V.opens i⊆C.opens (r i) := fun _ h => hsub _ (subset_closure (hw i h))
  have hlog (i j : V.Index) : ∃ f : B→ℝ, ContinuousOn f (V.opens i∩V.opens j) ∧
      ∀ y∈V.opens i∩V.opens j,actualBookCircleExp (f y)=a.phase (r i) (r j) y := by
    by_cases h : (V.opens i∩V.opens j).Nonempty
    · obtain ⟨y,hy,hz⟩ := h
      have ho : y∈O (p i).1 := (hp i i (hself i) hy).1
      have ha := hAvoid (p i).1 ho
      have hi := book_native_incident_of_avoid W ha (hw i hy)
      have hj := book_native_incident_of_avoid W ha (hw j hz)
      obtain ⟨f,hfO,he⟩ := hLog (p i).1 _ _ hi hj
      have hsubO : V.opens i∩V.opens j⊆O (p i).1 := fun _ H => (hp i i (hself i) H.1).1
      exact ⟨f,hfO.mono hsubO,fun z hz' => he z (hsubO hz')⟩
    · have he : V.opens i∩V.opens j=∅ := not_nonempty_iff_eq_empty.mp h
      exact ⟨fun _ => 0,continuousOn_const,by simp [he]⟩
  choose f hfF he using hlog
  refine ⟨V,r,hr,⟨fun i j => a.phase (r i) (r j),fun i j => ?_,?_ ,f,hfF,?_⟩,fun _ _ => rfl⟩
  · exact (a.smooth (r i) (r j)).mono (fun _ h => ⟨hr i h.1,hr j h.2⟩)
  · exact fun i j k x hi hj hk => a.cocycle (r i) (r j) (r k) x (hr i hi) (hr j hj) (hr k hk)
  · exact fun i j x hi hj => he i j x ⟨hi,hj⟩

#print axioms book_native_compact_point_star_refinement
#print axioms book_native_stock_phase_cover_exists_lifts
end Metric
end CannasHarness.Smooth.Ch30NativeChern
