import CannasHarness.Chapter06OriginalTimeFieldIsotopy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section

open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ActualTimeFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "I2" => ModelWithCorners.prod IR (ModelWithCorners.prod IR IE)

/-- A true integral curve on a bounded open interval with a prescribed initial pair. -/
structure ActualTimeIVPInterval (V : ActualTimeField E M) (s : ℝ) (x : M) where
  left : ℝ
  right : ℝ
  initial_mem : s ∈ Ioo left right
  curve : ℝ → M
  solves : ActualTimeSolutionOn V (Ioo left right) curve
  initial : curve s = x

def actualMaximalTimeDomain (V : ActualTimeField E M) (s : ℝ) (x : M) : Set ℝ :=
  ⋃ A : ActualTimeIVPInterval V s x, Ioo A.left A.right

theorem mem_actualMaximalTimeDomain {V : ActualTimeField E M} {s t : ℝ} {x : M} :
    t ∈ actualMaximalTimeDomain V s x ↔
      ∃ A : ActualTimeIVPInterval V s x, t ∈ Ioo A.left A.right :=
  mem_iUnion

theorem actualMaximalTimeDomain_open (V : ActualTimeField E M) (s : ℝ) (x : M) :
    IsOpen (actualMaximalTimeDomain V s x) :=
  isOpen_iUnion (fun _ => isOpen_Ioo)

theorem actualMaximalTimeDomain_ordConnected (V : ActualTimeField E M) (s : ℝ) (x : M) :
    OrdConnected (actualMaximalTimeDomain V s x) := by
  apply isPreconnected_iff_ordConnected.mp
  exact isPreconnected_iUnion ⟨s,mem_iInter.mpr (fun A => A.initial_mem)⟩
    (fun _ => isPreconnected_Ioo)

def actualMaximalTimeEval (V : ActualTimeField E M) (s : ℝ) (x : M) (t : ℝ) : M := by
  classical
  exact if ht : t ∈ actualMaximalTimeDomain V s x then
    (Classical.choose (mem_actualMaximalTimeDomain.mp ht)).curve t else x

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem ActualTimeIVPInterval.agree {V : ActualTimeField E M} (hV : SmoothTimeField V)
    {s : ℝ} {x : M} (A B : ActualTimeIVPInterval V s x)
    {t : ℝ} (htA : t ∈ Ioo A.left A.right) (htB : t ∈ Ioo B.left B.right) :
    A.curve t = B.curve t := by
  let a := max A.left B.left
  let b := min A.right B.right
  have hs : s ∈ Ioo a b := ⟨max_lt_iff.mpr ⟨A.initial_mem.1,B.initial_mem.1⟩,
    lt_min A.initial_mem.2 B.initial_mem.2⟩
  have ht : t ∈ Ioo a b := ⟨max_lt_iff.mpr ⟨htA.1,htB.1⟩,lt_min htA.2 htB.2⟩
  have hA : Ioo a b ⊆ Ioo A.left A.right := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hB : Ioo a b ⊆ Ioo B.left B.right := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  exact native_time_solution_unique V hV hs A.curve B.curve
    (fun r hr => A.solves r (hA hr)) (fun r hr => B.solves r (hB hr))
    (A.initial.trans B.initial.symm) ht

theorem actualMaximalTimeEval_eq {V : ActualTimeField E M} (hV : SmoothTimeField V)
    {s t : ℝ} {x : M} (A : ActualTimeIVPInterval V s x) (ht : t ∈ Ioo A.left A.right) :
    actualMaximalTimeEval V s x t = A.curve t := by
  classical
  have h := mem_actualMaximalTimeDomain.mpr ⟨A,ht⟩
  unfold actualMaximalTimeEval
  rw [dif_pos h]
  exact (Classical.choose (mem_actualMaximalTimeDomain.mp h)).agree hV A
    (Classical.choose_spec (mem_actualMaximalTimeDomain.mp h)) ht

theorem actualMaximalTimeEval_solves {V : ActualTimeField E M} (hV : SmoothTimeField V)
    (s : ℝ) (x : M) :
    ActualTimeSolutionOn V (actualMaximalTimeDomain V s x) (actualMaximalTimeEval V s x) := by
  intro t ht
  obtain ⟨A,htA⟩ := mem_actualMaximalTimeDomain.mp ht
  have he : actualMaximalTimeEval V s x =ᶠ[𝓝 t] A.curve := by
    filter_upwards [isOpen_Ioo.mem_nhds htA] with r hr
    exact actualMaximalTimeEval_eq hV A hr
  change HasMFDerivAt IR IE (actualMaximalTimeEval V s x) t
    (timeLine (D:=E) (V t (actualMaximalTimeEval V s x t)))
  rw [actualMaximalTimeEval_eq hV A htA]
  exact (A.solves t htA).congr_of_eventuallyEq he

omit [IsManifold IE ∞ M] [T2Space M] in
private theorem open_interval_two_points {J : Set ℝ} (hO : IsOpen J) (hC : OrdConnected J)
    {s t : ℝ} (hs : s∈J) (ht : t∈J) :
    ∃ a b : ℝ, s∈Ioo a b ∧ t∈Ioo a b ∧ Ioo a b⊆J := by
  have hm : min s t ∈ J := by
    rcases le_total s t with h | h
    · simpa only [min_eq_left h] using hs
    · simpa only [min_eq_right h] using ht
  have hM : max s t ∈ J := by
    rcases le_total s t with h | h
    · simpa only [max_eq_right h] using ht
    · simpa only [max_eq_left h] using hs
  obtain ⟨c,d,hc,hcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hO.mem_nhds hm)
  obtain ⟨e,f,hf,hef⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hO.mem_nhds hM)
  obtain ⟨a,hca,ha⟩ := exists_between hc.1
  obtain ⟨b,hb,hbf⟩ := exists_between hf.2
  have haJ : a∈J := hcd ⟨hca,ha.trans hc.2⟩
  have hbJ : b∈J := hef ⟨hf.1.trans hb,hbf⟩
  refine ⟨a,b,⟨ha.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hb⟩,
     ⟨ha.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hb⟩,?_⟩
  exact subset_trans Ioo_subset_Icc_self (hC.out haJ hbJ)

theorem actualMaximalTimeEval_extends {V : ActualTimeField E M} (hV : SmoothTimeField V)
    {s : ℝ} {x : M} {J : Set ℝ} (hO : IsOpen J) (hC : OrdConnected J)
    (hs : s∈J) (γ : ℝ→M) (hγ : ActualTimeSolutionOn V J γ) (hγs : γ s=x) :
    J⊆actualMaximalTimeDomain V s x ∧ EqOn (actualMaximalTimeEval V s x) γ J := by
  have h (t : ℝ) (ht : t∈J) : ∃ A : ActualTimeIVPInterval V s x,
      t∈Ioo A.left A.right ∧ A.curve=γ := by
    obtain ⟨a,b,hs',ht',hJ⟩ := open_interval_two_points hO hC hs ht
    exact ⟨⟨a,b,hs',γ,(fun r hr => hγ r (hJ hr)),hγs⟩,ht',rfl⟩
  constructor
  · intro t ht
    obtain ⟨A,hA,_⟩ := h t ht
    exact mem_actualMaximalTimeDomain.mpr ⟨A,hA⟩
  · intro t ht
    obtain ⟨A,hA,he⟩ := h t ht
    rw [actualMaximalTimeEval_eq hV A hA,he]

variable [FiniteDimensional ℝ E]

theorem actualMaximalTimeDomain_initial {V : ActualTimeField E M} (hV : SmoothTimeField V)
    (s : ℝ) (x : M) :
    s∈actualMaximalTimeDomain V s x ∧ actualMaximalTimeEval V s x s=x := by
  obtain ⟨a,b,U,hs,_,hx,⟨P⟩⟩ := exists_actual_local_two_time_flow V hV s x
  let A : ActualTimeIVPInterval V s x := ⟨a,b,hs,(fun t => P.eval t s x),
    P.derivative s hs x hx,P.diagonal s hs x hx⟩
  exact ⟨mem_actualMaximalTimeDomain.mpr ⟨A,hs⟩,(actualMaximalTimeEval_eq hV A hs).trans A.initial⟩

theorem actualMaximalTimeEval_smooth {V : ActualTimeField E M} (hV : SmoothTimeField V)
    (s : ℝ) (x : M) :
    ContMDiffOn IR IE ∞ (actualMaximalTimeEval V s x) (actualMaximalTimeDomain V s x) := by
  let J := actualMaximalTimeDomain V s x
  let γ := actualMaximalTimeEval V s x
  intro t ht
  obtain ⟨a,b,U,htAB,_,hγt,⟨P⟩⟩ := exists_actual_local_two_time_flow V hV t (γ t)
  have hC : ContMDiff IR I2 ∞ (fun r : ℝ => (r,t,γ t)) :=
    contMDiff_id.prodMk (contMDiff_const.prodMk contMDiff_const)
  have hD : ContMDiffOn IR IE ∞ (fun r => P.eval r t (γ t)) (Ioo a b) :=
    P.jointly.comp hC.contMDiffOn (fun r hr => ⟨hr,htAB,hγt⟩)
  have hN : IsOpen (J ∩ Ioo a b) := (actualMaximalTimeDomain_open V s x).inter isOpen_Ioo
  have htN : t∈J ∩ Ioo a b := ⟨ht,htAB⟩
  obtain ⟨l,u,htlu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hN.mem_nhds htN)
  have he := native_time_solution_unique V hV htlu γ (fun r => P.eval r t (γ t))
    (fun r hr => actualMaximalTimeEval_solves hV s x r (hsub hr).1)
    (fun r hr => P.derivative t htAB (γ t) hγt r (hsub hr).2)
    (P.diagonal t htAB (γ t) hγt).symm
  have hE : γ =ᶠ[𝓝 t] (fun r => P.eval r t (γ t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds htlu] with r hr
    exact he hr
  exact (((hD t htAB).contMDiffAt (isOpen_Ioo.mem_nhds htAB)).congr_of_eventuallyEq hE).contMDiffWithinAt

theorem original_actual_maximal_integral_curve (V : ActualTimeField E M)
    (hV : SmoothTimeFieldInCharts V) (s : ℝ) (x : M) :
    ∃ J : Set ℝ, ∃ γ : ℝ→M,
      IsOpen J ∧ OrdConnected J ∧ s∈J ∧ γ s=x ∧
      ContMDiffOn IR IE ∞ γ J ∧ ActualTimeSolutionOn V J γ ∧
      (∀ I : Set ℝ, IsOpen I → OrdConnected I → s∈I →
        ∀ η : ℝ→M, ActualTimeSolutionOn V I η → η s=x → I⊆J ∧ EqOn γ η I) := by
  have hC := (smoothTimeField_iff_native_charts V).mpr hV
  obtain ⟨hs,h0⟩ := actualMaximalTimeDomain_initial hC s x
  exact ⟨actualMaximalTimeDomain V s x,actualMaximalTimeEval V s x,
    actualMaximalTimeDomain_open V s x,actualMaximalTimeDomain_ordConnected V s x,
    hs,h0,actualMaximalTimeEval_smooth hC s x,actualMaximalTimeEval_solves hC s x,
    (fun _ hO hI h η hη hηs => actualMaximalTimeEval_extends hC hO hI h η hη hηs)⟩

#print axioms actualMaximalTimeEval_extends
#print axioms actualMaximalTimeEval_smooth
#print axioms original_actual_maximal_integral_curve
end CannasHarness.Smooth.Ch06ActualTimeFlow
